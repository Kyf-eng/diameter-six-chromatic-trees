"""Rebuild the Lean proof and check the declared types and transitive axioms."""

import hashlib
import json
import os
from dataclasses import dataclass, field
from pathlib import Path
import re
import shutil
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
LOGS = ROOT / "verification"
DATA = ROOT / "data"
PACKAGE = "DiameterSix"
THEOREM = "DiameterSix.diameterSix_against_arbitrary"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MODULE_COUNT = 103


@dataclass(frozen=True)
class AxiomRecord:
    axioms: frozenset[str]
    line: str = field(compare=False)  # Retain the compiler's order for display.


def command(args, log, cwd, env):
    """Capture a UTF-8 transcript and fail immediately on a nonzero exit."""
    display = " ".join(map(str, args))
    print(f"  {display}", flush=True)
    log.write(f"$ {display}\n")
    log.flush()
    with subprocess.Popen(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True, encoding="utf-8") as child:
        lines = []
        for line in child.stdout:
            log.write(line)
            log.flush()
            lines.append(line)
        status = child.wait()
    if status:
        raise RuntimeError(f"Exit {status}. See {log.name}\n{''.join(lines[-6:])}")
    return "".join(lines)


def project_modules():
    paths = [LEAN / f"{PACKAGE}.lean", *sorted((LEAN / PACKAGE).rglob("*.lean"))]
    modules = {".".join(p.relative_to(LEAN).with_suffix("").parts): p for p in paths}
    todo = [PACKAGE]
    visited = set()
    while todo:
        name = todo.pop()
        if name in visited:
            continue
        source = modules[name].read_text(encoding="utf-8")
        if re.search(r"(?<![\w.])(?:sorry|admit|axiom|unsafe)\b", source):
            raise ValueError(f"Unexpected proof placeholder or unchecked declaration in {name}")
        visited.add(name)
        todo.extend(re.findall(r"^import (DiameterSix(?:\.[\w']+)*)\s*$", source, re.M))
    if visited != set(modules) or len(modules) != MODULE_COUNT:
        raise ValueError(f"The {PACKAGE} import tree has {len(visited)} modules. "
                         f"Unreachable sources: {sorted(modules.keys() - visited)}")
    return modules


def audit_names():
    audit = LEAN / "audit"
    types = (audit / "Types.lean").read_text(encoding="utf-8")
    axioms = (audit / "Axioms.lean").read_text(encoding="utf-8")
    names = re.findall(r"^#check @(\S+)\s*$", types, re.M)
    axiom_names = re.findall(r"^#print axioms (\S+)\s*$", axioms, re.M)
    if names != axiom_names or len(names) != len(set(names)) or THEOREM not in names:
        raise ValueError("Incomplete, duplicated or inconsistent type and axiom queries")
    return names


def check_dependencies(lock, log, env):
    rows = []
    for package in lock["packages"]:
        path = Path(lock["packagesDir"]) / package["name"]
        rev = command(["git", "-C", str(path), "rev-parse", "HEAD"], log, LEAN, env).strip()
        if rev != package["rev"]:
            raise ValueError(f"{package['name']} is at {rev}, expected {package['rev']}")
        changes = command(["git", "--no-optional-locks", "-C", str(path), "status",
                           "--porcelain", "--untracked-files=normal"], log, LEAN, env)
        if changes.strip():
            raise ValueError(f"Working tree differs from the locked {package['name']} checkout")
        rows.append(f"{package['name']}\t{rev}")
    (LOGS / "dependencies.tsv").write_text("package\tcommit\n" + "\n".join(rows) + "\n",
                                           encoding="utf-8")


def build_modules(modules, env):
    lock = json.loads((LEAN / "lake-manifest.json").read_text(encoding="utf-8"))
    version = (LEAN / "lean-toolchain").read_text(encoding="utf-8").strip().split(":v")[-1]
    objects = LEAN / lock["lakeDir"] / "build" / "lib" / "lean"
    with (LOGS / "build.log").open("w", encoding="utf-8") as log:
        command(["lake", "--version"], log, LEAN, env)
        compiler = command(["lake", "env", "lean", "--version"], log, LEAN, env)
        if not re.search(r"\bversion " + re.escape(version) + r"(?:[, )]|$)", compiler):
            raise ValueError(f"The active compiler differs from lean-toolchain ({version})")
        check_dependencies(lock, log, env)
        command(["lake", "clean", PACKAGE], log, LEAN, env)
        if any(objects.rglob("*.olean")):
            raise ValueError("The project object directory still contains .olean files after cleaning")
        log.write("Project .olean files after cleaning: 0\n")
        build = command(["lake", "build", PACKAGE], log, LEAN, env)
    built = set(re.findall(r"\bBuilt (DiameterSix(?:\.[\w']+)*)(?=\s|$)", build))
    if set(modules) != built:
        raise ValueError(f"Build log missing {sorted(modules.keys() - built)}; "
                         f"unexpected modules {sorted(built - modules.keys())}")
    expected = {p.relative_to(LEAN).with_suffix(".olean") for p in modules.values()}
    actual = {p.relative_to(objects) for p in objects.rglob("*.olean")}
    if actual != expected:
        raise ValueError(f"Expected {len(expected)} project objects, found {len(actual)}. "
                         "See verification/build.log")
    rows = ["module\tobject\tbytes\tsha256"]
    for name, path in sorted(modules.items()):
        relative = path.relative_to(LEAN).with_suffix(".olean")
        obj = objects / relative
        blob = obj.read_bytes()
        rows.append(f"{name}\t{relative.as_posix()}\t{len(blob)}\t{hashlib.sha256(blob).hexdigest()}")
    (LOGS / "modules.tsv").write_text("\n".join(rows) + "\n", encoding="utf-8")


def check_types(names, output):
    if "⋯" in output or "…" in output:
        raise ValueError("Lean abbreviated a type. See verification/types.log")
    # The pretty-printer prefixes constants with @ when they have implicit arguments.
    namespaces = "|".join(sorted({re.escape(name.partition(".")[0]) for name in names}))
    headings = list(re.finditer(r"^@?((?:" + namespaces + r")\.\S+?)(?=\.\{|\s|$)",
                                output, re.M))
    if [m[1] for m in headings] != names:
        raise ValueError("The kernel's printed type headers differ from audit/Types.lean")
    starts = [m.start() for m in headings] + [len(output)]
    results = {}
    for name, a, b in zip(names, starts, starts[1:]):
        body = output[a:b].strip()
        if not re.search(r"\s:\s", body):
            raise ValueError(f"No type annotation was printed for {name}")
        results[name] = body
    return results


def check_inventory(modules, names, output):
    """Compare both checked-in query lists with Lean's imported environment."""
    rows = [line.split("\t") for line in output.splitlines()]
    if not rows or any(len(row) != 2 or row[0] not in modules for row in rows):
        raise ValueError("The kernel declaration inventory has invalid module or name columns")
    exported = [row[1] for row in rows]
    if len(exported) != len(set(exported)) or set(exported) != set(names):
        raise ValueError("Declaration inventory and audit queries differ. "
                         f"Missing queries: {sorted(set(exported) - set(names))}. "
                         f"Extra queries: {sorted(set(names) - set(exported))}.")
    return {name: module for module, name in rows}


def check_axioms(names, output):
    pattern = (r"^'(.+?)' (?:depends on axioms:\s*\[([^\]]*)\]"
               r"|does not depend on any axioms)\s*$")
    rows = list(re.finditer(pattern, output, re.M))
    if [m[1] for m in rows] != names:
        raise ValueError("The kernel's axiom output differs from audit/Axioms.lean")
    results = {}
    for match in rows:
        axioms = {x.strip() for x in (match[2] or "").split(",") if x.strip()}
        if axioms - ALLOWED_AXIOMS:
            raise ValueError(f"Unexpected axioms for {match[1]}: {sorted(axioms - ALLOWED_AXIOMS)}")
        if match[1] == THEOREM and axioms != ALLOWED_AXIOMS:
            raise ValueError(f"The main theorem has a different axiom set: {sorted(axioms)}")
        results[match[1]] = AxiomRecord(frozenset(axioms), match.group().strip())
    return results


def compare_records(label, actual, published):
    """Both maps have already been checked against the complete list of queries."""
    for name in actual:
        if actual[name] != published[name]:
            raise ValueError(f"{label} differs from the published record for {name}")


def main():
    LOGS.mkdir(exist_ok=True)
    theorem_file = LOGS / "main-theorem.log"
    theorem_file.unlink(missing_ok=True)
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    for tool in ("lake", "git"):
        if not shutil.which(tool):
            raise SystemExit(f"{tool} is missing from PATH. See the repository README.")
    env = os.environ.copy()
    for key in ("PYTHONHOME", "PYTHONPATH", "PYTHONOPTIMIZE", "LEAN_PATH", "LEAN_SRC_PATH"):
        env.pop(key, None)
    env.update(PYTHONNOUSERSITE="1", PYTHONIOENCODING="utf-8")
    modules = project_modules()
    names = audit_names()
    with (LOGS / "star-checks.log").open("w", encoding="utf-8") as log:
        command([sys.executable, "-B", "scripts/star_checks.py"], log, ROOT, env)
    build_modules(modules, env)
    with (LOGS / "inventory.log").open("w", encoding="utf-8") as log:
        inventory = command(["lake", "env", "lean", "audit/Inventory.lean"], log, LEAN, env)
        origins = check_inventory(modules, names, inventory)
    table = (DATA / "lean-declarations.tsv").read_text(encoding="utf-8")
    header, rows = table.split("\n", 1)
    if header != "module\tdeclaration":
        raise ValueError("Invalid declaration table header")
    compare_records("Defining module", origins, check_inventory(modules, names, rows))
    with (LOGS / "types.log").open("w", encoding="utf-8") as log:
        types = check_types(names, command(["lake", "env", "lean", "audit/Types.lean"], log, LEAN, env))
    published_types = (DATA / "lean-types.txt").read_text(encoding="utf-8")
    compare_records("Declared type", types, check_types(names, published_types))
    with (LOGS / "axioms.log").open("w", encoding="utf-8") as log:
        axioms = check_axioms(names, command(["lake", "env", "lean", "audit/Axioms.lean"], log, LEAN, env))
    published_axioms = (DATA / "lean-axioms.txt").read_text(encoding="utf-8")
    compare_records("Transitive axioms", axioms, check_axioms(names, published_axioms))
    axiom_line = axioms[THEOREM].line
    theorem_file.write_text(types[THEOREM] + "\n\n" + axiom_line + "\n", encoding="utf-8")
    print(f"Rebuilt {len(modules)} modules. Verified complete types and axiom sets for "
          f"{len(names)} declarations.\n{axiom_line}")


if __name__ == "__main__":
    main()
