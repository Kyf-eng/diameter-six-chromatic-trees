import DiameterSix
import Lean.Elab.Command

/-! List the public constants that the kernel actually imported from this project.
The first column is the defining module. Lean reserves underscore-prefixed
name components and numeric components for its private and internal constants.
Public generated constants, including structure recursors, are included. -/

run_cmd do
  let env ← Lean.getEnv
  let mut rows : Array String := #[]
  for (name, _) in env.constants do
    if !name.isInternalOrNum then
      if let some index := env.getModuleIdxFor? name then
        let moduleName := env.header.moduleNames[index.toNat]!
        if (`DiameterSix).isPrefixOf moduleName then
          rows := rows.push s!"{moduleName}\t{name}"
  for row in rows.qsort (· < ·) do
    IO.println row
