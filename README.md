# Reconstructing trees of diameter six from the ordinary chromatic symmetric function

If a finite unrooted tree $T$ has diameter six, then its ordinary chromatic symmetric function determines it among all finite unrooted trees. The comparison tree may have any diameter. The manuscript also deduces the result for diameter at most six by invoking the published theorem for smaller diameters.

Read the [17-page paper (PDF)](https://github.com/Kyf-eng/diameter-six-chromatic-trees/releases/download/v1.1.0/paper.pdf) or its [LaTeX source](https://github.com/Kyf-eng/diameter-six-chromatic-trees/blob/v1.1.0/paper/paper.tex). The [referee guide](REFEREE_GUIDE.md) connects the proof to the Lean declarations and gives examples on which to test the reconstruction. The project contact is Keyang Feng. The manuscript's **Contributions and AI use** section describes the mathematical, programming and writing contributions.

Version **v1.1.0** includes the revised manuscript, the Lean proof, the Python checks and the census data. [Release v1.1.0](https://github.com/Kyf-eng/diameter-six-chromatic-trees/releases/tag/v1.1.0) · [Tagged source](https://github.com/Kyf-eng/diameter-six-chromatic-trees/tree/v1.1.0)

## Reproduce the proof

Use Git, Python 3.10 or newer with assertions enabled, and Lean 4.19.0. Python uses only its standard library. With elan installed, the file in the Lean project selects the compiler. Start in a fresh shell with `PYTHONPATH`, `PYTHONHOME`, `PYTHONOPTIMIZE`, `LEAN_PATH`, `LEAN_SRC_PATH` and `LEAN_SYSROOT` unset. [Lean installation](https://lean-lang.org/install/) · [Toolchain pin](lean/lean-toolchain)

~~~sh
git clone --branch v1.1.0 https://github.com/Kyf-eng/diameter-six-chromatic-trees.git
cd diameter-six-chromatic-trees
cd lean
lake exe cache get
cd ..
python -B scripts/verify.py
~~~

The cache step fetches the dependencies selected by the lockfile and their compiled mathlib artifacts. For an offline run, put copies of the nine matching Git checkouts, with their dependency build artifacts and `.git` directories, under `lean/.lake/packages/`. Start the verification in a fresh clone with `lean/.lake/build/` absent. The verifier checks each dependency's commit against the lockfile, cleans the project target and compiles its 103 source modules. The mathlib commit is `c44e0c8ee63ca166450922a373c7409c5d26b00b`. [Dependency lock](lean/lake-manifest.json)

The main declaration is `DiameterSix.diameterSix_against_arbitrary`. It takes two finite simple trees, an equality `G.diam = 6` and `DiameterSix.Graph.OrdinaryCSFEq G H`. It returns `Nonempty (G ≃g H)`. The input compares the proper-colouring polynomials on all finite alphabets. [Definition of the input](lean/DiameterSix/ColorSeparation.lean) · [Main theorem](lean/DiameterSix/Reconstruction/General.lean)

The kernel inventory contains 1,256 public constants from the project modules, including generated recursors and equation lemmas. Six are equations for mathlib walk operations generated in `DiameterSix.Assembly`. The verifier checks each full type and transitive axiom report by name and writes fresh output to `verification/types.log` and `verification/axioms.log`. The main declaration's own report is in `verification/main-theorem.log`. Its axiom set is `propext`, `Classical.choice` and `Quot.sound`. [Inventory](data/lean-declarations.tsv) · [Full types](data/lean-types.txt) · [Axioms](data/lean-axioms.txt) · [Audit queries](lean/audit)

## Reproduce the finite computations

Run both commands at the clone root.

~~~sh
python -B scripts/census.py --check data/census.json
python -B scripts/local_checks.py
~~~

The census reconstructs all 2,922 unlabelled diameter-six trees on 7 through 15 vertices from signed power-sum coefficients and compares each result with the tree's geometric centre. It also includes two 32-vertex examples and a diameter-seven control. The local checks test a conditional inversion on 242 trees, structural counts on 652 trees, and direct edge enumeration on three examples. The proof verifier runs a further check of the highest star layer and extremal Steiner counts. [Census certificate](data/census.json) · [Local checks](scripts/local_checks.py) · [Star-layer computation](scripts/star_checks.py)

## Build the manuscript

From the root of the **v1.1.0** clone, run Tectonic to build [paper/paper.pdf](paper/paper.pdf) from [paper/paper.tex](paper/paper.tex). The compiled PDF is also attached to the [v1.1.0 release](https://github.com/Kyf-eng/diameter-six-chromatic-trees/releases/tag/v1.1.0).

~~~sh
tectonic --keep-logs --outdir paper paper/paper.tex
~~~

The release materials are distributed under the [MIT License](LICENSE).
