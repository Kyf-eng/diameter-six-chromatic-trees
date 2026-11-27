# A guide for the referee

**Theorem 1.1.** Let $T$ and $S$ be finite simple unrooted trees. If $T$ has diameter six and their ordinary chromatic symmetric functions agree, then $T$ and $S$ are isomorphic. The diameter of $S$ is derived from the input. The main Lean theorem proves this statement for independently quantified vertex types.

All references below refer to **v1.0.0**. [Manuscript](paper/paper.pdf) · [Public repository](https://github.com/Kyf-eng/diameter-six-chromatic-trees) · [Tagged edition and PDF](https://github.com/Kyf-eng/diameter-six-chromatic-trees/releases/tag/v1.0.0)

## Read the reconstruction

| Place in the paper | What to check |
|---|---|
| Section 2, ordinary coefficients | Count marked vertices lying in one retained component. The triangular system gives their Steiner lengths and, for pairs, the diameter. In the two-colour sum, split the edges into those inside the marked set, those inside its complement and the crossing edges. This gives the degree identity used to recover the joint types. |
| Lemma 3.1, highest star layer | Track a single set of retained core edges. Two terminals of the same order are still distinct choices. Only after summing over choices do they contribute to the same monomial. Identify the common nonzero factor cancelled when two sets of ordinary data agree. |
| Lemma 3.2, two bare wings at a leafy centre | For two proposed centre weights compare the coefficient of $u$ and the constant term. Eliminate $h$ before differentiating at the all-ones point. When the two pool cardinalities $k,l$ agree, inspect the coefficient of $h$ in $K_0$. When they differ, restrict to $K_0=0$ and check that the contradiction still works if $b'=g$. [Two-wing identities](lean/DiameterSix/TwoBareWeights.lean) |
| Section 4, an adjacent pair of bare vertices | Separate the contributions with no nonbare red vertex. With a single nonbare red vertex, sum over the four possible third-colour subsets of the bare pair. Only its incidences with the two bare vertices alter the common background. |
| Section 5, a leafy centre | At $K_*=d_0$ both colour choices at the centre reach the same degree in $Y$. At order $t^2$, determine which term survives when there are exactly two wings. |
| Section 6, a bare centre | Once the leafy wings are known, the highest layer gives all but the last elementary symmetric function of the bare-wing pools. Follow the extremal Steiner count through Lemmas 6.3 and 6.4. In the one-bare-wing case only the last term is needed. |

As a small test, give two bare wing roots the terminal-cluster multisets $\{2,2\},\{3,3\}$, and compare with two copies of $\{2,3\}$. Both trees have 13 vertices, a bare centre and an empty central pool. Their complete highest star layers coincide. A path of length six picks one outer leaf on each wing, giving $2\cdot4=8$ pairs in the first tree and $3\cdot3=9$ in the second. The verifier enumerates all 4,096 edge subsets of each tree. [Example 1.3 and the proof](paper/paper.pdf) · [Enumeration](scripts/star_checks.py)

## Follow the formal argument

1. Read `DiameterSix.Graph.OrdinaryCSFEq`, then the equivalence with equality in power-sum coordinates. Each monomial in the ordinary function involves finitely many colours. [Colour-polynomial definition and separation](lean/DiameterSix/ColorSeparation.lean)
2. Follow `DiameterSix.Cuts.classified_bare_of_csf` from the actual cutting coefficients. In the case of a bare centre, `DiameterSix.Cuts.signature_bare_center_after_leafy` combines the star data with recovered leafy wings. [Cut comparison](lean/DiameterSix/Reconstruction/CutsCompare.lean) · [Reconstruction after leafy wings](lean/DiameterSix/Reconstruction/CutsLeafyRecovery.lean)
3. Check how `DiameterSix.BareComparison.recover_remaining_on_levels` uses the Steiner information, and how `DiameterSix.iso_of_centralSignature_eq` assembles the unrooted isomorphism. The Lean index for a terminal of order $q$ is $q-2$. [Bare-wing comparison](lean/DiameterSix/BareComparison.lean) · [Isomorphism assembly](lean/DiameterSix/Reduction.lean)
4. Inspect `DiameterSix.diameterSix_against_arbitrary` and its hypotheses. The manuscript's diameter-at-most-six corollary additionally invokes the published result for smaller diameters. [Final declaration](lean/DiameterSix/Reconstruction/General.lean)

## Reproduce or report a finding

Prepare the pinned dependencies as in the [installation instructions](README.md#reproduce-the-proof). Run these commands from the root of the tagged clone.

~~~sh
python -B scripts/verify.py
python -B scripts/census.py --check data/census.json
python -B scripts/local_checks.py
~~~

The verifier writes the compiler transcript to `verification/build.log` and the main theorem's full type and three axioms to `verification/main-theorem.log`. The finite computations print their comparison results on standard output.

For a mathematical objection, identify the first disputed implication and the lemma, equation or Lean declaration that contains it. For a reproduction issue, include the output of `git rev-parse HEAD`, the compiler version, dependency source, failing command and corresponding log. The contact is Keyang Feng at **fkymit@gmail.com**. [Project issues](https://github.com/Kyf-eng/diameter-six-chromatic-trees/issues)
