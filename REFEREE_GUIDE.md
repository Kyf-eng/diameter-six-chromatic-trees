# A guide for the referee

**Theorem 1.1.** Let $T$ and $S$ be finite simple unrooted trees. If $T$ has diameter six and their ordinary chromatic symmetric functions agree, then $T$ and $S$ are isomorphic. The diameter of $S$ is derived from the input. The main Lean theorem proves this statement for independently quantified vertex types.

The section, lemma and page numbers below refer to the 17-page manuscript in **v1.1.0**. The Lean and Python links and the reproduction commands use the same tag. [Manuscript](https://github.com/Kyf-eng/diameter-six-chromatic-trees/blob/v1.1.0/paper/paper.pdf) · [Tagged source](https://github.com/Kyf-eng/diameter-six-chromatic-trees/tree/v1.1.0) · [Release and PDF](https://github.com/Kyf-eng/diameter-six-chromatic-trees/releases/tag/v1.1.0)

## Read the reconstruction

| Place in the paper | What to check |
|---|---|
| Section 2, ordinary coefficients | Count marked vertices lying in one retained component. The triangular system gives their Steiner lengths and, for pairs, the diameter. In the two-colour sum, split the edges into those inside the marked set, those inside its complement and the crossing edges. This gives the degree identity used to recover the joint types. |
| Lemma 3.1, highest star layer | For a leafy centre, fix the $s-j$ roots contributing $L_i$ and choose $k$ of the remaining $j$ to join the centre. On p. 6, interchange the two binomial sums. The alternating inner sum vanishes for $m<j$ and equals one for $m=j$, leaving $Z_{c+j}/Z_c$ in (4), including $j=0$. For a bare centre, count equal-order terminals as distinct edge choices before collecting monomials and cancelling the common factor $C_+$. |
| Lemma 3.2, two bare wings at a leafy centre | For centre weights $c<c'$, use the coefficient of $u$ to eliminate $\sigma_1$ from the right-hand side of the constant-term identity before taking its linear term at the all-ones point. For $k_1=k_2$, inspect the coefficient $-1$ of $\sigma_1$ in $\Delta_0$. For $k_1\ne k_2$, set $\Delta_0=0$ and check the final assignment. The only possible index coincidence is $\rho_1=\sigma_0$, which occurs exactly when $c'=c+1$. [Two-wing identities](https://github.com/Kyf-eng/diameter-six-chromatic-trees/blob/v1.1.0/lean/DiameterSix/TwoBareWeights.lean) |
| Section 4, an adjacent pair of bare vertices | Separate the contributions with no nonbare red vertex. With a single nonbare red vertex, sum over the four possible third-colour subsets of the bare pair. Only its incidences with the two bare vertices alter the common background. |
| Section 5, a leafy centre | At $k_{\mathrm{tot}}=d_0$ both colour choices at the centre reach the same degree in $Y$. In $[t^2Y^{k_{\mathrm{tot}}}]J$, check why the all-roots term contributes $x^{w_{\mathrm{tot}}}$ exactly when $b=2$. |
| Section 6, a bare centre | Once the leafy wings are known, the highest layer gives all but the last elementary symmetric function of the bare-wing pools. Follow the extremal Steiner count in Lemma 6.3 to the product $\Psi$ used in Lemma 6.4. For a single bare wing, recover its pool from $D_{H_i}=(1-\Psi)^{-1}$. |
| Lemma 6.4, divided difference (p. 14) | Form the polynomial $\Delta V_N(X,Y)$ before substituting the candidates $E,E'$. Check that $V_N(E)$ has constant term one and that $E'\Delta V_N(E,E')$ has order at least $s\ge1$. Multiplying $E-E'$ by their sum preserves its first nonzero coefficient, contradicting the congruence modulo $v^{N+1}$ for $N=\operatorname{ord}_v(E-E')$. |

As a small test, give two bare wing roots the terminal-cluster multisets $\{2,2\},\{3,3\}$, and compare with two copies of $\{2,3\}$. Both trees have 13 vertices, a bare centre and an empty central pool. Their complete highest star layers coincide. A path of length six picks one outer leaf on each wing, giving $2\cdot4=8$ pairs in the first tree and $3\cdot3=9$ in the second. The verifier enumerates all 4,096 edge subsets of each tree. [Example 1.3 and the proof](https://github.com/Kyf-eng/diameter-six-chromatic-trees/blob/v1.1.0/paper/paper.pdf) · [Enumeration](https://github.com/Kyf-eng/diameter-six-chromatic-trees/blob/v1.1.0/scripts/star_checks.py)

## Follow the formal argument

1. Read `DiameterSix.Graph.OrdinaryCSFEq`, then the equivalence with equality in power-sum coordinates. Each monomial in the ordinary function involves finitely many colours. [Colour-polynomial definition and separation](https://github.com/Kyf-eng/diameter-six-chromatic-trees/blob/v1.1.0/lean/DiameterSix/ColorSeparation.lean)
2. Follow `DiameterSix.Cuts.classified_bare_of_csf` from the actual cutting coefficients. In the case of a bare centre, `DiameterSix.Cuts.signature_bare_center_after_leafy` combines the star data with recovered leafy wings. [Cut comparison](https://github.com/Kyf-eng/diameter-six-chromatic-trees/blob/v1.1.0/lean/DiameterSix/Reconstruction/CutsCompare.lean) · [Reconstruction after leafy wings](https://github.com/Kyf-eng/diameter-six-chromatic-trees/blob/v1.1.0/lean/DiameterSix/Reconstruction/CutsLeafyRecovery.lean)
3. Check how `DiameterSix.BareComparison.recover_remaining_on_levels` uses the Steiner information, and how `DiameterSix.iso_of_centralSignature_eq` assembles the unrooted isomorphism. The Lean index for a terminal of order $q$ is $q-2$. [Bare-wing comparison](https://github.com/Kyf-eng/diameter-six-chromatic-trees/blob/v1.1.0/lean/DiameterSix/BareComparison.lean) · [Isomorphism assembly](https://github.com/Kyf-eng/diameter-six-chromatic-trees/blob/v1.1.0/lean/DiameterSix/Reduction.lean)
4. Inspect `DiameterSix.diameterSix_against_arbitrary` and its hypotheses. The manuscript's diameter-at-most-six corollary additionally invokes the published result for smaller diameters. [Final declaration](https://github.com/Kyf-eng/diameter-six-chromatic-trees/blob/v1.1.0/lean/DiameterSix/Reconstruction/General.lean)

## Reproduce or report a finding

Prepare the pinned dependencies and run these commands from the root of the **v1.1.0** clone. [Installation instructions for v1.1.0](https://github.com/Kyf-eng/diameter-six-chromatic-trees/blob/v1.1.0/README.md#reproduce-the-proof)

~~~sh
python -B scripts/verify.py
python -B scripts/census.py --check data/census.json
python -B scripts/local_checks.py
~~~

The verifier writes the compiler transcript to `verification/build.log` and the main theorem's full type and three axioms to `verification/main-theorem.log`. The finite computations print their comparison results on standard output.

For a mathematical objection, identify the first disputed implication and the lemma, equation or Lean declaration that contains it. For a reproduction issue, include the output of `git rev-parse HEAD`, the compiler version, dependency source, failing command and corresponding log. The contact is Keyang Feng at **fkymit@gmail.com**. [Project issues](https://github.com/Kyf-eng/diameter-six-chromatic-trees/issues)
