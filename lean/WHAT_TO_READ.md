# Two reflections in one register

The [statement](RegistryChallenge.lean) and [solution](RegistrySolution.lean) compare one theorem, `ReflectionRegister.universal_dimension`. This is the register-dimension part of [Theorem 1.3](https://doi.org/10.5281/zenodo.25166295), with the construction of Lemma 2.1 and the dimension obstruction of Proposition 2.2.

## What has to stay fixed?

A reflection A is a complex Hermitian matrix with A² = I. A Hermitian contraction B satisfies B† = B and I−B² is positive semidefinite. Choose B₀ and B₁ before seeing the input pair. For each input pair A₀,A₁ on a d-dimensional space, the encoder may choose an environment dimension m and an isometry V into the tensor product of the D-dimensional register and the environment.

Discarding the environment gives a trace-preserving channel. The Lean definition uses the isometry directly. The two equalities have to hold with the same V and real contrast c.

```text
V†V = I
V†(B₀ ⊗ Iₘ)V = c A₀
V†(B₁ ⊗ Iₘ)V = c A₁
```

Allowing a separate encoder for each observable would change the problem.

## Construction

For each integer L ≥ 1, take D = 2L+1. Arrange the register basis along a path with alternating edge colors. The operator for a color swaps endpoints on every edge of that color and vanishes at unmatched vertices. These are Hermitian contractions.

At each vertex j attach a product of input reflections, chosen so that consecutive products differ by right multiplication by the reflection of the intervening color. The middle product is the identity. Multiply each product by the weight

```text
√(2/(D+1)) sin(π j/(D+1)),    j = 1,…,D.
```

The stacked operators form an isometry because the weights have squared sum one. Pulling back a swap sums the products of adjacent weights in both directions. Reversing the path exchanges the two colors and preserves the weights. The sine recurrence therefore gives both colors the same coefficient **cos(π/(D+1))**. The construction works for every finite input dimension.

The private construction in the comparison adapts [the path definitions](CHSHDistillation/Core/PathCompression.lean) and [the supporting calculation](CHSHDistillation/Proofs/C01.lean). The solution imports Mathlib alone.

## Why the register must grow

The converse permits both V and c to vary with the input pair. Assume c ≥ 1−ε for every pair of qubit reflections, where 0 < ε ≤ 1/64. The proof uses a whole circle of qubit inputs to avoid a separate decomposition into one- and two-dimensional blocks.

**Testing phases.** For each unit complex number z, take reflections with zero diagonal and upper-right entries 1 and the complex conjugate of z. The lower-left entries are fixed by Hermitian symmetry. The upper-right entry of the pullback of B₀ + zB₁ is 2c. Tensoring by an identity is contractive by Mathlib's norm bound for star homomorphisms. Compression by an isometry is also contractive. Hence

```text
2(1−ε) ≤ ‖B₀ + zB₁‖.
```

**One fixed spectrum.** For each B form a unitary block matrix with diagonal blocks B and −B and both off-diagonal blocks equal to the positive square root of I−B². The proof constructs the square root by functional calculus and proves commutation. The two resulting matrices T and S have dimension 2D. The original operators occupy the same corner. Thus, with U = T†S,

```text
‖B₀ + zB₁‖ ≤ ‖T + zS‖ = ‖I + zU‖.
```

The operator U is fixed before z varies. Since I + zU is normal, its norm equals the largest |1+zw| over eigenvalues w of U. All w have modulus one. The characteristic polynomial has degree 2D, so there are at most 2D distinct choices of w.

**Covering the circle.** For a fixed w, write t for the argument of zw taken in [−π,π]. Then |1+zw| = 2 cos(|t|/2). To reach 2(1−ε), the phase must satisfy |t| ≤ 2 arccos(1−ε). Each eigenvalue therefore covers at most 4 arccos(1−ε) radians. Lean integrates periodic arc indicators over a full turn so arcs crossing the chosen origin have the same bound. At least one indicator is one at each phase. Consequently

```text
2π ≤ 2D · 4 arccos(1−ε),    D ≥ π/(4 arccos(1−ε)).
```

The theorem bounds the register dimension for the stated finite isometries. General channel representation, oracle-query counts, coherent circuit implementation, the CHSH score application and distillation protocols are outside the comparison.

## Supporting library

The [claim map](CLAIM_MAP.tsv) describes twelve separate results from the [version 1.06 paper](https://github.com/david44hello/paper_chsh-violation-one-way-distillation/tree/v1.06). The map records hypotheses that matter for interpreting the claims.

| Declarations | Scope |
|---|---|
| c01–c02 | Path identities, block estimates, a dimension deduction from a supplied angular cover and query arithmetic from supplied distance bounds. The comparison derives the angular cover independently. |
| c03–c05 | Matrix identities, oscillator estimates and finite-dimensional transfer calculations under the displayed hypotheses |
| c06–c08 | Probability and coding estimates, grid coverage and number-state calculations |
| c09–c10 | Reflecting-walk, Bell calibration and Schmidt-rank estimates for the memory examples |
| c11–c12 | Selected deductions and consistency checks. Parts of c11 assume explicit [protocol and grid data](CHSHDistillation/Core/SynthesisInterfaces.lean). The witnesses in c12 establish consistency only. |

The [archived evidence](https://github.com/david44hello/paper_chsh-violation-one-way-distillation/tree/v1.06/evidence) includes the numerical calculations for 280 grid points. Neither those enclosures nor the two input records are premises of the compared proof.

## Checking the result

See [How to verify](README.md) and [PrintAxioms](PrintAxioms.lean). The permitted axioms are propositional extensionality, classical choice and quotient soundness. The independent statement module has one intentional placeholder. The proof replay excludes that module. For the extended comparison use `lake comparator --paranoid`.

With ripgrep, GNU time and the checkers installed, `bash scripts/kernel_replay.sh` performs native replay and checks the declaration export. The inventory reads the public, server and private parts of split modules. The safe export includes both definitions of `pathWordFromZero`. Their compiler-generated recursion helpers ending in `_unsafe_rec` are outside that export.

The six export runs use `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import`, `con-leche --verified`, `con-ron --verified` and bundled NanoDa. For a seventh run, pass the generated `export.ndjson.nanoda.json` to standalone NanoDa 0.4.32. These last two runs use different versions of the same checker. All seven export runs passed for these Lean inputs. Both versions of NanoDa reported zero type-checking errors and a separate pretty-printer error, “Unable to print axioms”. The probes above list the axioms directly.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
