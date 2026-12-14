# Dimension bounds for universal compression of two quantum reflections

How small can a register be if the same two measurements must work for every input pair? The encoding can adapt to the input pair. The measurements on the register stay fixed.

Lean proves both register-dimension bounds of [Theorem 1.3](https://doi.org/10.5281/zenodo.25166295). Each input reflection is a complex Hermitian matrix whose square is the identity. The register observables are Hermitian contractions. A single isometry into the register and an environment gives both pullbacks, each equal to the corresponding input times a common contrast.

* **Construction.** For every integer L ≥ 1, dimension D = 2L+1 achieves contrast cos(π/(D+1)) for every finite input dimension.
* **Obstruction.** Even for qubit inputs alone, attaining contrast at least 1−ε for every pair requires D ≥ π/(4 arccos(1−ε)) when 0 < ε ≤ 1/64. The contrast may depend on the pair.

[Statement](lean/RegistryChallenge.lean) · [Proof](lean/RegistrySolution.lean) · [Guide](lean/WHAT_TO_READ.md) · [How to verify](lean/README.md)

The comparison covers the finite isometric formulation. The circuit and query bounds, CHSH score implications and distillation protocol are separate. The [twelve supporting results](lean/CLAIM_MAP.tsv) include deductions conditional on protocol and grid inputs.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
