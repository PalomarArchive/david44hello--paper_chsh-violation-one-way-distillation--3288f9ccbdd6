# Dimension bounds for universal compression of two quantum reflections

See [the paper](https://doi.org/10.5281/zenodo.25166295), Theorem 1.3, Lemma 2.1 and Proposition 2.2.

The [sole comparison](RegistryChallenge.lean) proves the two register-dimension bounds. A fixed pair of Hermitian contractions in dimension D = 2L+1, L ≥ 1, realizes all finite pairs of reflections at contrast cos(π/(D+1)). One isometry gives both pullbacks. Conversely, if a fixed pair realizes all qubit reflection pairs at possibly varying contrast at least 1−ε, then D ≥ π/(4 arccos(1−ε)) for 0 < ε ≤ 1/64.

The [proof](RegistrySolution.lean) imports only Mathlib. The [guide](WHAT_TO_READ.md) distinguishes this theorem from the [twelve supporting results](CLAIM_MAP.tsv), including the conditional protocol and grid deductions. The comparison excludes circuit implementation, oracle queries, the CHSH score application and distillation.

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads pinned dependencies. The independent statement module has one deliberate placeholder. The solution and supporting library have none. The command checks axiom dependencies for 13 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Use `lake comparator` here to compare the proof against the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
