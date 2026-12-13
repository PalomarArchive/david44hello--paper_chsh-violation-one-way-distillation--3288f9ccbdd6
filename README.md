# Every Strict CHSH Violation Certifies Linear-Rate One-Way Distillation for Memoryless Devices

**Author:** Dave Goel  
**Version:** v1.06 (December 13, 2026)  
**Zenodo DOI (all versions):** [10.5281/zenodo.25166295](https://doi.org/10.5281/zenodo.25166295)  

## Overview

This repository accompanies the standalone preprint:

> **Every Strict CHSH Violation Certifies Linear-Rate One-Way Distillation for Memoryless Devices**  
> Dave Goel

Every strict violation of the Clauser–Horne–Shimony–Holt (CHSH) inequality is known to certify two-way distillable entanglement for independent copies, yet adaptive non-i.i.d. rate bounds vanish across the weak-violation gap between 2 and roughly 2.2. For separated-site measurement devices whose effects on each arriving system are fixed by public classical history (with no hidden cross-round memory), we prove that every strict CHSH violation certifies linear-rate, strictly one-way (feedback-free) entanglement distillation against arbitrary correlated, sequentially adaptive finite-dimensional sources with no common dimension bound. We also establish matching $\Theta(\delta^{-1/2})$ dimension and query bounds for reflection compression at gap $\delta > 0$, certify explicit few-excitation witnesses inside the gap, and prove explicit private-memory attacks showing why forbidding hidden cross-round device memory is necessary.

## Contents

- `paper/chsh_violation_one_way_distillation_v1.06.pdf` — Standalone preprint (32 pages, 3 figures, 3 tables).
- `paper/chsh_violation_one_way_distillation_v1.06.tex` — Single-source self-contained LaTeX file compiling identically to the PDF above.
- `evidence/` — Self-contained Python 3.11+ standard-library verification archive (`14` files + `SHA256SUMS`, zero external dependencies) certifying all `280` directed-interval Gaussian-channel enclosures (`{0,1}` and `{5,16}` Fock-pair witnesses) and polynomial/Bell-unit identities.

## Deterministic Verification Replay

From inside `evidence/` (Python 3.11+ standard library only; no external packages required):

```sh
sha256sum -c SHA256SUMS
python3 -B compare_profiles.py --test
python3 -B replay.py --test
python3 -B verify_bell_compressor.py --test
```

See `evidence/README.md` for full details on each script and archived output file.

## License

All rights reserved.
