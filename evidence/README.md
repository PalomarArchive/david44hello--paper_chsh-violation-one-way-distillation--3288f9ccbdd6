# Verification of two finite inputs and local operations
## Version 0.10 · Standalone reference calculations for the two comparison grids, cutoff constants, path compression and flagged Bell measurement.

Use a writable directory with Python 3.11 or later. The reference run used CPython 3.14.4 with assertions enabled. All scripts here use the standard library. No network connection, numerical package, or accelerator is needed.

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py --test
python3 -B verify_bell_compressor.py --test
```

The first Python command recomputes the two rational proofs and both decimal grids in a fresh temporary directory. It checks the five archived output files byte for byte. The source hashes must match. The second command runs supplementary floating-point controls. For a quick consistency check of the archived intervals alone, use

```sh
python3 -B compare_profiles.py --test
```

## Interpreting the evidence

1. The low input has probability 1/3 at level 0 and 2/3 at level 1. The high input has equal probabilities at levels 5 and 16. The reference preserves the two branches coherently. Receiver overflow goes to one flag carrying the unnormalized reference population.
2. The integer outputs give the grid index, reciprocal gain, lower tick and upper tick in nats, with tick size 2^(-88). The high calculation imports the low calculation's interval functions. The independent decimal calculation directly adds matched environment amplitudes. Its output gives the input label, index and two decimal endpoints in nats. All 280 decimal intervals fit inside the corresponding integer intervals. The comparison checks each index, rejects four corrupted fixtures, and verifies that each minimizing interval is isolated from all others on that grid.
3. The finite grids are sufficient because the continuous family degrades to the grid by a receiver channel before the flagged projection. The manuscript proves this and separately bounds the tail at the original receiver. The numerical statements do not assert an optimum over all possible inputs.
4. The exact calculation in `identities.py` works modulo the polynomial X^(2L+2)+1 for L from 1 to 128. It checks both path colors, the normalized weights, cancellation of adjacent equal reflections, Bell matrix units in I,Z,X,Y order, and the rational constants in the example. Two deliberately corrupted identities must fail. This finite check supplements the proof for all L.
5. The random calculation uses signed permutations in dimensions 1 through 9. These admit additional word relations because they generate a finite group. It also applies Bell bras to random complex density matrices, checking the half-score and the gain and noise bounds when the score is strict. These floating-point controls are separate from the interval proofs.
