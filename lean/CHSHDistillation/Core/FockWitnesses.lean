-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Core Definitions for Fock-Pair Witnesses and Appendix A (Section 8 & Appendix A)

Defines the receiver-degradation map, the pure-loss + quantum-limited amplifier
factorization `(s, b)`, the finite covering grids for `{0, 1}` (`135` points) and
`{5, 16}` (`145` points), the general number-state transition weights `w_i(m, n)`,
the explicit `{0, 1}` spectrum and overflow masses, and the archived dyadic ticks
from the paper repository. Paths under `evidence/` refer to the archived paper tag
linked in the proof guide.
-/

@[expose] public section

open scoped BigOperators

namespace CHSHDistillation

/-- Receiver degradation noise `r' = r + |η_j - η|` onto grid point `η_j`. -/
def degradeNoise (r η η_j : ℝ) : ℝ := r + |η_j - η|

/-- Pure-loss transmissivity `s = 2 / (1 + η + r)` in the loss-then-amplifier decomposition. -/
noncomputable def lossTransmissivity (η r : ℝ) : ℝ := 2 / (1 + η + r)

/-- Inverse amplifier gain `b = s η` in the loss-then-amplifier decomposition. -/
noncomputable def ampParam (η r : ℝ) : ℝ := lossTransmissivity η r * η

/-- Uniform covering grid point `η_j = 1 + j / 100`. -/
noncomputable def gridEta (j : ℤ) : ℝ := 1 + (j : ℝ) / 100

/-- Maximum continuum noise `r_max = 2/3` for the `{0, 1}` witness (`S ≥ √(24/5)`). -/
noncomputable def witness01RMax : ℝ := (2 : ℝ) / 3

/-- Degraded grid noise `r_j = 403/600 = 2/3 + 1/200` for the `{0, 1}` witness. -/
noncomputable def witness01RGrid : ℝ := (403 : ℝ) / 600

/-- Maximum continuum noise `r_max = 18/25` for the `{5, 16}` witness (`S ≥ √(200/43)`). -/
noncomputable def witness516RMax : ℝ := (18 : ℝ) / 25

/-- Degraded grid noise `r_j = 29/40 = 18/25 + 1/200` for the `{5, 16}` witness. -/
noncomputable def witness516RGrid : ℝ := (29 : ℝ) / 40

/-- General loss-then-amplifier transition probability `w_i(m, n_fock)` (zero outside support). -/
def fockWeight (s b : ℝ) (m n_fock i : ℕ) : ℝ :=
  if i ≤ m ∧ m - i ≤ n_fock then
    (Nat.choose m i : ℝ) * s ^ (m - i) * (1 - s) ^ i *
      (Nat.choose n_fock (m - i) : ℝ) * b ^ (m - i + 1) * (1 - b) ^ (n_fock - (m - i))
  else 0

/-- `{0, 1}` witness reference-0 output mass `a_i = p₀ b (1 - b)^i`. -/
def lowA (p₀ b : ℝ) (i : ℕ) : ℝ := p₀ * b * (1 - b) ^ i

/-- `{0, 1}` witness lost-excitation reference-1 mass `l_i = p₁ (1 - s) b (1 - b)^i`. -/
def lowL (p₁ s b : ℝ) (i : ℕ) : ℝ := p₁ * (1 - s) * b * (1 - b) ^ i

/-- `{0, 1}` witness transmitted-excitation reference-1 mass `t_i`. -/
def lowT (p₁ s b : ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => p₁ * s * ((i + 1 : ℕ) : ℝ) * b ^ 2 * (1 - b) ^ i

/-- Total `{0, 1}` witness reference-1 output mass `d_i = l_i + t_i`. -/
def lowD (p₁ s b : ℝ) (i : ℕ) : ℝ := lowL p₁ s b i + lowT p₁ s b i

/-- `{0, 1}` witness reference-0 overflow mass above cutoff `C`: `u_ov = p₀ (1 - b)^(C + 1)`. -/
def lowUov (p₀ b : ℝ) (C : ℕ) : ℝ := p₀ * (1 - b) ^ (C + 1)

/-- `{0, 1}` witness reference-1 overflow mass above cutoff `C`. -/
def lowVov (p₁ s b : ℝ) (C : ℕ) : ℝ :=
  p₁ * ((1 - b) ^ (C + 1) + s * ((C + 1 : ℕ) : ℝ) * b * (1 - b) ^ C)

/-- Dyadic tick denominator `P = 2^88` from Appendix A.1. -/
def dyadicScaleP : ℕ := 2 ^ 88

/-- Archived lower tick at minimizing index `j = 3` (`η = 103/100`) in `evidence/profile_rational.out`. -/
def archived01MinLo : ℕ := 634604551207763000476720

/-- Archived upper tick at minimizing index `j = 3` (`η = 103/100`) in `evidence/profile_rational.out`. -/
def archived01MinHi : ℕ := 634604551207763000527741

/-- Archived lower tick at minimizing index `j = 0` (`η = 1`) in `evidence/profile_high_rational.out`. -/
def archived516MinLo : ℕ := 461294430783346258520455

/-- Archived upper tick at minimizing index `j = 0` (`η = 1`) in `evidence/profile_high_rational.out`. -/
def archived516MinHi : ℕ := 461294430783346258615633

end CHSHDistillation
