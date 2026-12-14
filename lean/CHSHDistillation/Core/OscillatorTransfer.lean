-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import CHSHDistillation.Core.FlaggedBell

/-!
# Core Definitions for the Uniform Oscillator Witness and Finite Transfer Bound (Sections 4–5)

Defines the symplectic Gaussian realization matrix `M_τ`, the harmonic-measure
parameters `(ρ_*, R, B, δ₀, α₀, a_*, L_rad)` and diameter density `H_hm`, binary
entropy in nats and bits, the soft predictor and squeezed-vacuum probe parameters,
the paired two-qubit states `|U⟩, |V⟩`, the pair operators `A_pair, X_pair, Y_pair, H(z)`,
and the explicit transfer bounds `(W)`, `(M)`, `(T)`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace CHSHDistillation

/-- Symplectic position transformation matrix `M_τ` realizing `𝒢_{τ,y}`. -/
noncomputable def symplecticM (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let β := Real.sqrt |1 - τ|
  let s : ℝ := if τ ≤ 1 then 1 else -1
  !![Real.sqrt τ, β; -s * β, Real.sqrt τ]

/-- Harmonic-measure amplitude tolerance `ρ_* = h / 1000`. -/
noncomputable def oscRhoStar (h : ℝ) : ℝ := h / 1000

/-- Logarithm of the finite harmonic-measure radius `log R = 2^24 (12 + log(1 / ρ_*)) / h`. -/
noncomputable def oscLogR (h : ℝ) : ℝ :=
  ((2 : ℝ) ^ 24) * (12 + Real.log (1 / oscRhoStar h)) / h

/-- Finite harmonic-measure support radius `R = exp(oscLogR h)`. -/
noncomputable def oscR (h : ℝ) : ℝ := Real.exp (oscLogR h)

/-- Support square bound `B = (R + 1)²`. -/
noncomputable def oscB (h : ℝ) : ℝ := (oscR h + 1) ^ 2

/-- Harmonic-measure decay rate `δ₀ = h / 8`. -/
noncomputable def oscDelta0 (h : ℝ) : ℝ := h / 8

/-- Gaussian exponent `α₀ = 1/4 - h/8`. -/
noncomputable def oscAlpha0 (h : ℝ) : ℝ := (1 : ℝ) / 4 - h / 8

/-- Fixed pole height `a_* = 2^(-16)` in the upper half-disk. -/
noncomputable def oscAStar : ℝ := ((2 : ℝ) ^ 16)⁻¹

/-- Half-disk diameter harmonic-measure density `H_hm(t)`. -/
noncomputable def harmonicDensity (a L t : ℝ) : ℝ :=
  (a / Real.pi) * (1 / (t ^ 2 + a ^ 2) - L ^ 2 / (L ^ 4 + a ^ 2 * t ^ 2))

/-- Binary entropy in nats `h_bin(q) = -q log q - (1 - q) log(1 - q)` on `(0, 1)`, `0` outside. -/
noncomputable def binEntNat (q : ℝ) : ℝ :=
  if 0 < q ∧ q < 1 then -q * Real.log q - (1 - q) * Real.log (1 - q) else 0

/-- Binary entropy in bits `h₂(q) = h_bin(q) / log 2`. -/
noncomputable def binEnt2 (q : ℝ) : ℝ := binEntNat q / Real.log 2

/-- Soft sign predictor `p̂_+(q) = 1 / (1 + exp(-a_u q |q|))`. -/
noncomputable def softPredPlus (a_u q : ℝ) : ℝ :=
  (1 + Real.exp (-a_u * q * |q|))⁻¹

/-- Channel-adapted squeezed-vacuum probe variance `V = (4 τ α₀ - y)⁻¹`. -/
noncomputable def probeV (τ y h : ℝ) : ℝ := (4 * τ * oscAlpha0 h - y)⁻¹

/-- Kernel quadratic decay parameter `α_V = (y + 1/V) / (4τ)`. -/
noncomputable def probeAlpha (τ y V : ℝ) : ℝ := (y + V⁻¹) / (4 * τ)

/-- Kernel cross-coupling parameter `λ_V = α_V - τ / (4 (V + y))`. -/
noncomputable def probeLambda (τ y V : ℝ) : ℝ :=
  probeAlpha τ y V - τ / (4 * (V + y))

/-- Kernel prefactor `c_V = (2π τ (V + y))^(-1/2)`. -/
noncomputable def probeCV (τ y V : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * τ * (V + y)))⁻¹

/-- Winter's qubit-reference conditional entropy continuity shift (in nats). -/
noncomputable def winterShiftNat (ε : ℝ) : ℝ :=
  2 * ε * Real.log 2 + (1 + ε) * binEntNat (ε / (1 + ε))

/-- Paired two-qubit vacuum letter `|U⟩ = |00⟩`. -/
def pairU : Fin 2 × Fin 2 → ℂ := fun p =>
  if p = (0, 0) then 1 else 0

/-- Paired two-qubit excitation letter `|V⟩ = (|10⟩ + i |01⟩) / √2`. -/
noncomputable def pairV : Fin 2 × Fin 2 → ℂ := fun p =>
  if p = (1, 0) then ((Real.sqrt 2 : ℂ)⁻¹)
  else if p = (0, 1) then Complex.I * ((Real.sqrt 2 : ℂ)⁻¹)
  else 0

/-- Two-register pair annihilation operator `A_pair = (Z ⊗ I - i I ⊗ Z) / √(2 d₀)`. -/
noncomputable def pairA {d : ℕ} (Z : Matrix (Fin d) (Fin d) ℂ) (d₀ : ℝ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  ((Real.sqrt (2 * d₀) : ℂ)⁻¹) •
    (Matrix.kroneckerMap (· * ·) Z (1 : Matrix (Fin d) (Fin d) ℂ) -
      Complex.I • Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin d) (Fin d) ℂ) Z)

/-- Pair quadrature `X_pair = A_pair + A_pair†`. -/
noncomputable def pairX {d : ℕ} (Z : Matrix (Fin d) (Fin d) ℂ) (d₀ : ℝ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  pairA Z d₀ + (pairA Z d₀)ᴴ

/-- Pair quadrature `Y_pair = (A_pair - A_pair†) / i`. -/
noncomputable def pairY {d : ℕ} (Z : Matrix (Fin d) (Fin d) ℂ) (d₀ : ℝ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (-Complex.I) • (pairA Z d₀ - (pairA Z d₀)ᴴ)

/-- Pair Weyl generator `H(z) = z₁ X_pair + z₂ Y_pair`. -/
noncomputable def pairH {d : ℕ} (Z : Matrix (Fin d) (Fin d) ℂ) (d₀ : ℝ) (z₁ z₂ : ℝ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (z₁ : ℂ) • pairX Z d₀ + (z₂ : ℂ) • pairY Z d₀

/-- Symmetric-word occupancy factor `β_j = (∏_{i < j} (1 - i / M))^(1/2)`. -/
noncomputable def wordBeta (M j : ℕ) : ℝ :=
  Real.sqrt (∏ i ∈ Finset.range j, (1 - (i : ℝ) / (M : ℝ)))

/-- Word-expectation error bound `E_* = 2^32 n_cut^4 / (h² M)` from Eq. (M). -/
noncomputable def transferEStar (n_cut : ℕ) (h : ℝ) (M : ℕ) : ℝ :=
  ((2 : ℝ) ^ 32) * ((n_cut : ℝ) ^ 4) / (h ^ 2 * (M : ℝ))

/-- Half diamond-norm transfer bound `2^19 n_cut^4 / (h √M)` from Eq. (T). -/
noncomputable def transferDiamondBound (n_cut : ℕ) (h : ℝ) (M : ℕ) : ℝ :=
  ((2 : ℝ) ^ 19) * ((n_cut : ℝ) ^ 4) / (h * Real.sqrt (M : ℝ))

/-- Clipping scalar function `f_clip(r) = 1 / √(max 1 r)`. -/
noncomputable def clipFn (r : ℝ) : ℝ := (Real.sqrt (max 1 r))⁻¹

end CHSHDistillation
