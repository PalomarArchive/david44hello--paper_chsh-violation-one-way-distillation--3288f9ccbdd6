-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CHSHDistillation.Core.OscillatorTransfer

/-!
# Core Definitions for Adaptive Certification, Explicit Outer Code, and Memory No-Go (Sections 6, 7, 9, Appendix B)

Defines the central binomial probability, Theorem 1.1 and Proposition 7.1 error
formulas, the finite-length outer code error `E(n)` (Eq. (O)), the reflecting-walk
potential `f_k(j)`, the private-memory attack threshold `s_mem(k)`, the ideal CHSH
operator on `ℂ² ⊗ ℂ²`, and the maximally entangled state `|Φ_K⟩` on `ℂ^d ⊗ ℂ^d`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace CHSHDistillation

/-- Central binomial balance probability `C(2m, m) / 2^(2m)`. -/
noncomputable def centralBinomProb (m : ℕ) : ℝ :=
  (Nat.choose (2 * m) m : ℝ) / ((2 : ℝ) ^ (2 * m))

/-- Theorem 1.1 joint acceptance-and-failure upper bound. -/
noncomputable def thm11ErrorBound (n D : ℕ) (δ b_γ : ℝ) : ℝ :=
  ((4 * (n : ℝ) + 1) ^ 2) * Real.exp (-(n : ℝ) * δ ^ 2 / 2048) +
    (Nat.choose (2 * n + D ^ 4 - 1) (2 * n) : ℝ) *
      (Real.exp (-(n : ℝ) * δ ^ 2 / 512) + Real.exp (-b_γ * (n : ℝ)))

/-- Proposition 7.1 general-threshold joint acceptance-and-failure upper bound. -/
noncomputable def prop71ErrorBound (n D : ℕ) (η₁ η₂ e_comp : ℝ) : ℝ :=
  ((4 * (n : ℝ) + 1) ^ 2) * Real.exp (-(n : ℝ) * η₁ ^ 2 / 128) +
    (Nat.choose (2 * n + D ^ 4 - 1) (2 * n) : ℝ) *
      (Real.exp (-(n : ℝ) * η₂ ^ 2 / 32) + e_comp)

/-- Proposition B.1 explicit finite-length outer one-way code infidelity bound `E(n)` (Eq. (O)). -/
noncomputable def outerCodeErrorE (n m D : ℕ) (μ H_out : ℝ) : ℝ :=
  let ℓ := n / m
  6 * Real.exp (-((ℓ : ℝ) * μ ^ 2) / (1024 * H_out ^ 2)) +
    (Nat.choose (m * ℓ + D ^ 4 - 1) (m * ℓ) : ℝ) * Real.exp (-((ℓ : ℝ) * μ) / 8)

/-- Reflecting-walk potential `f_k(j) = j (j - 2k - 1) / (k + 1)` on `{0, ..., k}`. -/
noncomputable def walkPotential (k j : ℕ) : ℝ :=
  (j : ℝ) * ((j : ℝ) - 2 * (k : ℝ) - 1) / ((k : ℝ) + 1)

/-- Private classical memory attack threshold `s_mem(k) = 2√2 - (2√2 - 2) / (k + 1)`. -/
noncomputable def sMem (k : ℕ) : ℝ :=
  2 * Real.sqrt 2 - (2 * Real.sqrt 2 - 2) / ((k : ℝ) + 1)

/-- Ideal Bob CHSH reflection `B₀ = (Z_P + X) / √2`. -/
noncomputable def idealB0 : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (pauliZ + pauliX)

/-- Ideal Bob CHSH reflection `B₁ = (Z_P - X) / √2`. -/
noncomputable def idealB1 : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (pauliZ - pauliX)

/-- Bipartite CHSH operator `(A₀ + A₁) ⊗ B₀ + (A₀ - A₁) ⊗ B₁`. -/
def chshOp {dA dB : ℕ} (A₀ A₁ : Matrix (Fin dA) (Fin dA) ℂ)
    (B₀ B₁ : Matrix (Fin dB) (Fin dB) ℂ) :
    Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ :=
  Matrix.kroneckerMap (· * ·) (A₀ + A₁) B₀ + Matrix.kroneckerMap (· * ·) (A₀ - A₁) B₁

/-- Maximally entangled target vector `|Φ_K⟩ = K^(-1/2) ∑_{a < K} |a, a⟩` on `ℂ^d ⊗ ℂ^d`. -/
noncomputable def maxEntVec (K d : ℕ) : Fin d × Fin d → ℂ := fun p =>
  if p.1 = p.2 ∧ p.1.1 < K then ((Real.sqrt (K : ℝ) : ℂ)⁻¹) else 0

/-- Standard complex inner product `⟨φ, ψ⟩ = ∑_x conj(φ x) * ψ x` on `Fin n → ℂ`. -/
def vecInner {α : Type*} [Fintype α] (φ ψ : α → ℂ) : ℂ :=
  ∑ x : α, star (φ x) * ψ x

/-- Vector formed from a finite tensor-rank expansion `∑_{j < r} λ_j |u_j⟩ ⊗ |v_j⟩`. -/
def schmidtExpansion {d r : ℕ} (lam : Fin r → ℂ) (u v : Fin r → Fin d → ℂ) :
    Fin d × Fin d → ℂ := fun p =>
  ∑ j : Fin r, lam j * u j p.1 * v j p.2

end CHSHDistillation
