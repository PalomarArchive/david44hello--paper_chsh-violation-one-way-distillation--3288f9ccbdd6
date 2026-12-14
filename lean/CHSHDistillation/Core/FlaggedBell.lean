-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CHSHDistillation.Core.PathCompression

/-!
# Core Definitions for the Flagged Bell Interface (Section 3)

Defines the block-matrix half-score observable `H_half`, the deterministic flagged
Bell channel images `ρ₀, C'`, the flagged observable `Z'` in `(I, Z_P, X, Y)` order,
the unitary flag-parity permutation `J_flag`, the emergent Gaussian parameters
`(τ, y, h, d₀, w₀)`, and the phase-masked Bell states `|Φ_b⟩`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace CHSHDistillation

/-- Half-score block observable `H_half = [[0, Z₀], [Z₀†, 0]]` on `ℂ² ⊗ ℂ^{d_B}`. -/
def halfScoreOp {d : ℕ} (Z₀ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ :=
  block2x2 0 Z₀ Z₀ᴴ 0

/-- Block-diagonal assembly of four `d × d` matrices in `(I, Z_P, X, Y)` flag order. -/
def blockDiag4 {d : ℕ} (M0 M1 M2 M3 : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin 4 × Fin d) (Fin 4 × Fin d) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then
      match p.1.1 with
      | 0 => M0 p.2 q.2
      | 1 => M1 p.2 q.2
      | 2 => M2 p.2 q.2
      | _ => M3 p.2 q.2
    else 0

/-- Computational-basis `|0⟩⟨0|` image `ρ₀ = (1/2)(σ₀₀ ⊕ σ₀₀ ⊕ σ₁₁ ⊕ σ₁₁)` of `𝒯_σ`. -/
noncomputable def flaggedRho0 {d : ℕ} (σ00 σ11 : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin 4 × Fin d) (Fin 4 × Fin d) ℂ :=
  ((2 : ℂ)⁻¹) • blockDiag4 σ00 σ00 σ11 σ11

/-- Computational-basis `|1⟩⟨0|` image `C' = (1/2)(σ₁₀ ⊕ (-σ₁₀) ⊕ σ₁₀† ⊕ (-σ₁₀†))` of `𝒯_σ`. -/
noncomputable def flaggedC' {d : ℕ} (σ10 : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin 4 × Fin d) (Fin 4 × Fin d) ℂ :=
  ((2 : ℂ)⁻¹) • blockDiag4 σ10 (-σ10) σ10ᴴ (-σ10ᴴ)

/-- Flagged observable `Z' = Z₀ ⊕ (-Z₀) ⊕ Z₀† ⊕ (-Z₀†)` in `(I, Z_P, X, Y)` flag order. -/
def flaggedZ' {d : ℕ} (Z₀ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin 4 × Fin d) (Fin 4 × Fin d) ℂ :=
  blockDiag4 Z₀ (-Z₀) Z₀ᴴ (-Z₀ᴴ)

/-- Unitary flag-parity permutation `J_flag` swapping `I ↔ Z_P` (`0 ↔ 1`) and `X ↔ Y` (`2 ↔ 3`). -/
def flagParitySwap (d : ℕ) : Matrix (Fin 4 × Fin d) (Fin 4 × Fin d) ℂ :=
  Matrix.of fun p q =>
    if p.2 = q.2 ∧
      ((p.1.1 = 0 ∧ q.1.1 = 1) ∨ (p.1.1 = 1 ∧ q.1.1 = 0) ∨
       (p.1.1 = 2 ∧ q.1.1 = 3) ∨ (p.1.1 = 3 ∧ q.1.1 = 2))
    then 1 else 0

/-- Pauli-averaging channel `(1/4) ∑_{P ∈ {I, Z_P, X, Y}} P† M P` on `M₂(ℂ)`. -/
noncomputable def pauliAverage (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((4 : ℂ)⁻¹) •
    (pauliIᴴ * M * pauliI + pauliZᴴ * M * pauliZ +
      pauliXᴴ * M * pauliX + pauliYᴴ * M * pauliY)

/-- CHSH noise-gap parameter `h(γ) = 2 - 2 / (1 + γ / 2)²`. -/
noncomputable def bellH (γ : ℝ) : ℝ :=
  2 - 2 / (1 + γ / 2) ^ 2

/-- Moment difference `d₀ = a₀ - b₀`. -/
def bellD0 (a₀ b₀ : ℝ) : ℝ := a₀ - b₀

/-- Emergent Gaussian transmissivity `τ = g² / (a₀ - b₀)`. -/
noncomputable def bellTau (g a₀ b₀ : ℝ) : ℝ := g ^ 2 / (a₀ - b₀)

/-- Emergent Gaussian added noise `y = (a₀ + b₀ - g²) / (a₀ - b₀)`. -/
noncomputable def bellY (g a₀ b₀ : ℝ) : ℝ := (a₀ + b₀ - g ^ 2) / (a₀ - b₀)

/-- Combined second-moment parameter `w₀ = (a₀ + b₀) / (a₀ - b₀)`. -/
noncomputable def bellW0 (a₀ b₀ : ℝ) : ℝ := (a₀ + b₀) / (a₀ - b₀)

/-- Phase-masked Bell vector `|Φ_b⟩ = (|00⟩ + (-1)^b |11⟩) / √2` on `ℂ² ⊗ ℂ²`. -/
noncomputable def bellVec (b : Fin 2) : Fin 2 × Fin 2 → ℂ := fun p =>
  if p.1 = 0 ∧ p.2 = 0 then ((Real.sqrt 2 : ℂ)⁻¹)
  else if p.1 = 1 ∧ p.2 = 1 then
    (if b.1 = 0 then (1 : ℂ) else -1) * ((Real.sqrt 2 : ℂ)⁻¹)
  else 0

/-- Rank-one projector `|Φ_b⟩⟨Φ_b|` on `ℂ² ⊗ ℂ²`. -/
noncomputable def bellDensity (b : Fin 2) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q => bellVec b p * star (bellVec b q)

/-- Computational-basis product projector `|a b⟩⟨a b|` on `ℂ² ⊗ ℂ²`. -/
def compBasisDensity (a b : Fin 2) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q => if p = (a, b) ∧ q = (a, b) then 1 else 0

end CHSHDistillation
