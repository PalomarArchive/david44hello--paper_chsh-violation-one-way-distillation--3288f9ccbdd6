-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Core Definitions for Local Path Compression (Section 2)

Defines the path register of dimension `D = 2L + 1`, the fixed alternating-color
edge-swap Hermitian contractions `B₀, B₁`, the sine weights `ν_j`, the centered
alternating-word reflection products `U_{w_j}`, the compression isometry `V`,
its Heisenberg pullback channel `ℰ^*`, the contraction-to-reflection block
dilation, and the qubit reflection family `A₀ = Z_P, A₁(θ) = cos θ Z_P + sin θ X`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace CHSHDistillation

/-- Compressed local register dimension `D = 2L + 1` for path arm length `L`. -/
def pathDim (L : ℕ) : ℕ := 2 * L + 1

/-- Exact path-compression contrast `c_D = cos(π / (2L + 2))`. -/
noncomputable def pathContrast (L : ℕ) : ℝ :=
  Real.cos (Real.pi / (2 * (L : ℝ) + 2))

/-- Compression arm parameter `L = ⌈2π / √δ⌉` for CHSH gap `δ > 0`. -/
noncomputable def compressionL (δ : ℝ) : ℕ :=
  Nat.ceil (2 * Real.pi / Real.sqrt δ)

/-- Sine weight `ν_j = √(2 / (2L + 2)) sin(π (j + 1) / (2L + 2))` on vertex `j ∈ Fin (2L + 1)`. -/
noncomputable def pathWeight (L : ℕ) (j : Fin (2 * L + 1)) : ℝ :=
  Real.sqrt (2 / (2 * (L : ℝ) + 2)) *
    Real.sin (Real.pi * ((j.1 : ℝ) + 1) / (2 * (L : ℝ) + 2))

/-- Boundary-extended sine weight on `ℤ`, vanishing at `-1` and `2L + 1`. -/
noncomputable def pathWeightZ (L : ℕ) (j : ℤ) : ℝ :=
  Real.sqrt (2 / (2 * (L : ℝ) + 2)) *
    Real.sin (Real.pi * ((j : ℝ) + 1) / (2 * (L : ℝ) + 2))

/-- Fixed alternating-color edge-swap contraction `B_x` on `ℂ^(2L + 1)`:
`x = false` swaps `(2k, 2k + 1)` and vanishes on `2L`;
`x = true` swaps `(2k + 1, 2k + 2)` and vanishes on `0`. -/
def pathSwapMatrix (L : ℕ) (x : Bool) : Matrix (Fin (2 * L + 1)) (Fin (2 * L + 1)) ℂ :=
  Matrix.of fun i j =>
    if (i.1 + 1 = j.1 ∧ (i.1 % 2 == 1) = x) ∨ (j.1 + 1 = i.1 ∧ (j.1 % 2 == 1) = x) then 1 else 0

/-- Right-to-left alternating reflection product starting from vertex `0`. -/
def pathWordFromZero {d : ℕ} (A₀ A₁ : Matrix (Fin d) (Fin d) ℂ) :
    ℕ → Matrix (Fin d) (Fin d) ℂ
  | 0 => 1
  | j + 1 => pathWordFromZero A₀ A₁ j * (if j % 2 = 0 then A₀ else A₁)

/-- Centered alternating reflection word `U_{w_j}` with `U_{w_L} = I` and `U_{w_j}† U_{w_{j+1}} = A_{color(j)}`. -/
def pathWordOp {d : ℕ} (L : ℕ) (A₀ A₁ : Matrix (Fin d) (Fin d) ℂ) (j : ℕ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (pathWordFromZero A₀ A₁ L)ᴴ * pathWordFromZero A₀ A₁ j

/-- Compression isometry `V : ℂ^d → ℂ^(2L + 1) ⊗ ℂ^d` sending `|ψ⟩ ↦ ∑_j ν_j |j⟩ ⊗ U_{w_j}|ψ⟩`. -/
noncomputable def compressionIsometry {d : ℕ} (L : ℕ) (A₀ A₁ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (2 * L + 1) × Fin d) (Fin d) ℂ :=
  Matrix.of fun p c => (pathWeight L p.1 : ℂ) * pathWordOp L A₀ A₁ p.1.1 p.2 c

/-- Heisenberg pullback channel `ℰ^*(B) = V† (B ⊗ I_d) V` associated to `compressionIsometry`. -/
noncomputable def compressionPullback {d : ℕ} (L : ℕ) (A₀ A₁ : Matrix (Fin d) (Fin d) ℂ)
    (B : Matrix (Fin (2 * L + 1)) (Fin (2 * L + 1)) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  (compressionIsometry L A₀ A₁)ᴴ *
    Matrix.kroneckerMap (· * ·) B (1 : Matrix (Fin d) (Fin d) ℂ) *
    compressionIsometry L A₀ A₁

/-- Standard `2 × 2` block matrix assembly `[[M₀₀, M₀₁], [M₁₀, M₁₁]]`. -/
def block2x2 {d : ℕ} (M00 M01 M10 M11 : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ :=
  Matrix.of fun p q =>
    match p.1.1, q.1.1 with
    | 0, 0 => M00 p.2 q.2
    | 0, 1 => M01 p.2 q.2
    | 1, 0 => M10 p.2 q.2
    | _, _ => M11 p.2 q.2

/-- Reflection dilation `[[A, S], [S, -A]]` of a contraction `A` with `S² = I - A²`. -/
def dilationReflection {d : ℕ} (A S : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ :=
  block2x2 A S S (-A)

/-- Pauli identity matrix `I` on `ℂ²`. -/
def pauliI : Matrix (Fin 2) (Fin 2) ℂ := 1

/-- Pauli `Z_P` matrix on `ℂ²`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), 0; 0, -1]

/-- Pauli `X` matrix on `ℂ²`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(0 : ℂ), 1; 1, 0]

/-- Pauli `Y` matrix on `ℂ²`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(0 : ℂ), -Complex.I; Complex.I, 0]

/-- Qubit reflection family `A₁(θ) = cos θ Z_P + sin θ X` used in Proposition 2.2. -/
noncomputable def qubitA1 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos θ : ℂ) • pauliZ + (Real.sin θ : ℂ) • pauliX

/-- Two-dimensional Jordan-block operator `K_{φ,θ} = (1/2)(R₀(φ) ⊗ A₀ᵀ + R₁(φ) ⊗ A₁(θ)ᵀ)`
on `ℂ² ⊗ ℂ²`, where `R₀ = Z_P` and `R₁(φ) = cos φ Z_P + sin φ X`. -/
noncomputable def jordanBlockK (φ θ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((2 : ℂ)⁻¹) •
    (Matrix.kroneckerMap (· * ·) pauliZ pauliZᵀ +
      Matrix.kroneckerMap (· * ·) (qubitA1 φ) (qubitA1 θ)ᵀ)

/-- Scalar Jordan-block operator `K^{scal}_{s,θ} = (1/2)(I ⊗ A₀ᵀ + s I ⊗ A₁(θ)ᵀ)` (`s ∈ {±1}`). -/
noncomputable def jordanScalarK (s : ℝ) (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 : ℂ)⁻¹) • (pauliZᵀ + (s : ℂ) • (qubitA1 θ)ᵀ)

end CHSHDistillation
