/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Basic.Complex.Basic

/-! # Dimension bounds for a universal two-observable register

The register-dimension part of Theorem 1.3. A fixed pair of Hermitian
contractions must reproduce both input reflections through the same
channel, which may depend on the pair. The converse needs only qubit
inputs. Query complexity and distillation protocols are separate.
-/

@[expose] public section
noncomputable section
namespace ReflectionRegister
open scoped Matrix ComplexOrder

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {d D m : ℕ}

def reflection (A : Square d) : Prop := Aᴴ = A ∧ A * A = 1

def contraction (B : Square D) : Prop := Bᴴ = B ∧ (1 - B * B).PosSemidef

/-- Heisenberg pullback for a register of size D and an environment of size m. -/
def pull (V : Matrix (Fin D × Fin m) (Fin d) ℂ) (B : Square D) : Square d :=
  Vᴴ * Matrix.kroneckerMap (· * ·) B (1 : Square m) * V

/-- One isometry for both observables. Discarding its environment
gives a trace-preserving channel with the indicated contrast. -/
def realizes (B₀ B₁ : Square D) (A₀ A₁ : Square d) (c : ℝ) : Prop :=
  ∃ (m : ℕ) (V : Matrix (Fin D × Fin m) (Fin d) ℂ),
    Vᴴ * V = 1 ∧ pull V B₀ = (c : ℂ) • A₀ ∧ pull V B₁ = (c : ℂ) • A₁

/-- For each L ≥ 1 there is a fixed register pair in dimension 2L+1
with contrast cos(π/(2L+2)) for every finite input dimension.
Conversely, even if contrast and channel may depend on the qubit pair,
achieving contrast at least 1−ε on every pair requires dimension
at least π/(4 arccos(1−ε)) for 0 < ε ≤ 1/64. -/
theorem universal_dimension :
    (∀ L : ℕ, 1 ≤ L → ∃ B₀ B₁ : Square (2*L+1),
      contraction B₀ ∧ contraction B₁ ∧
      ∀ {d : ℕ} (A₀ A₁ : Square d), reflection A₀ → reflection A₁ →
        realizes B₀ B₁ A₀ A₁ (Real.cos (Real.pi / (2 * (L : ℝ) + 2)))) ∧
    (∀ (D : ℕ) (B₀ B₁ : Square D), contraction B₀ → contraction B₁ →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1/64 →
      (∀ A₀ A₁ : Square 2, reflection A₀ → reflection A₁ →
        ∃ c : ℝ, 1 - ε ≤ c ∧ realizes B₀ B₁ A₀ A₁ c) →
      Real.pi / (4 * Real.arccos (1 - ε)) ≤ (D : ℝ)) := by
  sorry

end ReflectionRegister
