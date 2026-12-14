-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CHSHDistillation.Core.SynthesisInterfaces
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Proof of C12 — Concrete Calibrations, Nonvacuity of Operational Interfaces, and Data Consistency with Archived Directed-Interval Ticks
-/

@[expose] public section

open scoped BigOperators Matrix

namespace CHSHDistillation

private lemma c12_bell_calibration :
    let σ00 : Matrix (Fin 2) (Fin 2) ℂ := !![((2 : ℂ)⁻¹), 0; 0, 0]
    let σ11 : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 0; 0, (2 : ℂ)⁻¹]
    let σ10 : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 0; (2 : ℂ)⁻¹, 0]
    let Z₀ : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), (Real.sqrt 2 : ℂ); 0, 0]
    let g := (Matrix.trace (flaggedZ' Z₀ * flaggedC' σ10)).re
    let a₀ := (Matrix.trace (flaggedRho0 σ00 σ11 * (flaggedZ' Z₀ * (flaggedZ' Z₀)ᴴ))).re
    let b₀ := (Matrix.trace (flaggedRho0 σ00 σ11 * ((flaggedZ' Z₀)ᴴ * flaggedZ' Z₀))).re
    g = Real.sqrt 2 ∧ a₀ = 2 ∧ b₀ = 0 ∧
    bellTau g a₀ b₀ = 1 ∧ bellY g a₀ b₀ = 0 := by
  intro σ00 σ11 σ10 Z₀ g a₀ b₀
  have hg : g = Real.sqrt 2 := by
    dsimp only [g, flaggedZ', flaggedC', blockDiag4, Z₀, σ10]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.conjTranspose_apply, Matrix.neg_apply, Fintype.sum_prod_type, Fin.sum_univ_four,
      Fin.sum_univ_two, Fin.isValue, smul_eq_mul, ↓reduceIte]
    norm_num
    ring
  have ha0 : a₀ = 2 := by
    dsimp only [a₀, flaggedRho0, flaggedZ', blockDiag4, Z₀, σ00, σ11]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.conjTranspose_apply, Matrix.neg_apply, Fintype.sum_prod_type, Fin.sum_univ_four,
      Fin.sum_univ_two, Fin.isValue, smul_eq_mul, ↓reduceIte]
    norm_num
  have hb0 : b₀ = 0 := by
    dsimp only [b₀, flaggedRho0, flaggedZ', blockDiag4, Z₀, σ00, σ11]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.conjTranspose_apply, Matrix.neg_apply, Fintype.sum_prod_type, Fin.sum_univ_four,
      Fin.sum_univ_two, Fin.isValue, smul_eq_mul, ↓reduceIte]
    norm_num
  refine ⟨hg, ha0, hb0, ?_, ?_⟩
  · unfold bellTau; rw [hg, ha0, hb0, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  · unfold bellY; rw [hg, ha0, hb0, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

theorem c12_data_consistency_and_interface_witnesses :
    (pathContrast 1 = Real.sqrt 2 / 2 ∧
      pathContrast 2 = Real.sqrt 3 / 2 ∧
      pathDim 100 = 201) ∧
    (let σ00 : Matrix (Fin 2) (Fin 2) ℂ := !![((2 : ℂ)⁻¹), 0; 0, 0]
      let σ11 : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 0; 0, (2 : ℂ)⁻¹]
      let σ10 : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 0; (2 : ℂ)⁻¹, 0]
      let Z₀ : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), (Real.sqrt 2 : ℂ); 0, 0]
      let g := (Matrix.trace (flaggedZ' Z₀ * flaggedC' σ10)).re
      let a₀ := (Matrix.trace (flaggedRho0 σ00 σ11 * (flaggedZ' Z₀ * (flaggedZ' Z₀)ᴴ))).re
      let b₀ := (Matrix.trace (flaggedRho0 σ00 σ11 * ((flaggedZ' Z₀)ᴴ * flaggedZ' Z₀))).re
      g = Real.sqrt 2 ∧ a₀ = 2 ∧ b₀ = 0 ∧
      bellTau g a₀ b₀ = 1 ∧ bellY g a₀ b₀ = 0) ∧
    (∀ (n D : ℕ) (η₁ η₂ e_comp : ℝ), 0 ≤ e_comp →
        Nonempty (AdaptiveProtocolBundle n D η₁ η₂ e_comp)) ∧
    Nonempty GridCoherentInfoCertificate ∧
    ((archived01MinLo : ℝ) / (dyadicScaleP : ℝ) > (1 : ℝ) / 500 ∧
      (archived01MinLo : ℝ) / (dyadicScaleP : ℝ) > (205051 : ℝ) / 10 ^ 8 ∧
      (archived01MinHi : ℝ) / (dyadicScaleP : ℝ) < (205052 : ℝ) / 10 ^ 8 ∧
      (archived516MinLo : ℝ) / (dyadicScaleP : ℝ) > (1 : ℝ) / 1000 ∧
      (archived516MinLo : ℝ) / (dyadicScaleP : ℝ) > (149052 : ℝ) / 10 ^ 8 ∧
      (archived516MinHi : ℝ) / (dyadicScaleP : ℝ) < (149053 : ℝ) / 10 ^ 8 ∧
      0 < fockWeight (lossTransmissivity 1 witness516RGrid)
        (ampParam 1 witness516RGrid) 5 10 2) := by
  refine ⟨?_, c12_bell_calibration, ?_, ?_, ?_⟩
  · -- Part 1: low-L path compression values
    refine ⟨?_, ?_, rfl⟩
    · unfold pathContrast
      have h : Real.pi / (2 * ((1 : ℕ) : ℝ) + 2) = Real.pi / 4 := by norm_num
      rw [h, Real.cos_pi_div_four]
    · unfold pathContrast
      have h : Real.pi / (2 * ((2 : ℕ) : ℝ) + 2) = Real.pi / 6 := by norm_num
      rw [h, Real.cos_pi_div_six]
  · -- Part 3: Nonempty AdaptiveProtocolBundle
    intro n D η₁ η₂ e_comp he
    refine ⟨{
      p_acc := 0
      F_acc := 1
      p_mismatch := 0
      p_mock_fail := 0
      p_unbal_mismatch := 0
      p_iid_fail := 0
      hp_acc_nonneg := le_rfl
      hF_acc_le_one := le_rfl
      h_union := by norm_num
      h_unbal_nonneg := le_rfl
      h_balance := by norm_num
      h_azuma := Real.exp_nonneg _
      h_ckr := by norm_num
      h_iid_dichotomy := add_nonneg (Real.exp_nonneg _) he
    }⟩
  · -- Part 4: Nonempty GridCoherentInfoCertificate
    refine ⟨{
      Ic01 := fun _ _ => 1
      Ic516 := fun _ _ => 1
      h_dp01 := fun _ _ _ _ _ _ _ _ => le_rfl
      h_dp516 := fun _ _ _ _ _ _ _ _ => le_rfl
      h_grid01 := fun _ _ _ => by norm_num
      h_grid516 := fun _ _ _ => by norm_num
    }⟩
  · -- Part 5: archived ticks and positive fockWeight
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold archived01MinLo dyadicScaleP; norm_num
    · unfold archived01MinLo dyadicScaleP; norm_num
    · unfold archived01MinHi dyadicScaleP; norm_num
    · unfold archived516MinLo dyadicScaleP; norm_num
    · unfold archived516MinLo dyadicScaleP; norm_num
    · unfold archived516MinHi dyadicScaleP; norm_num
    · unfold fockWeight ampParam lossTransmissivity witness516RGrid
      norm_num [Nat.choose]

end CHSHDistillation
