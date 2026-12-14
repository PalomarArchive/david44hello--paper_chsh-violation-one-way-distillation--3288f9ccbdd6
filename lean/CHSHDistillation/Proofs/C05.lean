-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CHSHDistillation.Core.OscillatorTransfer
public import CHSHDistillation.Core.AdaptiveAndNoGo
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Proof of C05: Paired Encoding Moments and Scalar Transfer / Clipping Estimates (Section 5, Lemma 5.1)
-/

@[expose] public section

open scoped BigOperators Matrix

namespace CHSHDistillation

private lemma c05_part1 :
    vecInner pairU pairU = 1 ∧ vecInner pairV pairV = 1 ∧ vecInner pairU pairV = 0 ∧
    Matrix.kroneckerMap (· * ·) pauliZ pauliZ *ᵥ pairU = pairU ∧
    Matrix.kroneckerMap (· * ·) pauliZ pauliZ *ᵥ pairV = -pairV := by
  have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsq2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [vecInner, pairU]
  · simp only [vecInner, pairV, Fintype.sum_prod_type, Fin.sum_univ_two, Prod.mk.injEq,
      zero_ne_one, one_ne_zero, and_self, and_false, false_and, ↓reduceIte,
      mul_zero, zero_add, add_zero, Complex.star_def, map_mul, map_inv₀,
      Complex.conj_I, Complex.conj_ofReal]
    field_simp [hsq2_ne]
    linear_combination -Complex.I_sq - hsq2
  · simp [vecInner, pairU, pairV, Fintype.sum_prod_type, Fin.sum_univ_two]
  · ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, pauliZ, pairU]
  · ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, pauliZ, pairV]

private lemma trace_kron_mul {d : ℕ} (A B C D : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace (Matrix.kroneckerMap (· * ·) A B * Matrix.kroneckerMap (· * ·) C D) =
      Matrix.trace (A * C) * Matrix.trace (B * D) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

private lemma c05_part2 {d : ℕ} (ρ Z C : Matrix (Fin d) (Fin d) ℂ) (a b g d₀ : ℝ)
    (hd0 : 0 < d₀) (hd0_eq : d₀ = a - b) (hg : 0 ≤ g) (hρH : ρᴴ = ρ)
    (hTrρ : Matrix.trace ρ = 1) (hTrρZ : Matrix.trace (ρ * Z) = 0)
    (hTra : Matrix.trace (ρ * (Z * Zᴴ)) = (a : ℂ))
    (hTrb : Matrix.trace (ρ * (Zᴴ * Z)) = (b : ℂ))
    (hTrg : Matrix.trace (Z * C) = (g : ℂ)) :
    Matrix.trace (Matrix.kroneckerMap (· * ·) ρ ρ * pairA Z d₀) = 0 ∧
    Matrix.trace (Matrix.kroneckerMap (· * ·) ρ ρ * (pairA Z d₀ * pairA Z d₀)) = 0 ∧
    Matrix.trace (Matrix.kroneckerMap (· * ·) ρ ρ * (pairA Z d₀ * (pairA Z d₀)ᴴ)) =
      ((a / d₀ : ℝ) : ℂ) ∧
    Matrix.trace (Matrix.kroneckerMap (· * ·) ρ ρ * ((pairA Z d₀)ᴴ * pairA Z d₀)) =
      ((b / d₀ : ℝ) : ℂ) ∧
    (((Real.sqrt 2 : ℂ)⁻¹) *
      (Matrix.trace (pairA Z d₀ * Matrix.kroneckerMap (· * ·) C ρ) +
        Complex.I * Matrix.trace (pairA Z d₀ * Matrix.kroneckerMap (· * ·) ρ C)) =
      ((Real.sqrt (bellTau g a b) : ℝ) : ℂ)) ∧
    (((Real.sqrt 2 : ℂ)⁻¹) *
      (Matrix.trace (pairA Z d₀ * Matrix.kroneckerMap (· * ·) Cᴴ ρ) -
        Complex.I * Matrix.trace (pairA Z d₀ * Matrix.kroneckerMap (· * ·) ρ Cᴴ)) = 0) ∧
    (∀ z₁ z₂ z₁' z₂' : ℝ,
      Matrix.trace (Matrix.kroneckerMap (· * ·) ρ ρ *
        (pairH Z d₀ z₁ z₂ * pairH Z d₀ z₁' z₂')) =
        ((bellW0 a b * (z₁ * z₁' + z₂ * z₂') : ℝ) : ℂ) +
          Complex.I * ((z₁ * z₂' - z₂ * z₁' : ℝ) : ℂ)) := by
  let I_d : Matrix (Fin d) (Fin d) ℂ := 1
  let K1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := Matrix.kroneckerMap (· * ·) Z I_d
  let K2 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := Matrix.kroneckerMap (· * ·) I_d Z
  let ρ2 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := Matrix.kroneckerMap (· * ·) ρ ρ
  set c : ℂ := ((Real.sqrt (2 * d₀) : ℂ)⁻¹)
  have hsq2d : (Real.sqrt (2 * d₀) : ℂ) ^ 2 = ((2 * d₀ : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * d₀)
  have hsq2d_ne : (Real.sqrt (2 * d₀) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * d₀))
  have hc2 : c ^ 2 = (2 * (d₀ : ℂ))⁻¹ := by
    simp only [c, inv_pow, hsq2d]; push_cast; rfl
  have hTrρZH : Matrix.trace (ρ * Zᴴ) = 0 := by
    have h1 : Matrix.trace (ρ * Zᴴ) = star (Matrix.trace (ρ * Z)) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρH, Matrix.trace_mul_comm]
    rw [h1, hTrρZ, star_zero]
  have hTrZρ : Matrix.trace (Z * ρ) = 0 := by rw [Matrix.trace_mul_comm, hTrρZ]
  have hA_eq : pairA Z d₀ = c • (K1 - Complex.I • K2) := rfl
  have hK1H : K1ᴴ = Matrix.kroneckerMap (· * ·) Zᴴ I_d := by
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    by_cases h : i2 = j2 <;>
      simp [K1, I_d, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, h,
        Ne.symm]
  have hK2H : K2ᴴ = Matrix.kroneckerMap (· * ·) I_d Zᴴ := by
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    by_cases h : i1 = j1 <;>
      simp [K2, I_d, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, h,
        Ne.symm]
  have hAH_eq : (pairA Z d₀)ᴴ = c • (K1ᴴ + Complex.I • K2ᴴ) := by
    rw [hA_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul]
    simp only [c, Complex.star_def, map_inv₀, Complex.conj_ofReal, Complex.conj_I,
      neg_smul, sub_neg_eq_add]
  have h1 : Matrix.trace (ρ2 * pairA Z d₀) = 0 := by
    rw [hA_eq, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_sub, Matrix.trace_smul]
    simp only [ρ2, K1, K2, I_d, trace_kron_mul, Matrix.mul_one, hTrρZ, hTrρ]
    ring
  have h2 : Matrix.trace (ρ2 * (pairA Z d₀ * pairA Z d₀)) = 0 := by
    rw [hA_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, smul_smul,
      Matrix.trace_smul]
    have hexp : (K1 - Complex.I • K2) * (K1 - Complex.I • K2) =
        K1 * K1 - Complex.I • (K1 * K2) - Complex.I • (K2 * K1) + (Complex.I * Complex.I) • (K2 * K2) := by
      ext p q
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hexp, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul]
    have hK11 : K1 * K1 = Matrix.kroneckerMap (· * ·) (Z * Z) I_d := by
      simp [K1, I_d, ← Matrix.mul_kronecker_mul]
    have hK22 : K2 * K2 = Matrix.kroneckerMap (· * ·) I_d (Z * Z) := by
      simp [K2, I_d, ← Matrix.mul_kronecker_mul]
    have hK12 : K1 * K2 = Matrix.kroneckerMap (· * ·) Z Z := by
      simp [K1, K2, I_d, ← Matrix.mul_kronecker_mul]
    have hK21 : K2 * K1 = Matrix.kroneckerMap (· * ·) Z Z := by
      simp [K1, K2, I_d, ← Matrix.mul_kronecker_mul]
    rw [hK11, hK22, hK12, hK21]
    simp only [ρ2, I_d, trace_kron_mul, Matrix.mul_one, hTrρ, hTrρZ, Complex.I_mul_I, smul_eq_mul]
    ring
  have h2H : Matrix.trace (ρ2 * ((pairA Z d₀)ᴴ * (pairA Z d₀)ᴴ)) = 0 := by
    have hconj : Matrix.trace (ρ2 * ((pairA Z d₀)ᴴ * (pairA Z d₀)ᴴ)) =
        star (Matrix.trace (ρ2 * (pairA Z d₀ * pairA Z d₀))) := by
      have hρ2H : ρ2ᴴ = ρ2 := by
        ext ⟨i1, i2⟩ ⟨j1, j2⟩
        simp only [ρ2, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
        have h1' := congrFun (congrFun hρH i1) j1
        have h2' := congrFun (congrFun hρH i2) j2
        simp only [Matrix.conjTranspose_apply] at h1' h2'
        rw [h1', h2', mul_comm]
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hρ2H, Matrix.trace_mul_comm]
    rw [hconj, h2, star_zero]
  have h3 : Matrix.trace (ρ2 * (pairA Z d₀ * (pairA Z d₀)ᴴ)) = ((a / d₀ : ℝ) : ℂ) := by
    rw [hAH_eq, hA_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      smul_smul, Matrix.trace_smul]
    have hexp : (K1 - Complex.I • K2) * (K1ᴴ + Complex.I • K2ᴴ) =
        K1 * K1ᴴ + Complex.I • (K1 * K2ᴴ) - Complex.I • (K2 * K1ᴴ) + (-(Complex.I * Complex.I)) • (K2 * K2ᴴ) := by
      ext p q
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hexp, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul]
    have h11 : K1 * K1ᴴ = Matrix.kroneckerMap (· * ·) (Z * Zᴴ) I_d := by
      rw [hK1H]; simp [K1, I_d, ← Matrix.mul_kronecker_mul]
    have h22 : K2 * K2ᴴ = Matrix.kroneckerMap (· * ·) I_d (Z * Zᴴ) := by
      rw [hK2H]; simp [K2, I_d, ← Matrix.mul_kronecker_mul]
    have h12 : K1 * K2ᴴ = Matrix.kroneckerMap (· * ·) Z Zᴴ := by
      rw [hK2H]; simp [K1, I_d, ← Matrix.mul_kronecker_mul]
    have h21 : K2 * K1ᴴ = Matrix.kroneckerMap (· * ·) Zᴴ Z := by
      rw [hK1H]; simp [K2, I_d, ← Matrix.mul_kronecker_mul]
    rw [h11, h22, h12, h21]
    simp only [ρ2, I_d, trace_kron_mul, Matrix.mul_one, hTrρ, hTrρZ, hTrρZH, hTra,
      smul_eq_mul, ← sq, hc2]
    push_cast
    have hd0C : (d₀ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hd0
    field_simp [hd0C]
    linear_combination -(a : ℂ) * Complex.I_sq
  have h4 : Matrix.trace (ρ2 * ((pairA Z d₀)ᴴ * pairA Z d₀)) = ((b / d₀ : ℝ) : ℂ) := by
    rw [hAH_eq, hA_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      smul_smul, Matrix.trace_smul]
    have hexp : (K1ᴴ + Complex.I • K2ᴴ) * (K1 - Complex.I • K2) =
        K1ᴴ * K1 - Complex.I • (K1ᴴ * K2) + Complex.I • (K2ᴴ * K1) + (-(Complex.I * Complex.I)) • (K2ᴴ * K2) := by
      ext p q
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hexp, Matrix.mul_add, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul]
    have h11 : K1ᴴ * K1 = Matrix.kroneckerMap (· * ·) (Zᴴ * Z) I_d := by
      rw [hK1H]; simp [K1, I_d, ← Matrix.mul_kronecker_mul]
    have h22 : K2ᴴ * K2 = Matrix.kroneckerMap (· * ·) I_d (Zᴴ * Z) := by
      rw [hK2H]; simp [K2, I_d, ← Matrix.mul_kronecker_mul]
    have h12 : K1ᴴ * K2 = Matrix.kroneckerMap (· * ·) Zᴴ Z := by
      rw [hK1H]; simp [K2, I_d, ← Matrix.mul_kronecker_mul]
    have h21 : K2ᴴ * K1 = Matrix.kroneckerMap (· * ·) Z Zᴴ := by
      rw [hK2H]; simp [K1, I_d, ← Matrix.mul_kronecker_mul]
    rw [h11, h22, h12, h21]
    simp only [ρ2, I_d, trace_kron_mul, Matrix.mul_one, hTrρ, hTrρZ, hTrρZH, hTrb,
      smul_eq_mul, ← sq, hc2]
    push_cast
    have hd0C : (d₀ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hd0
    field_simp [hd0C]
    linear_combination -(b : ℂ) * Complex.I_sq
  have h5 : ((Real.sqrt 2 : ℂ)⁻¹) *
      (Matrix.trace (pairA Z d₀ * Matrix.kroneckerMap (· * ·) C ρ) +
        Complex.I * Matrix.trace (pairA Z d₀ * Matrix.kroneckerMap (· * ·) ρ C)) =
      ((Real.sqrt (bellTau g a b) : ℝ) : ℂ) := by
    have ht1 : Matrix.trace (pairA Z d₀ * Matrix.kroneckerMap (· * ·) C ρ) = c * (g : ℂ) := by
      rw [hA_eq, Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_smul,
        Matrix.trace_sub, Matrix.trace_smul]
      simp only [K1, K2, I_d, trace_kron_mul, Matrix.one_mul, hTrg, hTrρ, hTrZρ, smul_eq_mul]
      ring
    have ht2 : Matrix.trace (pairA Z d₀ * Matrix.kroneckerMap (· * ·) ρ C) =
        c * (-Complex.I * (g : ℂ)) := by
      rw [hA_eq, Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_smul,
        Matrix.trace_sub, Matrix.trace_smul]
      simp only [K1, K2, I_d, trace_kron_mul, Matrix.one_mul, hTrg, hTrρ, hTrZρ, smul_eq_mul]
      ring
    rw [ht1, ht2]
    have htau : Real.sqrt (bellTau g a b) = g / Real.sqrt d₀ := by
      unfold bellTau
      rw [← hd0_eq, Real.sqrt_div (by positivity), Real.sqrt_sq hg]
    rw [htau]
    simp only [c]
    have hsq : Real.sqrt (2 * d₀) = Real.sqrt 2 * Real.sqrt d₀ :=
      Real.sqrt_mul (by norm_num) d₀
    have hsq2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
    have hsqd_ne : (Real.sqrt d₀ : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hd0)
    have hsq2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [hsq]
    push_cast
    field_simp [hsq2_ne, hsqd_ne]
    linear_combination (g : ℂ) * (-Complex.I_sq - hsq2_sq)
  have h6 : ((Real.sqrt 2 : ℂ)⁻¹) *
      (Matrix.trace (pairA Z d₀ * Matrix.kroneckerMap (· * ·) Cᴴ ρ) -
        Complex.I * Matrix.trace (pairA Z d₀ * Matrix.kroneckerMap (· * ·) ρ Cᴴ)) = 0 := by
    have ht1 : Matrix.trace (pairA Z d₀ * Matrix.kroneckerMap (· * ·) Cᴴ ρ) =
        c * Matrix.trace (Z * Cᴴ) := by
      rw [hA_eq, Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_smul,
        Matrix.trace_sub, Matrix.trace_smul]
      simp only [K1, K2, I_d, trace_kron_mul, Matrix.one_mul, hTrρ, hTrZρ, smul_eq_mul]
      ring
    have ht2 : Matrix.trace (pairA Z d₀ * Matrix.kroneckerMap (· * ·) ρ Cᴴ) =
        c * (-Complex.I * Matrix.trace (Z * Cᴴ)) := by
      rw [hA_eq, Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_smul,
        Matrix.trace_sub, Matrix.trace_smul]
      simp only [K1, K2, I_d, trace_kron_mul, Matrix.one_mul, hTrρ, hTrZρ, smul_eq_mul]
      ring
    rw [ht1, ht2]
    linear_combination ((Real.sqrt 2 : ℂ)⁻¹) * c * Matrix.trace (Z * Cᴴ) * Complex.I_sq
  have h7 : ∀ z₁ z₂ z₁' z₂' : ℝ,
      Matrix.trace (ρ2 * (pairH Z d₀ z₁ z₂ * pairH Z d₀ z₁' z₂')) =
        ((bellW0 a b * (z₁ * z₁' + z₂ * z₂') : ℝ) : ℂ) +
          Complex.I * ((z₁ * z₂' - z₂ * z₁' : ℝ) : ℂ) := by
    intro z₁ z₂ z₁' z₂'
    let A := pairA Z d₀
    have hH : ∀ u₁ u₂ : ℝ, pairH Z d₀ u₁ u₂ =
        ((u₁ : ℂ) - Complex.I * (u₂ : ℂ)) • A + ((u₁ : ℂ) + Complex.I * (u₂ : ℂ)) • Aᴴ := by
      intro u₁ u₂
      ext p q
      simp [pairH, pairX, pairY, A]
      ring
    rw [hH z₁ z₂, hH z₁' z₂']
    set α : ℂ := (z₁ : ℂ) - Complex.I * (z₂ : ℂ)
    set β : ℂ := (z₁ : ℂ) + Complex.I * (z₂ : ℂ)
    set α' : ℂ := (z₁' : ℂ) - Complex.I * (z₂' : ℂ)
    set β' : ℂ := (z₁' : ℂ) + Complex.I * (z₂' : ℂ)
    have hmul : (α • A + β • Aᴴ) * (α' • A + β' • Aᴴ) =
        (α * α') • (A * A) + (α * β') • (A * Aᴴ) +
        (β * α') • (Aᴴ * A) + (β * β') • (Aᴴ * Aᴴ) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
      ext p q
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hmul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul]
    simp only [A, h2, h2H, h3, h4, smul_eq_mul, mul_zero, zero_add, add_zero]
    unfold bellW0
    rw [← hd0_eq]
    have hd0C : (d₀ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hd0
    have hd0_eqC : (d₀ : ℂ) = (a : ℂ) - (b : ℂ) := by exact_mod_cast hd0_eq
    simp only [α, β, α', β']
    push_cast
    field_simp [hd0C]
    rw [hd0_eqC]
    linear_combination -((z₂ : ℂ) * (z₂' : ℂ) * ((a : ℂ) + (b : ℂ))) * Complex.I_sq
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- Complex exponential remainder `‖exp z - 1 - z‖ ≤ (‖z‖² / 2) exp(max 0 z.re)`. -/
private lemma complex_exp_sub_one_sub_norm_le (z : ℂ) :
    ‖Complex.exp z - 1 - z‖ ≤ ‖z‖ ^ 2 / 2 * Real.exp (max 0 z.re) := by
  set M := Real.exp (max 0 z.re)
  have hstep1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖Complex.exp ((t : ℂ) * z) - 1‖ ≤ t * ‖z‖ * M := by
    intro t ht
    have hd : ∀ s ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * z)) (z * Complex.exp ((s : ℂ) * z)) s := by
      intro s _
      have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) * z) z s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const z
      simpa [mul_comm] using hlin.cexp
    have hcont : ContinuousOn (fun x : ℝ => z * Complex.exp ((x : ℂ) * z)) (Set.Icc 0 t) :=
      (continuous_const.mul (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const))).continuousOn
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := t) (f := fun x : ℝ => Complex.exp ((x : ℂ) * z))
      (f' := fun x : ℝ => z * Complex.exp ((x : ℂ) * z))
      (fun s hs => hd s (by rwa [Set.uIcc_of_le ht.1] at hs))
      (hcont.intervalIntegrable_of_Icc ht.1)
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc
    rw [← hftc]
    have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖z * Complex.exp ((s : ℂ) * z)‖ ≤ ‖z‖ * M := by
      intro s hs
      rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg z)
      apply Real.exp_le_exp.mpr
      have hs1 : s ≤ 1 := hs.2.trans ht.2
      by_cases hz : 0 ≤ z.re
      · calc s * z.re ≤ 1 * z.re := mul_le_mul_of_nonneg_right hs1 hz
        _ = z.re := one_mul _
        _ ≤ max 0 z.re := le_max_right _ _
      · calc s * z.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.1 (le_of_not_ge hz)
        _ ≤ max 0 z.re := le_max_left _ _
    calc
      ‖∫ s in (0 : ℝ)..t, z * Complex.exp ((s : ℂ) * z)‖
        ≤ ∫ s in (0 : ℝ)..t, ‖z * Complex.exp ((s : ℂ) * z)‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ _s in (0 : ℝ)..t, ‖z‖ * M := by
          apply intervalIntegral.integral_mono_on ht.1
          · exact (hcont.norm).intervalIntegrable_of_Icc ht.1
          · exact intervalIntegrable_const
          · exact hbound
      _ = t * (‖z‖ * M) := by simp [intervalIntegral.integral_const]; ring
      _ = t * ‖z‖ * M := by ring
  have hd2 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * z) - 1 - (x : ℂ) * z)
        (z * (Complex.exp ((t : ℂ) * z) - 1)) t := by
    intro t _
    have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) * z) z t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
    have hexp : HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * z))
        (z * Complex.exp ((t : ℂ) * z)) t := by
      simpa [mul_comm] using hlin.cexp
    have hsub := (hexp.sub_const 1).sub hlin
    convert hsub using 1; ring
  have hcont2 : ContinuousOn (fun x : ℝ => z * (Complex.exp ((x : ℂ) * z) - 1)) (Set.Icc 0 1) :=
    (continuous_const.mul ((Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)).continuousOn
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := (1 : ℝ))
    (f := fun x : ℝ => Complex.exp ((x : ℂ) * z) - 1 - (x : ℂ) * z)
    (f' := fun x : ℝ => z * (Complex.exp ((x : ℂ) * z) - 1))
    (fun s hs => hd2 s (by rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs))
    (hcont2.intervalIntegrable_of_Icc (by norm_num))
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    sub_self, sub_zero] at hftc2
  rw [← hftc2]
  calc
    ‖∫ t in (0 : ℝ)..1, z * (Complex.exp ((t : ℂ) * z) - 1)‖
      ≤ ∫ t in (0 : ℝ)..1, ‖z * (Complex.exp ((t : ℂ) * z) - 1)‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ ∫ t in (0 : ℝ)..1, t * (‖z‖ ^ 2 * M) := by
        apply intervalIntegral.integral_mono_on (by norm_num)
        · exact (hcont2.norm).intervalIntegrable_of_Icc (by norm_num)
        · exact (continuous_id.mul continuous_const).intervalIntegrable 0 1
        · intro t ht
          rw [norm_mul]
          have := mul_le_mul_of_nonneg_left (hstep1 t ht) (norm_nonneg z)
          linarith [show ‖z‖ * (t * ‖z‖ * M) = t * (‖z‖ ^ 2 * M) by ring]
    _ = (∫ t in (0 : ℝ)..1, t) * (‖z‖ ^ 2 * M) := by
        rw [intervalIntegral.integral_mul_const]
    _ = ‖z‖ ^ 2 / 2 * M := by
        have hint : (∫ t in (0 : ℝ)..1, t) = 1 / 2 := by
          have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
            (f := fun t : ℝ => t ^ 2 / 2) (f' := fun t : ℝ => t)
            (fun t _ => by simpa using (hasDerivAt_pow 2 t).div_const 2)
            (continuous_id.intervalIntegrable 0 1)
          linarith [show ((1 : ℝ) ^ 2 / 2 - (0 : ℝ) ^ 2 / 2) = 1 / 2 by norm_num]
        rw [hint]; ring

private lemma c05_part3 (M : ℕ) (F u : ℂ) (b D_pol : ℝ) (hM : 1 ≤ M) (hb : 0 ≤ b)
    (_hD : 0 ≤ D_pol) (hF : ‖F‖ ≤ Real.exp (b / (M : ℝ))) (hure : u.re ≤ b)
    (hu : ‖u‖ ≤ D_pol ^ 2 / 2) (hrem : ‖F - 1 - u / (M : ℝ)‖ ≤ D_pol ^ 4 / (24 * (M : ℝ) ^ 2)) :
    ‖F ^ M - Complex.exp u‖ ≤ Real.exp b * D_pol ^ 4 / (6 * (M : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hcast : ((M : ℝ) : ℂ) = (M : ℂ) := Complex.ofReal_natCast M
  rw [hcast] at hrem
  set w : ℂ := Complex.exp (u / (M : ℂ))
  have hwM : w ^ M = Complex.exp u := by
    simp only [w, ← Complex.exp_nat_mul]
    congr 1
    have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hMpos
    field_simp [hMC]
  have hw_norm : ‖w‖ ≤ Real.exp (b / (M : ℝ)) := by
    simp only [w, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hreM : (u / (M : ℂ)).re = u.re / (M : ℝ) := by
      rw [← hcast]; exact Complex.div_ofReal_re u (M : ℝ)
    rw [hreM]
    exact div_le_div_of_nonneg_right hure hMpos.le
  have hexp_rem : ‖w - 1 - u / (M : ℂ)‖ ≤ D_pol ^ 4 * Real.exp (b / (M : ℝ)) / (8 * (M : ℝ) ^ 2) := by
    have h1 := complex_exp_sub_one_sub_norm_le (u / (M : ℂ))
    have hnorm : ‖u / (M : ℂ)‖ = ‖u‖ / (M : ℝ) := by
      rw [norm_div, Complex.norm_natCast]
    have hre : max 0 (u / (M : ℂ)).re ≤ b / (M : ℝ) := by
      have hreM : (u / (M : ℂ)).re = u.re / (M : ℝ) := by
        rw [← hcast]; exact Complex.div_ofReal_re u (M : ℝ)
      rw [hreM]
      exact max_le (by positivity) (div_le_div_of_nonneg_right hure hMpos.le)
    have hdiv_le : ‖u‖ / (M : ℝ) ≤ D_pol ^ 2 / 2 / (M : ℝ) :=
      div_le_div_of_nonneg_right hu hMpos.le
    have hsq : (‖u‖ / (M : ℝ)) ^ 2 ≤ (D_pol ^ 2 / 2 / (M : ℝ)) ^ 2 := by
      have hnn1 : 0 ≤ ‖u‖ / (M : ℝ) := div_nonneg (norm_nonneg u) hMpos.le
      have hnn2 : 0 ≤ D_pol ^ 2 / 2 / (M : ℝ) := by positivity
      exact sq_le_sq' (by linarith) hdiv_le
    have hexp_le : Real.exp (max 0 (u / (M : ℂ)).re) ≤ Real.exp (b / (M : ℝ)) :=
      Real.exp_le_exp.mpr hre
    calc
      ‖w - 1 - u / (M : ℂ)‖
        ≤ (‖u‖ / (M : ℝ)) ^ 2 / 2 * Real.exp (max 0 (u / (M : ℂ)).re) := by
          simpa [w, hnorm] using h1
      _ ≤ (D_pol ^ 2 / 2 / (M : ℝ)) ^ 2 / 2 * Real.exp (b / (M : ℝ)) := by
          exact mul_le_mul (by linarith) hexp_le (Real.exp_pos _).le (by positivity)
      _ = D_pol ^ 4 * Real.exp (b / (M : ℝ)) / (8 * (M : ℝ) ^ 2) := by ring
  have hdiff : ‖F - w‖ ≤ D_pol ^ 4 * Real.exp (b / (M : ℝ)) / (6 * (M : ℝ) ^ 2) := by
    have htri : ‖F - w‖ ≤ ‖F - 1 - u / (M : ℂ)‖ + ‖w - 1 - u / (M : ℂ)‖ := by
      have : F - w = (F - 1 - u / (M : ℂ)) - (w - 1 - u / (M : ℂ)) := by ring
      rw [this]; exact norm_sub_le _ _
    have he1 : 1 ≤ Real.exp (b / (M : ℝ)) := Real.one_le_exp (by positivity)
    have hrem' : ‖F - 1 - u / (M : ℂ)‖ ≤ D_pol ^ 4 * Real.exp (b / (M : ℝ)) / (24 * (M : ℝ) ^ 2) := by
      have := mul_le_mul_of_nonneg_left he1 (by positivity : 0 ≤ D_pol ^ 4 / (24 * (M : ℝ) ^ 2))
      linarith [show D_pol ^ 4 / (24 * (M : ℝ) ^ 2) * Real.exp (b / (M : ℝ)) =
        D_pol ^ 4 * Real.exp (b / (M : ℝ)) / (24 * (M : ℝ) ^ 2) by ring]
    have hsum6 : D_pol ^ 4 * Real.exp (b / (M : ℝ)) / (24 * (M : ℝ) ^ 2) +
        D_pol ^ 4 * Real.exp (b / (M : ℝ)) / (8 * (M : ℝ) ^ 2) =
        D_pol ^ 4 * Real.exp (b / (M : ℝ)) / (6 * (M : ℝ) ^ 2) := by ring
    linarith
  -- Telescoping: F^M - w^M = (F - w) * ∑_{k < M} F^k * w^(M - 1 - k)
  have htel : ∀ n : ℕ, ‖F ^ n - w ^ n‖ ≤
      (n : ℝ) * (Real.exp (b / (M : ℝ))) ^ (n - 1) * ‖F - w‖ := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; simp
      · have hsplit : F ^ (k + 1) - w ^ (k + 1) = (F - w) * F ^ k + w * (F ^ k - w ^ k) := by ring
        have htri := norm_add_le ((F - w) * F ^ k) (w * (F ^ k - w ^ k))
        rw [norm_mul, norm_mul, norm_pow] at htri
        have hFk : ‖F‖ ^ k ≤ (Real.exp (b / (M : ℝ))) ^ k := pow_le_pow_left₀ (norm_nonneg F) hF k
        have hw1 : ‖w‖ * ‖F ^ k - w ^ k‖ ≤
            Real.exp (b / (M : ℝ)) * ((k : ℝ) * (Real.exp (b / (M : ℝ))) ^ (k - 1) * ‖F - w‖) :=
          mul_le_mul hw_norm ih (norm_nonneg _) (Real.exp_pos _).le
        have hpow_eq : Real.exp (b / (M : ℝ)) * (Real.exp (b / (M : ℝ))) ^ (k - 1) =
            (Real.exp (b / (M : ℝ))) ^ k := by
          rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)]
        calc
          ‖F ^ (k + 1) - w ^ (k + 1)‖
            = ‖(F - w) * F ^ k + w * (F ^ k - w ^ k)‖ := by rw [hsplit]
          _ ≤ ‖F - w‖ * (Real.exp (b / (M : ℝ))) ^ k +
              Real.exp (b / (M : ℝ)) * ((k : ℝ) * (Real.exp (b / (M : ℝ))) ^ (k - 1) * ‖F - w‖) := by
              nlinarith [norm_nonneg (F - w), htri, hFk, hw1]
          _ = ((k + 1 : ℕ) : ℝ) * (Real.exp (b / (M : ℝ))) ^ k * ‖F - w‖ := by
              push_cast
              calc
                ‖F - w‖ * Real.exp (b / (M : ℝ)) ^ k +
                    Real.exp (b / (M : ℝ)) * ((k : ℝ) * Real.exp (b / (M : ℝ)) ^ (k - 1) * ‖F - w‖)
                  = ‖F - w‖ * Real.exp (b / (M : ℝ)) ^ k +
                    (k : ℝ) * (Real.exp (b / (M : ℝ)) * Real.exp (b / (M : ℝ)) ^ (k - 1)) * ‖F - w‖ := by
                    ring
                _ = ((k : ℝ) + 1) * Real.exp (b / (M : ℝ)) ^ k * ‖F - w‖ := by
                    rw [hpow_eq]; ring
  rw [← hwM]
  have hMtel := htel M
  have hexp_comb : (Real.exp (b / (M : ℝ))) ^ (M - 1) * Real.exp (b / (M : ℝ)) = Real.exp b := by
    rw [← pow_succ, Nat.sub_add_cancel hM, ← Real.exp_nat_mul]
    congr 1
    field_simp [ne_of_gt hMpos]
  calc
    ‖F ^ M - w ^ M‖
      ≤ (M : ℝ) * (Real.exp (b / (M : ℝ))) ^ (M - 1) *
          (D_pol ^ 4 * Real.exp (b / (M : ℝ)) / (6 * (M : ℝ) ^ 2)) :=
        hMtel.trans (mul_le_mul_of_nonneg_left hdiff (by positivity))
    _ = ((Real.exp (b / (M : ℝ))) ^ (M - 1) * Real.exp (b / (M : ℝ))) *
          D_pol ^ 4 / (6 * (M : ℝ)) := by
        field_simp [ne_of_gt hMpos]
    _ = Real.exp b * D_pol ^ 4 / (6 * (M : ℝ)) := by rw [hexp_comb]

private lemma prod_one_sub_ge (M j : ℕ) (hM : 1 ≤ M) (hj : j ≤ M) :
    1 - (j * (j - 1) : ℝ) / (2 * (M : ℝ)) ≤
      ∏ i ∈ Finset.range j, (1 - (i : ℝ) / (M : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hgen : ∀ n : ℕ, n ≤ M →
      1 - (∑ i ∈ Finset.range n, (i : ℝ)) / (M : ℝ) ≤
        ∏ i ∈ Finset.range n, (1 - (i : ℝ) / (M : ℝ)) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      have hkM : k ≤ M := by omega
      have hfactor_nn : 0 ≤ 1 - (k : ℝ) / (M : ℝ) := by
        rw [sub_nonneg, div_le_one hMpos]; exact_mod_cast hkM
      have hmul := mul_le_mul_of_nonneg_right (ih hkM) hfactor_nn
      have hprod_nn : 0 ≤ ((∑ i ∈ Finset.range k, (i : ℝ)) / (M : ℝ)) * ((k : ℝ) / (M : ℝ)) := by
        positivity
      nlinarith [show (1 - (∑ i ∈ Finset.range k, (i : ℝ)) / (M : ℝ)) * (1 - (k : ℝ) / (M : ℝ)) =
        1 - ((∑ i ∈ Finset.range k, (i : ℝ)) + (k : ℝ)) / (M : ℝ) +
          ((∑ i ∈ Finset.range k, (i : ℝ)) / (M : ℝ)) * ((k : ℝ) / (M : ℝ)) by ring]
  have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]; push_cast; ring
  have h1 := hgen j hj
  rw [hsum j] at h1
  have : ((j : ℝ) * ((j : ℝ) - 1) / 2) / (M : ℝ) = ((j : ℝ) * ((j : ℝ) - 1)) / (2 * (M : ℝ)) := by
    ring
  rw [this] at h1
  exact h1

private lemma prod_one_sub_le_one (M n : ℕ) (hM : 1 ≤ M) (hn : n ≤ M) :
    ∏ i ∈ Finset.range n, (1 - (i : ℝ) / (M : ℝ)) ≤ 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have h1 : ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (M : ℝ)) ≤ 1 := ih (by omega)
    have h0 : 0 ≤ ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (M : ℝ)) :=
      Finset.prod_nonneg fun i hi => by
        have : i < k := Finset.mem_range.mp hi
        rw [sub_nonneg, div_le_one hMpos]; exact_mod_cast (by omega : i ≤ M)
    have hfac1 : 1 - (k : ℝ) / (M : ℝ) ≤ 1 := by
      linarith [div_nonneg (Nat.cast_nonneg k) hMpos.le]
    have hfac0 : 0 ≤ 1 - (k : ℝ) / (M : ℝ) := by
      rw [sub_nonneg, div_le_one hMpos]; exact_mod_cast (by omega : k ≤ M)
    nlinarith

private lemma c05_part4 (M n_cut j k : ℕ) (hM : 1 ≤ M) (hj : j < n_cut) (hk : k < n_cut)
    (hn : n_cut ≤ M + 1) :
    1 - wordBeta M j * wordBeta M k ≤ (n_cut : ℝ) ^ 2 / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hjM : j ≤ M := by omega
  have hkM : k ≤ M := by omega
  set Pj : ℝ := ∏ i ∈ Finset.range j, (1 - (i : ℝ) / (M : ℝ))
  set Pk : ℝ := ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (M : ℝ))
  have hPj_nn : 0 ≤ Pj := Finset.prod_nonneg fun i hi => by
    have : i < j := Finset.mem_range.mp hi
    rw [sub_nonneg, div_le_one hMpos]; exact_mod_cast (by omega : i ≤ M)
  have hPk_nn : 0 ≤ Pk := Finset.prod_nonneg fun i hi => by
    have : i < k := Finset.mem_range.mp hi
    rw [sub_nonneg, div_le_one hMpos]; exact_mod_cast (by omega : i ≤ M)
  have hPj_le1 : Pj ≤ 1 := prod_one_sub_le_one M j hM hjM
  have hPk_le1 : Pk ≤ 1 := prod_one_sub_le_one M k hM hkM
  have hge_j := prod_one_sub_ge M j hM hjM
  have hge_k := prod_one_sub_ge M k hM hkM
  have hsq_j : (j : ℝ) * ((j : ℝ) - 1) ≤ (n_cut : ℝ) ^ 2 := by
    have h1' : (j : ℝ) ≤ (n_cut : ℝ) := by exact_mod_cast le_of_lt hj
    nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) n_cut]
  have hsq_k : (k : ℝ) * ((k : ℝ) - 1) ≤ (n_cut : ℝ) ^ 2 := by
    have h1' : (k : ℝ) ≤ (n_cut : ℝ) := by exact_mod_cast le_of_lt hk
    nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n_cut]
  have hPj_ge : 1 - (n_cut : ℝ) ^ 2 / (2 * (M : ℝ)) ≤ Pj := by
    have := div_le_div_of_nonneg_right hsq_j (by positivity : (0 : ℝ) ≤ 2 * (M : ℝ))
    linarith
  have hPk_ge : 1 - (n_cut : ℝ) ^ 2 / (2 * (M : ℝ)) ≤ Pk := by
    have := div_le_div_of_nonneg_right hsq_k (by positivity : (0 : ℝ) ≤ 2 * (M : ℝ))
    linarith
  have hprod_ge : 1 - (n_cut : ℝ) ^ 2 / (M : ℝ) ≤ Pj * Pk := by
    have h1 : 1 - Pj ≤ (n_cut : ℝ) ^ 2 / (2 * (M : ℝ)) := by linarith
    have h2 : 1 - Pk ≤ (n_cut : ℝ) ^ 2 / (2 * (M : ℝ)) := by linarith
    have h3 : (1 - Pj) * (1 - Pk) ≥ 0 := mul_nonneg (by linarith) (by linarith)
    have hid : Pj * Pk = 1 - (1 - Pj) - (1 - Pk) + (1 - Pj) * (1 - Pk) := by ring
    have hhalf : (n_cut : ℝ) ^ 2 / (2 * (M : ℝ)) + (n_cut : ℝ) ^ 2 / (2 * (M : ℝ)) =
        (n_cut : ℝ) ^ 2 / (M : ℝ) := by ring
    linarith
  have hsqrt_ge : Pj * Pk ≤ wordBeta M j * wordBeta M k := by
    unfold wordBeta
    rw [← Real.sqrt_mul hPj_nn]
    have hle1 : Pj * Pk ≤ 1 := by nlinarith
    have hnn : 0 ≤ Pj * Pk := mul_nonneg hPj_nn hPk_nn
    have hsq : (Pj * Pk) ^ 2 ≤ Pj * Pk := by nlinarith
    calc Pj * Pk = Real.sqrt ((Pj * Pk) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt (Pj * Pk) := Real.sqrt_le_sqrt hsq
  linarith

private lemma c05_part5 (i : ℕ) :
    ((i + 2 : ℝ) ^ 2) * ((i : ℝ) + 1 / 2) ≤ ((i + 1 : ℝ) ^ 2) * ((i : ℝ) + 5 / 2) := by
  nlinarith [Nat.cast_nonneg (α := ℝ) i]

private lemma c05_part6 (r : ℝ) (hr : 0 ≤ r) :
    (max 0 (Real.sqrt r - 1)) ^ 2 ≤ r * (r - 1) ^ 2 := by
  by_cases h1 : r ≤ 1
  · have hsq : Real.sqrt r ≤ 1 := by
      calc Real.sqrt r ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1
      _ = 1 := Real.sqrt_one
    rw [max_eq_left (by linarith)]
    simp only [zero_pow (by norm_num : 2 ≠ 0)]
    positivity
  · push Not at h1
    have hsq : 1 < Real.sqrt r := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt r := Real.sqrt_lt_sqrt (by norm_num) h1
    rw [max_eq_right (by linarith)]
    have hsub : Real.sqrt r - 1 ≤ r - 1 := by
      have : (Real.sqrt r - 1) * (Real.sqrt r + 1) = r - 1 := by
        nlinarith [Real.sq_sqrt hr]
      nlinarith
    have hsq_le : (Real.sqrt r - 1) ^ 2 ≤ (r - 1) ^ 2 :=
      sq_le_sq' (by linarith) hsub
    nlinarith [sq_nonneg (r - 1)]

private lemma c05_part7 (n_cut M : ℕ) (h : ℝ) (hn : 1 ≤ n_cut) (hM : 1 ≤ M)
    (hh0 : 0 < h) (hh1 : h ≤ 1) :
    (((3 : ℝ) ^ 6 * (n_cut : ℝ) ^ ((3 : ℝ) / 2) / (M : ℝ)) *
      ((n_cut : ℝ) ^ 2 + (3 * Real.sqrt (n_cut : ℝ) / 6) *
        ((50 : ℝ) ^ 4) * (n_cut : ℝ) ^ 2 / h ^ 2) ≤ transferEStar n_cut h M) ∧
    ((n_cut : ℝ) ^ 3 * transferEStar n_cut h M ≤ 1 →
      (n_cut : ℝ) ^ 3 * transferEStar n_cut h M +
        6 * (n_cut : ℝ) ^ 2 * Real.sqrt (transferEStar n_cut h M) ≤
          transferDiamondBound n_cut h M) := by
  have hn1 : (1 : ℝ) ≤ (n_cut : ℝ) := by exact_mod_cast hn
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hh2_le : h ^ 2 ≤ 1 := by nlinarith
  have hsqrt_le : Real.sqrt (n_cut : ℝ) ≤ (n_cut : ℝ) := by
    have : (n_cut : ℝ) ≤ (n_cut : ℝ) ^ 2 := by nlinarith
    calc Real.sqrt (n_cut : ℝ) ≤ Real.sqrt ((n_cut : ℝ) ^ 2) := Real.sqrt_le_sqrt this
    _ = (n_cut : ℝ) := Real.sqrt_sq (by positivity)
  have hpow32 : (n_cut : ℝ) ^ ((3 : ℝ) / 2) = (n_cut : ℝ) * Real.sqrt (n_cut : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by positivity) (by norm_num)]
    norm_num
  refine ⟨?_, ?_⟩
  · unfold transferEStar
    rw [hpow32]
    have h1 : (n_cut : ℝ) ^ 2 ≤ Real.sqrt (n_cut : ℝ) * (n_cut : ℝ) ^ 2 / h ^ 2 := by
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (n_cut : ℝ) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (n_cut : ℝ) := Real.sqrt_le_sqrt hn1
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hinner :
        (n_cut : ℝ) ^ 2 + (3 * Real.sqrt (n_cut : ℝ) / 6) * (50 : ℝ) ^ 4 * (n_cut : ℝ) ^ 2 / h ^ 2 ≤
        (1 + (50 : ℝ) ^ 4 / 2) * Real.sqrt (n_cut : ℝ) * (n_cut : ℝ) ^ 2 / h ^ 2 := by
      have hterm2 : (3 * Real.sqrt (n_cut : ℝ) / 6) * (50 : ℝ) ^ 4 * (n_cut : ℝ) ^ 2 / h ^ 2 =
          ((50 : ℝ) ^ 4 / 2) * Real.sqrt (n_cut : ℝ) * (n_cut : ℝ) ^ 2 / h ^ 2 := by ring
      have hrhs : (1 + (50 : ℝ) ^ 4 / 2) * Real.sqrt (n_cut : ℝ) * (n_cut : ℝ) ^ 2 / h ^ 2 =
          Real.sqrt (n_cut : ℝ) * (n_cut : ℝ) ^ 2 / h ^ 2 +
            ((50 : ℝ) ^ 4 / 2) * Real.sqrt (n_cut : ℝ) * (n_cut : ℝ) ^ 2 / h ^ 2 := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hinner
      (by positivity : 0 ≤ (3 : ℝ) ^ 6 * ((n_cut : ℝ) * Real.sqrt (n_cut : ℝ)) / (M : ℝ))
    have hsimp :
        (3 : ℝ) ^ 6 * ((n_cut : ℝ) * Real.sqrt (n_cut : ℝ)) / (M : ℝ) *
          ((1 + (50 : ℝ) ^ 4 / 2) * Real.sqrt (n_cut : ℝ) * (n_cut : ℝ) ^ 2 / h ^ 2) =
        ((3 : ℝ) ^ 6 * (1 + (50 : ℝ) ^ 4 / 2)) * (n_cut : ℝ) ^ 4 / (h ^ 2 * (M : ℝ)) := by
      have hsq : Real.sqrt (n_cut : ℝ) * Real.sqrt (n_cut : ℝ) = (n_cut : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      field_simp [ne_of_gt hMpos, ne_of_gt hh0]
      nlinarith [hsq]
    have hconst : (3 : ℝ) ^ 6 * (1 + (50 : ℝ) ^ 4 / 2) ≤ (2 : ℝ) ^ 32 := by norm_num
    have hfinal : ((3 : ℝ) ^ 6 * (1 + (50 : ℝ) ^ 4 / 2)) * (n_cut : ℝ) ^ 4 / (h ^ 2 * (M : ℝ)) ≤
        (2 : ℝ) ^ 32 * (n_cut : ℝ) ^ 4 / (h ^ 2 * (M : ℝ)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right hconst (by positivity)
    linarith
  · intro hle1
    have hE_nn : 0 ≤ transferEStar n_cut h M := by unfold transferEStar; positivity
    have hterm1 : (n_cut : ℝ) ^ 3 * transferEStar n_cut h M ≤
        (n_cut : ℝ) ^ 2 * Real.sqrt (transferEStar n_cut h M) := by
      have hsq : ((n_cut : ℝ) ^ 3 * transferEStar n_cut h M) ^ 2 ≤
          ((n_cut : ℝ) ^ 2 * Real.sqrt (transferEStar n_cut h M)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hE_nn]
        have hx_nn : 0 ≤ (n_cut : ℝ) ^ 3 * transferEStar n_cut h M := by positivity
        have hx2 : ((n_cut : ℝ) ^ 3 * transferEStar n_cut h M) ^ 2 ≤
            (n_cut : ℝ) ^ 3 * transferEStar n_cut h M := by nlinarith
        have hpow : (n_cut : ℝ) ^ 3 * transferEStar n_cut h M ≤
            ((n_cut : ℝ) ^ 2) ^ 2 * transferEStar n_cut h M := by
          have h34 : (n_cut : ℝ) ^ 3 ≤ (n_cut : ℝ) ^ 4 := by
            have : (1 : ℝ) ≤ (n_cut : ℝ) ^ 3 := one_le_pow₀ hn1
            nlinarith
          have : ((n_cut : ℝ) ^ 2) ^ 2 = (n_cut : ℝ) ^ 4 := by ring
          nlinarith
        linarith [show ((n_cut : ℝ) ^ 3 * transferEStar n_cut h M) ^ 2 =
          ((n_cut : ℝ) ^ 3) ^ 2 * transferEStar n_cut h M ^ 2 by ring]
      exact le_of_sq_le_sq hsq (by positivity)
    have hsqrtE : Real.sqrt (transferEStar n_cut h M) =
        (2 : ℝ) ^ 16 * (n_cut : ℝ) ^ 2 / (h * Real.sqrt (M : ℝ)) := by
      unfold transferEStar
      rw [show (2 : ℝ) ^ 32 * (n_cut : ℝ) ^ 4 / (h ^ 2 * (M : ℝ)) =
        ((2 : ℝ) ^ 16 * (n_cut : ℝ) ^ 2 / (h * Real.sqrt (M : ℝ))) ^ 2 by
          rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hMpos.le]; ring,
        Real.sqrt_sq (by positivity)]
    have h7 : 7 * (n_cut : ℝ) ^ 2 * Real.sqrt (transferEStar n_cut h M) ≤
        transferDiamondBound n_cut h M := by
      rw [hsqrtE]
      unfold transferDiamondBound
      have : 7 * (n_cut : ℝ) ^ 2 * ((2 : ℝ) ^ 16 * (n_cut : ℝ) ^ 2 / (h * Real.sqrt (M : ℝ))) =
          (7 * (2 : ℝ) ^ 16) * (n_cut : ℝ) ^ 4 / (h * Real.sqrt (M : ℝ)) := by ring
      rw [this]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : (7 : ℝ) * (2 : ℝ) ^ 16 ≤ (2 : ℝ) ^ 19 := by norm_num
      exact mul_le_mul_of_nonneg_right this (by positivity)
    linarith

private lemma winterShiftNat_le_four_sqrt' (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    winterShiftNat ε ≤ 4 * Real.sqrt ε := by
  unfold winterShiftNat binEntNat
  have hfrac_pos : 0 < ε / (1 + ε) := by positivity
  have hfrac_lt : ε / (1 + ε) < 1 := by rw [div_lt_one (by linarith)]; linarith
  simp only [hfrac_pos, hfrac_lt, and_self, ↓reduceIte]
  have h1m : 1 - ε / (1 + ε) = 1 / (1 + ε) := by field_simp [show 1 + ε ≠ 0 by linarith]; ring
  rw [h1m]
  have hsimp : (1 + ε) * (-(ε / (1 + ε)) * Real.log (ε / (1 + ε)) -
      (1 / (1 + ε)) * Real.log (1 / (1 + ε))) =
      (1 + ε) * Real.log (1 + ε) - ε * Real.log ε := by
    rw [Real.log_div (ne_of_gt hε0) (by linarith), Real.log_div one_ne_zero (by linarith),
      Real.log_one, zero_sub]
    field_simp [show 1 + ε ≠ 0 by linarith]
    ring
  rw [hsimp]
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlog1 : Real.log (1 + ε) ≤ ε := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + ε); linarith
  have hmlog : -ε * Real.log ε ≤ 2 * Real.sqrt ε - 2 * ε := by
    have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
    have hlog_inv : Real.log (1 / Real.sqrt ε) ≤ 1 / Real.sqrt ε - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hlog_eq : -Real.log ε = 2 * Real.log (1 / Real.sqrt ε) := by
      rw [one_div, Real.log_inv, Real.log_sqrt hε0.le]; ring
    have hmul := mul_le_mul_of_nonneg_left hlog_inv hε0.le
    have hdiv : ε * (1 / Real.sqrt ε) = Real.sqrt ε := by
      rw [mul_one_div, div_eq_iff (ne_of_gt hsq_pos)]
      exact (Real.mul_self_sqrt hε0.le).symm
    nlinarith
  have hε_le_sq : ε ≤ Real.sqrt ε := by
    have hsq : ε ^ 2 ≤ ε := by nlinarith
    calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε0.le).symm
    _ ≤ Real.sqrt ε := Real.sqrt_le_sqrt hsq
  nlinarith

private lemma c05_part8 (n_cut M : ℕ) (h c_star : ℝ) (hn : 1 ≤ n_cut)
    (hh0 : 0 < h) (_hh1 : h ≤ 1) (hc0 : 0 < c_star) (hc20 : c_star ≤ 1 / 20)
    (hM : (M : ℝ) ≥ ((2 : ℝ) ^ 38) * ((n_cut : ℝ) ^ 8) / (h ^ 2) * ((10 / c_star) ^ 4)) :
    transferDiamondBound n_cut h M ≤ (c_star / 10) ^ 2 ∧
    winterShiftNat ((c_star / 10) ^ 2) ≤ c_star / 2 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    have : (0 : ℝ) < ((2 : ℝ) ^ 38) * ((n_cut : ℝ) ^ 8) / (h ^ 2) * ((10 / c_star) ^ 4) := by
      have : (0 : ℝ) < (n_cut : ℝ) := by exact_mod_cast hn
      positivity
    linarith
  refine ⟨?_, ?_⟩
  · unfold transferDiamondBound
    have hsqM : (2 : ℝ) ^ 19 * (n_cut : ℝ) ^ 4 / h * (10 / c_star) ^ 2 ≤ Real.sqrt (M : ℝ) := by
      have hsq_eq : ((2 : ℝ) ^ 19 * (n_cut : ℝ) ^ 4 / h * (10 / c_star) ^ 2) ^ 2 =
          ((2 : ℝ) ^ 38) * ((n_cut : ℝ) ^ 8) / (h ^ 2) * ((10 / c_star) ^ 4) := by ring
      calc
        (2 : ℝ) ^ 19 * (n_cut : ℝ) ^ 4 / h * (10 / c_star) ^ 2
          = Real.sqrt (((2 : ℝ) ^ 19 * (n_cut : ℝ) ^ 4 / h * (10 / c_star) ^ 2) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt (by rw [hsq_eq]; exact hM)
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hsqM (by positivity : 0 ≤ (c_star / 10) ^ 2 * h)
    have hsimp : (c_star / 10) ^ 2 * h * ((2 : ℝ) ^ 19 * (n_cut : ℝ) ^ 4 / h * (10 / c_star) ^ 2) =
        (2 : ℝ) ^ 19 * (n_cut : ℝ) ^ 4 := by
      field_simp [ne_of_gt hh0, ne_of_gt hc0]
    linarith
  · have hε0 : 0 < (c_star / 10) ^ 2 := by positivity
    have hε1 : (c_star / 10) ^ 2 ≤ 1 := by nlinarith
    have hw := winterShiftNat_le_four_sqrt' ((c_star / 10) ^ 2) hε0 hε1
    rw [Real.sqrt_sq (by positivity)] at hw
    linarith

theorem c05_paired_encoding_and_transfer_bounds :
    (vecInner pairU pairU = 1 ∧ vecInner pairV pairV = 1 ∧ vecInner pairU pairV = 0 ∧
      Matrix.kroneckerMap (· * ·) pauliZ pauliZ *ᵥ pairU = pairU ∧
      Matrix.kroneckerMap (· * ·) pauliZ pauliZ *ᵥ pairV = -pairV) ∧
    (∀ {d : ℕ} (ρ Z C : Matrix (Fin d) (Fin d) ℂ) (a b g d₀ : ℝ),
        0 < d₀ → d₀ = a - b → 0 ≤ g → ρᴴ = ρ →
        Matrix.trace ρ = 1 → Matrix.trace (ρ * Z) = 0 →
        Matrix.trace (ρ * (Z * Zᴴ)) = (a : ℂ) →
        Matrix.trace (ρ * (Zᴴ * Z)) = (b : ℂ) →
        Matrix.trace (Z * C) = (g : ℂ) →
        Matrix.trace (Matrix.kroneckerMap (· * ·) ρ ρ * pairA Z d₀) = 0 ∧
        Matrix.trace (Matrix.kroneckerMap (· * ·) ρ ρ * (pairA Z d₀ * pairA Z d₀)) = 0 ∧
        Matrix.trace (Matrix.kroneckerMap (· * ·) ρ ρ * (pairA Z d₀ * (pairA Z d₀)ᴴ)) =
          ((a / d₀ : ℝ) : ℂ) ∧
        Matrix.trace (Matrix.kroneckerMap (· * ·) ρ ρ * ((pairA Z d₀)ᴴ * pairA Z d₀)) =
          ((b / d₀ : ℝ) : ℂ) ∧
        (((Real.sqrt 2 : ℂ)⁻¹) *
          (Matrix.trace (pairA Z d₀ * Matrix.kroneckerMap (· * ·) C ρ) +
            Complex.I * Matrix.trace (pairA Z d₀ * Matrix.kroneckerMap (· * ·) ρ C)) =
          ((Real.sqrt (bellTau g a b) : ℝ) : ℂ)) ∧
        (((Real.sqrt 2 : ℂ)⁻¹) *
          (Matrix.trace (pairA Z d₀ * Matrix.kroneckerMap (· * ·) Cᴴ ρ) -
            Complex.I * Matrix.trace (pairA Z d₀ * Matrix.kroneckerMap (· * ·) ρ Cᴴ)) = 0) ∧
        (∀ z₁ z₂ z₁' z₂' : ℝ,
          Matrix.trace (Matrix.kroneckerMap (· * ·) ρ ρ *
            (pairH Z d₀ z₁ z₂ * pairH Z d₀ z₁' z₂')) =
            ((bellW0 a b * (z₁ * z₁' + z₂ * z₂') : ℝ) : ℂ) +
              Complex.I * ((z₁ * z₂' - z₂ * z₁' : ℝ) : ℂ))) ∧
    (∀ (M : ℕ) (F u : ℂ) (b D_pol : ℝ), 1 ≤ M → 0 ≤ b → 0 ≤ D_pol →
        ‖F‖ ≤ Real.exp (b / (M : ℝ)) → u.re ≤ b → ‖u‖ ≤ D_pol ^ 2 / 2 →
        ‖F - 1 - u / (M : ℝ)‖ ≤ D_pol ^ 4 / (24 * (M : ℝ) ^ 2) →
        ‖F ^ M - Complex.exp u‖ ≤ Real.exp b * D_pol ^ 4 / (6 * (M : ℝ))) ∧
    (∀ M n_cut j k : ℕ, 1 ≤ M → j < n_cut → k < n_cut → n_cut ≤ M + 1 →
        1 - wordBeta M j * wordBeta M k ≤ (n_cut : ℝ) ^ 2 / (M : ℝ)) ∧
    (∀ i : ℕ, ((i + 2 : ℝ) ^ 2) * ((i : ℝ) + 1 / 2) ≤ ((i + 1 : ℝ) ^ 2) * ((i : ℝ) + 5 / 2)) ∧
    (∀ r : ℝ, 0 ≤ r → (max 0 (Real.sqrt r - 1)) ^ 2 ≤ r * (r - 1) ^ 2) ∧
    (∀ (n_cut M : ℕ) (h : ℝ), 1 ≤ n_cut → 1 ≤ M → 0 < h → h ≤ 1 →
        (((3 : ℝ) ^ 6 * (n_cut : ℝ) ^ ((3 : ℝ) / 2) / (M : ℝ)) *
          ((n_cut : ℝ) ^ 2 + (3 * Real.sqrt (n_cut : ℝ) / 6) *
            ((50 : ℝ) ^ 4) * (n_cut : ℝ) ^ 2 / h ^ 2) ≤ transferEStar n_cut h M) ∧
        ((n_cut : ℝ) ^ 3 * transferEStar n_cut h M ≤ 1 →
          (n_cut : ℝ) ^ 3 * transferEStar n_cut h M +
            6 * (n_cut : ℝ) ^ 2 * Real.sqrt (transferEStar n_cut h M) ≤
              transferDiamondBound n_cut h M)) ∧
    (∀ (n_cut M : ℕ) (h c_star : ℝ), 1 ≤ n_cut → 0 < h → h ≤ 1 →
        0 < c_star → c_star ≤ 1 / 20 →
        (M : ℝ) ≥ ((2 : ℝ) ^ 38) * ((n_cut : ℝ) ^ 8) / (h ^ 2) * ((10 / c_star) ^ 4) →
        transferDiamondBound n_cut h M ≤ (c_star / 10) ^ 2 ∧
        winterShiftNat ((c_star / 10) ^ 2) ≤ c_star / 2) :=
  ⟨c05_part1, fun ρ Z C a b g d₀ hd0 hd0_eq hg hρH h1 h2 h3 h4 h5 =>
    c05_part2 ρ Z C a b g d₀ hd0 hd0_eq hg hρH h1 h2 h3 h4 h5,
   c05_part3, c05_part4, c05_part5, c05_part6, c05_part7, c05_part8⟩

end CHSHDistillation
