-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CHSHDistillation.Core.SynthesisInterfaces
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Proof of C10 — Sublinear Private Memory at Ideal `2√2` and Exact Schmidt-Rank Bell Overlap Bound
-/

@[expose] public section

open scoped BigOperators Matrix

namespace CHSHDistillation

private lemma c10_unit_vec_norm_sq {d : ℕ} (w : Fin d → ℂ) (hw : vecInner w w = 1) :
    ∑ a : Fin d, ‖w a‖ ^ 2 = 1 := by
  have hre := congrArg Complex.re hw
  simp only [vecInner, Complex.one_re, Complex.re_sum] at hre
  have hterm : ∀ a : Fin d, (star (w a) * w a).re = ‖w a‖ ^ 2 := by
    intro a
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [← hre]
  exact Finset.sum_congr rfl (fun a _ => (hterm a).symm)

private lemma c10_schmidt_overlap_bound (d K D_sch : ℕ) (lam : Fin D_sch → ℂ)
    (u v : Fin D_sch → Fin d → ℂ) (hK : 1 ≤ K) (_hKd : K ≤ d)
    (hlam : ∑ j : Fin D_sch, ‖lam j‖ ^ 2 = 1)
    (huv : ∀ j : Fin D_sch, vecInner (u j) (u j) = 1 ∧ vecInner (v j) (v j) = 1) :
    ‖vecInner (maxEntVec K d) (schmidtExpansion lam u v)‖ ^ 2 ≤ (D_sch : ℝ) / (K : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  let S : Finset (Fin d) := Finset.univ.filter (fun a : Fin d => a.1 < K)
  have hexpand : vecInner (maxEntVec K d) (schmidtExpansion lam u v) =
      ((Real.sqrt (K : ℝ) : ℂ)⁻¹) *
        ∑ j : Fin D_sch, lam j * ∑ a ∈ S, u j a * v j a := by
    unfold vecInner maxEntVec schmidtExpansion
    rw [Fintype.sum_prod_type]
    have hdiag : ∀ a : Fin d,
        (∑ b : Fin d, star (if a = b ∧ a.1 < K then ((Real.sqrt (K : ℝ) : ℂ)⁻¹) else 0) *
          ∑ j : Fin D_sch, lam j * u j a * v j b) =
        if a.1 < K then ((Real.sqrt (K : ℝ) : ℂ)⁻¹) *
          ∑ j : Fin D_sch, lam j * (u j a * v j a) else 0 := by
      intro a
      rw [Finset.sum_eq_single a]
      · by_cases ha : a.1 < K
        · simp only [ha, and_self, ↓reduceIte, star_inv₀, Complex.star_def, Complex.conj_ofReal]
          congr 1; apply Finset.sum_congr rfl; intro j _; ring
        · simp [ha]
      · intro b _ hba
        have hne : a ≠ b := Ne.symm hba
        simp [hne]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    simp_rw [hdiag, ← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
  rw [hexpand, norm_mul, mul_pow]
  have hscale : ‖((Real.sqrt (K : ℝ) : ℂ)⁻¹)‖ ^ 2 = ((K : ℝ))⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (le_of_lt hK_pos)]
  rw [hscale, inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (le_of_lt hK_pos)
  have hc_le : ∀ j : Fin D_sch, ‖∑ a ∈ S, u j a * v j a‖ ≤ 1 := by
    intro j
    have hu1 : ∑ a : Fin d, ‖u j a‖ ^ 2 = 1 := c10_unit_vec_norm_sq (u j) (huv j).1
    have hv1 : ∑ a : Fin d, ‖v j a‖ ^ 2 = 1 := c10_unit_vec_norm_sq (v j) (huv j).2
    have htri : ‖∑ a ∈ S, u j a * v j a‖ ≤ ∑ a : Fin d, ‖u j a‖ * ‖v j a‖ := by
      calc ‖∑ a ∈ S, u j a * v j a‖
          ≤ ∑ a ∈ S, ‖u j a * v j a‖ := norm_sum_le S _
        _ = ∑ a ∈ S, ‖u j a‖ * ‖v j a‖ := by simp_rw [norm_mul]
        _ ≤ ∑ a : Fin d, ‖u j a‖ * ‖v j a‖ :=
            Finset.sum_le_univ_sum_of_nonneg (fun a => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun a => ‖u j a‖) (fun a => ‖v j a‖)
    rw [hu1, hv1, mul_one] at hcs
    have hsum_le : ∑ a : Fin d, ‖u j a‖ * ‖v j a‖ ≤ 1 := by
      nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin d)))
        (fun a _ => mul_nonneg (norm_nonneg (u j a)) (norm_nonneg (v j a)))]
    exact le_trans htri hsum_le
  have hnorm_sum : ‖∑ j : Fin D_sch, lam j * ∑ a ∈ S, u j a * v j a‖ ≤
      ∑ j : Fin D_sch, (1 : ℝ) * ‖lam j‖ := by
    calc ‖∑ j : Fin D_sch, lam j * ∑ a ∈ S, u j a * v j a‖
        ≤ ∑ j : Fin D_sch, ‖lam j * ∑ a ∈ S, u j a * v j a‖ := norm_sum_le _ _
      _ = ∑ j : Fin D_sch, ‖lam j‖ * ‖∑ a ∈ S, u j a * v j a‖ := by simp_rw [norm_mul]
      _ ≤ ∑ j : Fin D_sch, (1 : ℝ) * ‖lam j‖ := by
          apply Finset.sum_le_sum
          intro j _
          rw [one_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (hc_le j)
  have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin D_sch))
    (fun _ => (1 : ℝ)) (fun j => ‖lam j‖)
  have h1s : (∑ _j : Fin D_sch, (1 : ℝ) ^ 2) = (D_sch : ℝ) := by simp
  rw [h1s, hlam, mul_one] at hcs2
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2) hcs2

private lemma c10_ceil_logb_tendsto :
    Filter.Tendsto (fun N : ℕ => (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ))
      Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun N : ℕ => (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rw [Filter.tendsto_atTop_atTop]
    intro b
    have hlog := Filter.tendsto_atTop_atTop.mp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) (b * Real.log 2)
    rcases hlog with ⟨N₀, hN₀⟩
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have h1 : b * Real.log 2 ≤ Real.log (N : ℝ) := hN₀ N (le_trans (le_max_left _ _) hN)
    have h2 : b ≤ Real.logb 2 (N : ℝ) := by
      unfold Real.logb
      rwa [le_div_iff₀ hlog2_pos]
    exact le_trans h2 (Nat.le_ceil _)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    let M : ℕ := Nat.ceil ((2 / Real.log 2 + 1) / ε) + 1
    refine ⟨max (M ^ 2) 2, fun N hN => ?_⟩
    have hN_ge2 : 2 ≤ N := le_trans (le_max_right _ _) hN
    have hN_geM2 : M ^ 2 ≤ N := le_trans (le_max_left _ _) hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hM_pos : (0 : ℝ) < (M : ℝ) := by dsimp only [M]; positivity
    have hsqrt_ge : (M : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (le_of_lt hM_pos) (le_of_lt hN_pos)]
      exact_mod_cast hN_geM2
    have hlog_le : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      have hrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
      have h1 : Real.log (Real.sqrt (N : ℝ)) ≤ Real.sqrt (N : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos hrt_pos
      have h2 : Real.log (N : ℝ) = 2 * Real.log (Real.sqrt (N : ℝ)) := by
        conv_lhs => rw [← Real.sq_sqrt (le_of_lt hN_pos)]
        rw [Real.log_pow]
        norm_num
      linarith
    have hlogb_nonneg : 0 ≤ Real.logb 2 (N : ℝ) := by
      unfold Real.logb
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))
        (le_of_lt hlog2_pos)
    have hceil_lt : (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) < Real.logb 2 (N : ℝ) + 1 :=
      Nat.ceil_lt_add_one hlogb_nonneg
    have hdiv_lt : (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) / (N : ℝ) < ε := by
      have h1 : (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) / (N : ℝ) <
          (2 * Real.sqrt (N : ℝ) / Real.log 2 + 1) / (N : ℝ) := by
        apply div_lt_div_of_pos_right _ hN_pos
        have h3 : Real.log (N : ℝ) / Real.log 2 ≤ 2 * Real.sqrt (N : ℝ) / Real.log 2 :=
          div_le_div_of_nonneg_right hlog_le (le_of_lt hlog2_pos)
        have h4 : Real.logb 2 (N : ℝ) = Real.log (N : ℝ) / Real.log 2 := rfl
        linarith only [hceil_lt, h3, h4]
      set rN : ℝ := Real.sqrt (N : ℝ)
      have hrt_ge1 : (1 : ℝ) ≤ rN := by
        dsimp only [rN]
        rw [Real.le_sqrt (by norm_num) (le_of_lt hN_pos)]
        exact_mod_cast (show 1 ≤ N by omega)
      have h2 : (2 * rN / Real.log 2 + 1) / (N : ℝ) ≤ (2 / Real.log 2 + 1) / rN := by
        have hrt_pos : 0 < rN := by linarith
        have hN_eq : (N : ℝ) = rN * rN := (Real.mul_self_sqrt (le_of_lt hN_pos)).symm
        rw [div_le_div_iff₀ hN_pos hrt_pos, hN_eq]
        have hsimp : (2 * rN / Real.log 2 + 1) * rN = (2 / Real.log 2) * (rN * rN) + rN := by ring
        rw [hsimp]
        nlinarith only [hrt_ge1]
      have h3 : (2 / Real.log 2 + 1) / Real.sqrt (N : ℝ) ≤ (2 / Real.log 2 + 1) / (M : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hM_pos hsqrt_ge
      have h4 : (2 / Real.log 2 + 1) / (M : ℝ) < ε := by
        rw [div_lt_iff₀ hM_pos]
        have hM_gt : (2 / Real.log 2 + 1) / ε < (M : ℝ) := by
          dsimp only [M]; push_cast
          linarith [Nat.le_ceil ((2 / Real.log 2 + 1) / ε)]
        have := (div_lt_iff₀ hε).mp hM_gt
        linarith
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact hdiv_lt

theorem c10_sublinear_memory_ideal_chsh_and_schmidt_bound :
    (idealB0ᴴ = idealB0 ∧ idealB0 * idealB0 = 1 ∧
      idealB1ᴴ = idealB1 ∧ idealB1 * idealB1 = 1 ∧
      vecInner (bellVec 0) (chshOp pauliZ pauliX idealB0 idealB1 *ᵥ bellVec 0) =
        ((2 * Real.sqrt 2 : ℝ) : ℂ)) ∧
    (∀ (d K D_sch : ℕ) (lam : Fin D_sch → ℂ) (u v : Fin D_sch → Fin d → ℂ),
        1 ≤ K → K ≤ d →
        (∑ j : Fin D_sch, ‖lam j‖ ^ 2 = 1) →
        (∀ j : Fin D_sch, vecInner (u j) (u j) = 1 ∧ vecInner (v j) (v j) = 1) →
        ‖vecInner (maxEntVec K d) (schmidtExpansion lam u v)‖ ^ 2 ≤
          (D_sch : ℝ) / (K : ℝ)) ∧
    (∀ {d r : ℕ} (M_A M_B : Matrix (Fin d) (Fin d) ℂ) (lam : Fin r → ℂ)
        (u v : Fin r → Fin d → ℂ),
        Matrix.kroneckerMap (· * ·) M_A M_B *ᵥ schmidtExpansion lam u v =
          schmidtExpansion lam (fun j => M_A *ᵥ u j) (fun j => M_B *ᵥ v j)) ∧
    (∀ {m : ℕ} (w val : Fin m → ℝ) (B : ℝ),
        (∀ s, 0 ≤ w s) → (∑ s : Fin m, w s = 1) → (∀ s, val s ≤ B) →
        ∑ s : Fin m, w s * val s ≤ B) ∧
    (∀ (r : ℝ) (k : ℕ → ℕ), 0 < r →
        Filter.Tendsto (fun N => (k N : ℝ)) Filter.atTop Filter.atTop →
        Filter.Tendsto (fun N => (k N : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          (N : ℝ) / (2 * ((k N : ℝ) + 1)) + (k N : ℝ) / 2 < r * (N : ℝ) / 4) ∧
    (∀ (N J : ℕ) (r : ℝ), 1 ≤ N → 0 < r → (J : ℝ) ≤ r * (N : ℝ) / 2 →
        (r * (N : ℝ) / 4) ^ 2 / (8 * (N : ℝ)) = r ^ 2 * (N : ℝ) / 128 ∧
        ((2 : ℝ) ^ J) / ((2 : ℝ) ^ (Nat.floor (r * (N : ℝ)))) ≤
          (2 : ℝ) ^ (1 - r * (N : ℝ) / 2)) ∧
    (Filter.Tendsto (fun N : ℕ => (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ))
        Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun N : ℕ => (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) / (N : ℝ))
        Filter.atTop (nhds 0)) := by
  refine ⟨?_, c10_schmidt_overlap_bound, ?_, ?_, ?_, ?_, c10_ceil_logb_tendsto⟩
  · -- Part 1: ideal B0, B1 reflections and CHSH expectation 2√2
    have hrt2_sq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [idealB0, pauliZ, pauliX, Matrix.conjTranspose_apply]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [idealB0, pauliZ, pauliX, Matrix.mul_apply, Fin.sum_univ_two, hrt2_sq] <;> ring_nf
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [idealB1, pauliZ, pauliX, Matrix.conjTranspose_apply]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [idealB1, pauliZ, pauliX, Matrix.mul_apply, Fin.sum_univ_two, hrt2_sq] <;> ring_nf
    · simp only [vecInner, chshOp, idealB0, idealB1, pauliZ, pauliX, bellVec, Matrix.mulVec,
        dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.add_apply,
        Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      norm_num
      have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      field_simp [hrt2_ne]
      rw [show (Real.sqrt 2 : ℂ) ^ 4 = ((Real.sqrt 2 : ℂ) ^ 2) ^ 2 by ring, hsq2]
      ring
  · -- Part 3: Kraus preservation of tensor-rank expansions
    intro d r M_A M_B lam u v
    ext p
    rcases p with ⟨a, b⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, schmidtExpansion,
      Fintype.sum_prod_type]
    have h1 : ∀ x y : Fin d,
        M_A a x * M_B b y * (∑ j : Fin r, lam j * u j x * v j y) =
          ∑ j : Fin r, lam j * (M_A a x * u j x) * (M_B b y * v j y) := by
      intro x y
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext x
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    symm
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum, Finset.sum_mul]
  · -- Part 4: mixture preserves upper bound
    intro m w val B hw hsum hval
    calc ∑ s : Fin m, w s * val s
        ≤ ∑ s : Fin m, w s * B :=
          Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (hval s) (hw s))
      _ = (∑ s : Fin m, w s) * B := (Finset.sum_mul _ _ _).symm
      _ = B := by rw [hsum, one_mul]
  · -- Part 5: sublinear schedule eventually < r N / 4
    intro r k hr hk_top hk_div
    have h1 := Filter.tendsto_atTop_atTop.mp hk_top (4 / r)
    have h2 := Metric.tendsto_atTop.mp hk_div (r / 4) (by positivity)
    rcases h1 with ⟨N1, hN1⟩
    rcases h2 with ⟨N2, hN2⟩
    refine ⟨max (max N1 N2) 1, fun N hN => ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : 1 ≤ N := le_trans (le_max_right _ _) hN
      exact_mod_cast this
    have hk_ge : 4 / r ≤ (k N : ℝ) := hN1 N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN)
    have hk_lt : (k N : ℝ) / (N : ℝ) < r / 4 := by
      have hd := hN2 N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
      exact hd
    have hterm1 : (N : ℝ) / (2 * ((k N : ℝ) + 1)) < r * (N : ℝ) / 8 := by
      have hden : 4 / r < (k N : ℝ) + 1 := by linarith
      have hden2 : 8 / r < 2 * ((k N : ℝ) + 1) := by
        have h24 : 2 * (4 / r) = 8 / r := by ring
        linarith only [hden, h24]
      rw [div_lt_iff₀ (by positivity)]
      have hmul : (r * (N : ℝ) / 8) * (8 / r) < (r * (N : ℝ) / 8) * (2 * ((k N : ℝ) + 1)) :=
        mul_lt_mul_of_pos_left hden2 (by positivity)
      have hsimpl : (r * (N : ℝ) / 8) * (8 / r) = (N : ℝ) := by
        field_simp [ne_of_gt hr]
      linarith only [hmul, hsimpl]
    have hterm2 : (k N : ℝ) / 2 < r * (N : ℝ) / 8 := by
      have hmul := (div_lt_iff₀ hN_pos).mp hk_lt
      linarith
    linarith
  · -- Part 6: Eq. (P) exponent and Schmidt overlap decay
    intro N J r hN hr hJ
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    constructor
    · have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
      field_simp [hN_ne]; ring
    · rw [← Real.rpow_natCast (2 : ℝ) J, ← Real.rpow_natCast (2 : ℝ) (Nat.floor (r * (N : ℝ))),
        ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      have hfl : r * (N : ℝ) < (Nat.floor (r * (N : ℝ)) : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith

end CHSHDistillation
