-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CHSHDistillation.Core.SynthesisInterfaces
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Proof of C09 — Reflecting-Walk Martingale and Finite Private-Memory Separable-Storage Attack
-/

@[expose] public section

open scoped BigOperators Matrix

namespace CHSHDistillation

private lemma c09_central_binom_ge (m : ℕ) :
    centralBinomProb m ≥ 1 / (2 * (m : ℝ) + 1) := by
  unfold centralBinomProb
  have hsum : ∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k = 2 ^ (2 * m) :=
    Nat.sum_range_choose (2 * m)
  have hmid : ∀ k ∈ Finset.range (2 * m + 1), (2 * m).choose k ≤ (2 * m).choose m := by
    intro k _
    have h := Nat.choose_le_middle k (2 * m)
    rwa [Nat.mul_div_right m (by omega : 0 < 2)] at h
  have hbound : 2 ^ (2 * m) ≤ (2 * m + 1) * (2 * m).choose m := by
    calc 2 ^ (2 * m) = ∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k := hsum.symm
      _ ≤ ∑ _k ∈ Finset.range (2 * m + 1), (2 * m).choose m := Finset.sum_le_sum hmid
      _ = (2 * m + 1) * (2 * m).choose m := by simp
  have hboundR : ((2 : ℝ) ^ (2 * m)) ≤ (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
    exact_mod_cast hbound
  have hpos1 : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := by positivity
  rw [ge_iff_le, div_le_div_iff₀ hpos1 hpos2]
  linarith

private lemma c09_walk_potential_props (k j : ℕ) (hk : 1 ≤ k) (hj : j ≤ k) :
    -(k : ℝ) ≤ walkPotential k j ∧ walkPotential k j ≤ 0 ∧
    (j < k → |walkPotential k (j + 1) - walkPotential k j| ≤ 2) ∧
    walkPotential k j -
      (walkPotential k (min (j + 1) k) + walkPotential k (j - 1)) / 2 =
        (if j = 0 then (1 : ℝ) else 0) - 1 / ((k : ℝ) + 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk_ne : (k : ℝ) + 1 ≠ 0 := ne_of_gt hk_pos
  have hjR : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold walkPotential
    rw [le_div_iff₀ hk_pos]
    nlinarith [sq_nonneg ((j : ℝ) - (k : ℝ))]
  · unfold walkPotential
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (le_of_lt hk_pos)
  · intro hlt
    unfold walkPotential
    have hdiff : ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) - 2 * (k : ℝ) - 1) / ((k : ℝ) + 1) -
        (j : ℝ) * ((j : ℝ) - 2 * (k : ℝ) - 1) / ((k : ℝ) + 1) =
        (2 * (j : ℝ) - 2 * (k : ℝ)) / ((k : ℝ) + 1) := by
      push_cast; field_simp [hk_ne]; ring
    rw [hdiff, abs_le]
    constructor
    · rw [le_div_iff₀ hk_pos]; linarith
    · rw [div_le_iff₀ hk_pos]; linarith
  · unfold walkPotential
    by_cases h0 : j = 0
    · subst h0
      have hmin : min (0 + 1) k = 1 := Nat.min_eq_left hk
      rw [hmin]
      simp only [↓reduceIte, Nat.zero_sub, Nat.cast_zero, Nat.cast_one]
      field_simp [hk_ne]; ring
    · have hj_ge1 : 1 ≤ j := by omega
      have hsub : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub hj_ge1]; norm_num
      by_cases hjk : j = k
      · subst hjk
        have hmin : min (j + 1) j = j := Nat.min_eq_right (Nat.le_succ j)
        rw [hmin, ite_eq_right (fun h => absurd h h0), hsub]
        field_simp [hk_ne]; ring
      · have hmin : min (j + 1) k = j + 1 := Nat.min_eq_left (by omega)
        rw [hmin, ite_eq_right (fun h => absurd h h0), hsub]
        push_cast
        field_simp [hk_ne]; ring

theorem c09_private_memory_nogo_reflecting_walk :
    (∀ (k j : ℕ), 1 ≤ k → j ≤ k →
        -(k : ℝ) ≤ walkPotential k j ∧ walkPotential k j ≤ 0 ∧
        (j < k → |walkPotential k (j + 1) - walkPotential k j| ≤ 2) ∧
        walkPotential k j -
          (walkPotential k (min (j + 1) k) + walkPotential k (j - 1)) / 2 =
            (if j = 0 then (1 : ℝ) else 0) - 1 / ((k : ℝ) + 1)) ∧
    (∀ (k j : ℕ), 1 ≤ k → j ≤ k →
        let q_plus := min (j + 1) k
        let q_minus := j - 1
        let d_test_plus := (if j = 0 then (1 : ℝ) else 0) - 1 / (2 * ((k : ℝ) + 1)) +
          (walkPotential k q_plus - walkPotential k j) / 2
        let d_test_minus := -(1 / (2 * ((k : ℝ) + 1))) +
          (walkPotential k q_minus - walkPotential k j) / 2
        let d_store_plus := -(1 / (2 * ((k : ℝ) + 1))) +
          (walkPotential k q_plus - walkPotential k j) / 2
        let d_store_minus := (if j = 0 then (1 : ℝ) else 0) - 1 / (2 * ((k : ℝ) + 1)) +
          (walkPotential k q_minus - walkPotential k j) / 2
        (1 / 2 : ℝ) * d_test_plus + (1 / 2 : ℝ) * d_test_minus = 0 ∧
        (1 / 2 : ℝ) * d_store_plus + (1 / 2 : ℝ) * d_store_minus = 0 ∧
        |d_test_plus| ≤ 2 ∧ |d_test_minus| ≤ 2 ∧
        |d_store_plus| ≤ 2 ∧ |d_store_minus| ≤ 2) ∧
    (∀ (N : ℕ) (t : ℝ), 1 ≤ N → 0 < t →
        t ^ 2 / (2 * (N : ℝ) * (2 : ℝ) ^ 2) = t ^ 2 / (8 * (N : ℝ)) ∧
        (Even N → (centralBinomProb (N / 2))⁻¹ ≤ (N : ℝ) + 1)) ∧
    ((∀ b : Fin 2,
        Matrix.kroneckerMap (· * ·) (if b.1 = 0 then pauliI else pauliZ) pauliI *ᵥ bellVec b =
          bellVec 0) ∧
      ((2 : ℂ)⁻¹) • (bellDensity 0 + bellDensity 1) =
        ((2 : ℂ)⁻¹) • (compBasisDensity 0 0 + compBasisDensity 1 1)) ∧
    (∀ k : ℕ, 1 ≤ k → sMem k < 2 * Real.sqrt 2 ∧ sMem k < sMem (k + 1)) ∧
    (sMem 1 = 1 + Real.sqrt 2 ∧ sMem 1 > (2414 : ℝ) / 1000) ∧
    (∀ (k N : ℕ) (s C_N : ℝ), 1 ≤ k → 1 ≤ N → s < sMem k →
        let η := sMem k - s
        C_N ≤ (N : ℝ) / (2 * ((k : ℝ) + 1)) + (k : ℝ) / 2 +
          (η / (8 * (2 * Real.sqrt 2 - 2))) * (N : ℝ) →
        (N : ℝ) ≥ 4 * (k : ℝ) * (2 * Real.sqrt 2 - 2) / η →
        2 * Real.sqrt 2 - (2 * Real.sqrt 2 - 2) * (2 * C_N / (N : ℝ)) ≥ s + η / 2) := by
  refine ⟨c09_walk_potential_props, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 2: martingale increments zero expectation and boundedness
    intro k j hk hj q_plus q_minus d_test_plus d_test_minus d_store_plus d_store_minus
    have hprops := c09_walk_potential_props k j hk hj
    have hpois := hprops.2.2.2
    have hdiff_plus : |walkPotential k q_plus - walkPotential k j| ≤ 2 := by
      dsimp only [q_plus]
      by_cases hjk : j = k
      · subst hjk
        rw [Nat.min_eq_right (Nat.le_succ j), sub_self, abs_zero]; norm_num
      · rw [Nat.min_eq_left (by omega)]
        exact hprops.2.2.1 (by omega)
    have hdiff_minus : |walkPotential k q_minus - walkPotential k j| ≤ 2 := by
      dsimp only [q_minus]
      by_cases h0 : j = 0
      · subst h0; simp
      · have hj1 : j - 1 < k := by omega
        have hstep := (c09_walk_potential_props k (j - 1) hk (by omega)).2.2.1 hj1
        rw [show j - 1 + 1 = j by omega, abs_sub_comm] at hstep
        exact hstep
    have hfrac_pos : 0 ≤ 1 / (2 * ((k : ℝ) + 1)) := by positivity
    have hfrac_le : 1 / (2 * ((k : ℝ) + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hind_bound : |(if j = 0 then (1 : ℝ) else 0) - 1 / (2 * ((k : ℝ) + 1))| ≤ 1 := by
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    have hneg_bound : |-(1 / (2 * ((k : ℝ) + 1)))| ≤ 1 := by
      rw [abs_neg, abs_of_nonneg hfrac_pos]; exact hfrac_le
    have hhalf : 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) := by
      have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk_ne]; ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [d_test_plus, d_test_minus, q_plus, q_minus]; linarith only [hpois, hhalf]
    · dsimp only [d_store_plus, d_store_minus, q_plus, q_minus]; linarith only [hpois, hhalf]
    · dsimp only [d_test_plus]
      have htri := abs_add_le ((if j = 0 then (1 : ℝ) else 0) - 1 / (2 * ((k : ℝ) + 1)))
        ((walkPotential k q_plus - walkPotential k j) / 2)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      linarith only [htri, hind_bound, hdiff_plus]
    · dsimp only [d_test_minus]
      have htri := abs_add_le (-(1 / (2 * ((k : ℝ) + 1))))
        ((walkPotential k q_minus - walkPotential k j) / 2)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      linarith only [htri, hneg_bound, hdiff_minus]
    · dsimp only [d_store_plus]
      have htri := abs_add_le (-(1 / (2 * ((k : ℝ) + 1))))
        ((walkPotential k q_plus - walkPotential k j) / 2)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      linarith only [htri, hneg_bound, hdiff_plus]
    · dsimp only [d_store_minus]
      have htri := abs_add_le ((if j = 0 then (1 : ℝ) else 0) - 1 / (2 * ((k : ℝ) + 1)))
        ((walkPotential k q_minus - walkPotential k j) / 2)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      linarith only [htri, hind_bound, hdiff_minus]
  · -- Part 3: Azuma exponent and even-N central binomial factor
    intro N t hN ht
    constructor
    · ring
    · intro heven
      have h2m : 2 * (N / 2) = N := by
        rcases heven with ⟨m, rfl⟩
        omega
      have hcb := c09_central_binom_ge (N / 2)
      have h2mR : 2 * ((N / 2 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast h2m
      rw [h2mR] at hcb
      have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
      have hinv := inv_anti₀ hpos hcb
      simpa [one_div] using hinv
  · -- Part 4: phase-masked Bell states and separable mixture
    constructor
    · intro b
      ext p
      rcases p with ⟨i, j⟩
      fin_cases b <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mulVec, dotProduct, Matrix.kroneckerMap, pauliI, pauliZ, bellVec,
          Fintype.sum_prod_type, Fin.sum_univ_two]
    · have hrt2_sq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      ext p q
      rcases p with ⟨i1, j1⟩
      rcases q with ⟨i2, j2⟩
      fin_cases i1 <;> fin_cases j1 <;> fin_cases i2 <;> fin_cases j2 <;>
        simp [bellDensity, bellVec, compBasisDensity, hrt2_sq] <;> ring_nf
  · -- Part 5: sMem strictly increasing and below 2√2
    intro k hk
    have hrt2_gt : 2 * Real.sqrt 2 - 2 > 0 := by
      have h1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    unfold sMem
    constructor
    · have hpos : (2 * Real.sqrt 2 - 2) / ((k : ℝ) + 1) > 0 := div_pos hrt2_gt (by positivity)
      linarith
    · have hlt : (2 * Real.sqrt 2 - 2) / (((k + 1 : ℕ) : ℝ) + 1) <
          (2 * Real.sqrt 2 - 2) / ((k : ℝ) + 1) := by
        apply div_lt_div_of_pos_left hrt2_gt (by positivity)
        push_cast; linarith
      linarith
  · -- Part 6: sMem 1 = 1 + √2 > 2.414
    constructor
    · unfold sMem; push_cast; ring
    · unfold sMem
      have hrt2 : Real.sqrt 2 > (1414 : ℝ) / 1000 := by
        rw [gt_iff_lt, Real.lt_sqrt (by norm_num)]; norm_num
      push_cast; linarith
  · -- Part 7: conditional CHSH slack ≥ s + η / 2
    intro k N s C_N hk hN hs η hCN hN_ge
    have hrt2_gt : 2 * Real.sqrt 2 - 2 > 0 := by
      have h1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    have hη_pos : 0 < η := by dsimp only [η]; linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    have hterm_k : (2 * Real.sqrt 2 - 2) * ((k : ℝ) / (N : ℝ)) ≤ η / 4 := by
      have h1 : 4 * (k : ℝ) * (2 * Real.sqrt 2 - 2) ≤ (N : ℝ) * η := by
        rwa [ge_iff_le, div_le_iff₀ hη_pos] at hN_ge
      rw [mul_div_assoc', div_le_div_iff₀ hN_pos (by norm_num)]
      linarith only [h1]
    have h2CN : 2 * C_N / (N : ℝ) ≤
        1 / ((k : ℝ) + 1) + (k : ℝ) / (N : ℝ) + η / (4 * (2 * Real.sqrt 2 - 2)) := by
      have hmul := mul_le_mul_of_nonneg_left hCN (by norm_num : (0 : ℝ) ≤ 2)
      have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hN_pos)
      have hrhs : 2 * ((N : ℝ) / (2 * ((k : ℝ) + 1)) + (k : ℝ) / 2 +
          (η / (8 * (2 * Real.sqrt 2 - 2))) * (N : ℝ)) / (N : ℝ) =
          1 / ((k : ℝ) + 1) + (k : ℝ) / (N : ℝ) + η / (4 * (2 * Real.sqrt 2 - 2)) := by
        have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
        have hrt_ne : 2 * Real.sqrt 2 - 2 ≠ 0 := ne_of_gt hrt2_gt
        field_simp [hN_ne, hk_ne, hrt_ne]; ring
      rwa [hrhs] at hdiv
    have hsub : (2 * Real.sqrt 2 - 2) * (2 * C_N / (N : ℝ)) ≤
        (2 * Real.sqrt 2 - 2) / ((k : ℝ) + 1) + (2 * Real.sqrt 2 - 2) * ((k : ℝ) / (N : ℝ)) +
          η / 4 := by
      have hmul := mul_le_mul_of_nonneg_left h2CN (le_of_lt hrt2_gt)
      have hrhs : (2 * Real.sqrt 2 - 2) *
          (1 / ((k : ℝ) + 1) + (k : ℝ) / (N : ℝ) + η / (4 * (2 * Real.sqrt 2 - 2))) =
          (2 * Real.sqrt 2 - 2) / ((k : ℝ) + 1) + (2 * Real.sqrt 2 - 2) * ((k : ℝ) / (N : ℝ)) +
            η / 4 := by
        have hrt_ne : 2 * Real.sqrt 2 - 2 ≠ 0 := ne_of_gt hrt2_gt
        have hcancel : (2 * Real.sqrt 2 - 2) * (η / (4 * (2 * Real.sqrt 2 - 2))) = η / 4 := by
          rw [mul_div_assoc', mul_comm (2 * Real.sqrt 2 - 2) η, mul_div_mul_right _ _ hrt_ne]
        rw [mul_add, mul_add, hcancel]; ring
      rwa [hrhs] at hmul
    have hsMem_def : sMem k = 2 * Real.sqrt 2 - (2 * Real.sqrt 2 - 2) / ((k : ℝ) + 1) := rfl
    have hη_def : η = sMem k - s := rfl
    linarith only [hsub, hterm_k, hsMem_def, hη_def]

end CHSHDistillation
