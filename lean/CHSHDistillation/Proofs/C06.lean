-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CHSHDistillation.Core.SynthesisInterfaces
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Proof of C06 — Scalar Concentration, Martingale Algebra, Central Binomial Balance, CKR Combinatorics, and Decoupling Arithmetic
-/

@[expose] public section

open scoped BigOperators

namespace CHSHDistillation

private lemma c06_hoeffding_mgf (c y lam : ℝ) (hc : 0 < c) (hy1 : -c ≤ y) (hy2 : y ≤ c) :
    Real.exp (lam * y) ≤
      ((c - y) / (2 * c)) * Real.exp (-lam * c) +
      ((c + y) / (2 * c)) * Real.exp (lam * c) ∧
    (Real.exp (-lam * c) + Real.exp (lam * c)) / 2 ≤ Real.exp (lam ^ 2 * c ^ 2 / 2) := by
  constructor
  · have hconv := convexOn_exp
    have ha : 0 ≤ (c - y) / (2 * c) := div_nonneg (by linarith) (by linarith)
    have hb : 0 ≤ (c + y) / (2 * c) := div_nonneg (by linarith) (by linarith)
    have hab : (c - y) / (2 * c) + (c + y) / (2 * c) = 1 := by
      have hc0 : c ≠ 0 := ne_of_gt hc
      field_simp [hc0]; ring
    have hcomb : ((c - y) / (2 * c)) * (-lam * c) + ((c + y) / (2 * c)) * (lam * c) = lam * y := by
      have hc0 : c ≠ 0 := ne_of_gt hc
      field_simp [hc0]; ring
    have h := hconv.2 (Set.mem_univ (-lam * c)) (Set.mem_univ (lam * c)) ha hb hab
    simp only [smul_eq_mul] at h
    rwa [hcomb] at h
  · have hcosh := Real.cosh_le_exp_half_sq (lam * c)
    rw [Real.cosh_eq] at hcosh
    have hlhs : (Real.exp (-lam * c) + Real.exp (lam * c)) / 2 =
        (Real.exp (lam * c) + Real.exp (-(lam * c))) / 2 := by
      ring_nf
    have hrhs : (lam * c) ^ 2 / 2 = lam ^ 2 * c ^ 2 / 2 := by ring
    rw [hlhs, ← hrhs]
    exact hcosh

private lemma c06_central_binom_ge (m : ℕ) :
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

private lemma c06_choose_add_le_pow (a r : ℕ) : (a + r).choose a ≤ (a + 1) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsymm : (a + (r + 1)).choose a = (a + r + 1).choose (r + 1) := by
      rw [Nat.choose_symm_add]
      rfl
    rw [hsymm]
    have hmul : (r + 1) * (a + r + 1).choose (r + 1) = (a + r + 1) * (a + r).choose r := by
      have h := Nat.add_one_mul_choose_eq (a + r) r
      linarith
    have hsymm2 : (a + r).choose r = (a + r).choose a :=
      (Nat.choose_symm_add (a := a) (b := r)).symm
    have hle1 : a + r + 1 ≤ (r + 1) * (a + 1) := by nlinarith
    have hstep : (r + 1) * (a + r + 1).choose (r + 1) ≤ (r + 1) * (a + 1) ^ (r + 1) := by
      calc (r + 1) * (a + r + 1).choose (r + 1)
          = (a + r + 1) * (a + r).choose r := hmul
        _ = (a + r + 1) * (a + r).choose a := by rw [hsymm2]
        _ ≤ ((r + 1) * (a + 1)) * (a + 1) ^ r := Nat.mul_le_mul hle1 ih
        _ = (r + 1) * (a + 1) ^ (r + 1) := by ring
    exact Nat.le_of_mul_le_mul_left hstep (by omega)

theorem c06_compound_and_adaptive_martingale_engine :
    (∀ c y lam : ℝ, 0 < c → -c ≤ y → y ≤ c →
        Real.exp (lam * y) ≤
          ((c - y) / (2 * c)) * Real.exp (-lam * c) +
          ((c + y) / (2 * c)) * Real.exp (lam * c) ∧
        (Real.exp (-lam * c) + Real.exp (lam * c)) / 2 ≤ Real.exp (lam ^ 2 * c ^ 2 / 2)) ∧
    (∀ c_D ξ x : ℝ, 0 ≤ c_D → c_D ≤ 1 → |x| ≤ 4 →
        (1 / 2 : ℝ) * (2 * c_D ^ 2 * ξ) + (1 / 4 : ℝ) * (-4 * (c_D ^ 2 * ξ)) +
          (1 / 4 : ℝ) * 0 = 0 ∧
        |2 * c_D ^ 2 * x| ≤ 16 ∧ |-4 * x| ≤ 16) ∧
    (∀ (n : ℕ) (δ c_D T T' : ℝ), 1 ≤ n → 0 < δ → 0 ≤ c_D → c_D ≤ 1 →
        1 - c_D ^ 2 ≤ δ / 16 → 2 + δ ≤ T → T ≤ 4 → T' < 2 + δ / 2 →
        4 * (n : ℝ) * (c_D ^ 2 * T - T') ≥ (n : ℝ) * δ ∧
        ((n : ℝ) * δ) ^ 2 / (2 * (4 * (n : ℝ)) * (16 : ℝ) ^ 2) = (n : ℝ) * δ ^ 2 / 2048) ∧
    (∀ (n : ℕ) (c_D t_acc t_mock T T' η₁ η₂ : ℝ), 1 ≤ n → 0 ≤ c_D →
        η₁ = c_D ^ 2 * t_acc - t_mock → 0 < η₁ → t_acc ≤ T → T' < t_mock →
        4 * (n : ℝ) * (c_D ^ 2 * T - T') ≥ 4 * (n : ℝ) * η₁ ∧
        (4 * (n : ℝ) * η₁) ^ 2 / (2 * (4 * (n : ℝ)) * (16 : ℝ) ^ 2) = (n : ℝ) * η₁ ^ 2 / 128 ∧
        ((n : ℝ) * η₂) ^ 2 / (2 * (n : ℝ) * (4 : ℝ) ^ 2) = (n : ℝ) * η₂ ^ 2 / 32) ∧
    (∀ m : ℕ, centralBinomProb m ≥ 1 / (2 * (m : ℝ) + 1)) ∧
    (∀ n : ℕ,
        (centralBinomProb (2 * n) * centralBinomProb n)⁻¹ ≤ (4 * (n : ℝ) + 1) * (2 * (n : ℝ) + 1) ∧
        (4 * (n : ℝ) + 1) * (2 * (n : ℝ) + 1) ≤ (4 * (n : ℝ) + 1) ^ 2) ∧
    (∀ n K : ℕ, 1 ≤ K → (Nat.choose (2 * n + K - 1) (2 * n) : ℝ) ≤ (2 * (n : ℝ) + 1) ^ (K - 1)) ∧
    (∀ (n D : ℕ) (δ b_γ : ℝ), 1 ≤ n → 2 ≤ D → 0 < δ → 0 < b_γ →
        let lam0 := min (δ ^ 2 / 2048) b_γ
        ((D ^ 4 - 1 : ℕ) : ℝ) * Real.log (4 * (n : ℝ) + 1) ≤ lam0 * (n : ℝ) / 2 →
        thm11ErrorBound n D δ b_γ ≤ 3 * Real.exp (-lam0 * (n : ℝ) / 2)) ∧
    (∀ p_acc F_acc ε_n : ℝ, 0 < p_acc → F_acc ≤ 1 → 0 ≤ ε_n →
        p_acc * (1 - F_acc) ≤ ε_n →
        F_acc ≥ 1 - ε_n / p_acc ∧
        2 * p_acc * Real.sqrt (1 - F_acc) ≤ 2 * Real.sqrt (p_acc * ε_n)) ∧
    (∀ (n m : ℕ) (μ : ℝ), 1 ≤ m → m ≤ n → 0 < μ → μ ≤ Real.log 2 →
        let ℓ := n / m
        let k_tar := Nat.floor ((n : ℝ) * μ / (4 * (m : ℝ) * Real.log 2))
        k_tar ≤ ℓ ∧ (k_tar : ℝ) * Real.log 2 ≤ (ℓ : ℝ) * μ / 2) := by
  refine ⟨c06_hoeffding_mgf, ?_, ?_, ?_, c06_central_binom_ge, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 2: hidden-mock martingale arithmetic
    intro c_D ξ x hc0 hc1 hx
    refine ⟨by ring, ?_, ?_⟩
    · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
        abs_of_nonneg (sq_nonneg c_D)]
      have hc2 : c_D ^ 2 ≤ 1 := by nlinarith
      nlinarith [abs_nonneg x]
    · rw [abs_mul]
      norm_num
      linarith
  · -- Part 3: Theorem 1.1 hidden-mock slack and exponent
    intro n δ c_D T T' hn hδ hc0 hc1 hcd hT1 hT2 hT'
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hdiff : c_D ^ 2 * T - T' ≥ δ / 4 := by
      have h1 : (1 - c_D ^ 2) * T ≤ (δ / 16) * 4 := by
        nlinarith [sq_nonneg c_D]
      nlinarith
    constructor
    · nlinarith
    · have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      field_simp [hn0]; ring
  · -- Part 4: Proposition 7.1 general threshold slacks and exponents
    intro n c_D t_acc t_mock T T' η₁ η₂ hn hc0 hη₁ hη₁_pos hT hT'
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    refine ⟨?_, ?_, ?_⟩
    · have h1 : c_D ^ 2 * t_acc ≤ c_D ^ 2 * T :=
        mul_le_mul_of_nonneg_left hT (sq_nonneg c_D)
      nlinarith
    · field_simp [hn0]; ring
    · field_simp [hn0]; ring
  · -- Part 6: balance conditioning factor
    intro n
    have h1 := c06_central_binom_ge (2 * n)
    have h2 := c06_central_binom_ge n
    have hp1 : (0 : ℝ) < 1 / (2 * ((2 * n : ℕ) : ℝ) + 1) := by positivity
    have hp2 : (0 : ℝ) < 1 / (2 * (n : ℝ) + 1) := by positivity
    have hprod : (1 / (4 * (n : ℝ) + 1)) * (1 / (2 * (n : ℝ) + 1)) ≤
        centralBinomProb (2 * n) * centralBinomProb n := by
      have h1' : 1 / (4 * (n : ℝ) + 1) ≤ centralBinomProb (2 * n) := by
        convert h1 using 2; push_cast; ring
      exact mul_le_mul h1' h2 (le_of_lt hp2) (le_trans (le_of_lt (by positivity)) h1')
    have hpos_lhs : (0 : ℝ) < (1 / (4 * (n : ℝ) + 1)) * (1 / (2 * (n : ℝ) + 1)) := by positivity
    constructor
    · have hinv := inv_anti₀ hpos_lhs hprod
      have heq : ((1 / (4 * (n : ℝ) + 1)) * (1 / (2 * (n : ℝ) + 1)))⁻¹ =
          (4 * (n : ℝ) + 1) * (2 * (n : ℝ) + 1) := by
        field_simp
      rwa [heq] at hinv
    · nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · -- Part 7: weak-composition CKR polynomial bound
    intro n K hK
    have hnat : (2 * n + (K - 1)).choose (2 * n) ≤ (2 * n + 1) ^ (K - 1) :=
      c06_choose_add_le_pow (2 * n) (K - 1)
    have heq : 2 * n + K - 1 = 2 * n + (K - 1) := by omega
    rw [heq]
    exact_mod_cast hnat
  · -- Part 8: asymptotic exponential dominance
    intro n D δ b_γ hn hD hδ hb lam0 hlog
    unfold thm11ErrorBound
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hD4_ge : 2 ≤ D ^ 4 - 1 := by
      have h16 : 16 ≤ D ^ 4 := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ D ^ 4 := Nat.pow_le_pow_left hD 4
      omega
    have hD4_pos : 1 ≤ D ^ 4 := by omega
    have h4n1_ge : (1 : ℝ) ≤ 4 * (n : ℝ) + 1 := by linarith
    have h4n1_pos : (0 : ℝ) < 4 * (n : ℝ) + 1 := by linarith
    have hpow_le_exp : (4 * (n : ℝ) + 1) ^ (D ^ 4 - 1) ≤ Real.exp (lam0 * (n : ℝ) / 2) := by
      have hlog_eq : (4 * (n : ℝ) + 1) ^ (D ^ 4 - 1) =
          Real.exp (((D ^ 4 - 1 : ℕ) : ℝ) * Real.log (4 * (n : ℝ) + 1)) := by
        rw [Real.exp_nat_mul, Real.exp_log h4n1_pos]
      rw [hlog_eq]
      exact Real.exp_le_exp.mpr hlog
    have hsq_le : (4 * (n : ℝ) + 1) ^ 2 ≤ (4 * (n : ℝ) + 1) ^ (D ^ 4 - 1) :=
      pow_le_pow_right₀ h4n1_ge hD4_ge
    have hckr_le : (Nat.choose (2 * n + D ^ 4 - 1) (2 * n) : ℝ) ≤
        (4 * (n : ℝ) + 1) ^ (D ^ 4 - 1) := by
      have h1 : (Nat.choose (2 * n + D ^ 4 - 1) (2 * n) : ℝ) ≤ (2 * (n : ℝ) + 1) ^ (D ^ 4 - 1) := by
        have hnat := c06_choose_add_le_pow (2 * n) (D ^ 4 - 1)
        rw [show 2 * n + D ^ 4 - 1 = 2 * n + (D ^ 4 - 1) by omega]
        exact_mod_cast hnat
      exact le_trans h1 (pow_le_pow_left₀ (by positivity) (by linarith) _)
    have hlam1 : lam0 ≤ δ ^ 2 / 2048 := min_le_left _ _
    have hlam2 : lam0 ≤ b_γ := min_le_right _ _
    have he1 : Real.exp (-(n : ℝ) * δ ^ 2 / 2048) ≤ Real.exp (-lam0 * (n : ℝ)) := by
      apply Real.exp_le_exp.mpr; nlinarith
    have he2 : Real.exp (-(n : ℝ) * δ ^ 2 / 512) ≤ Real.exp (-lam0 * (n : ℝ)) := by
      apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg δ]
    have he3 : Real.exp (-b_γ * (n : ℝ)) ≤ Real.exp (-lam0 * (n : ℝ)) := by
      apply Real.exp_le_exp.mpr; nlinarith
    have hterm1 : (4 * (n : ℝ) + 1) ^ 2 * Real.exp (-(n : ℝ) * δ ^ 2 / 2048) ≤
        Real.exp (lam0 * (n : ℝ) / 2) * Real.exp (-lam0 * (n : ℝ)) :=
      mul_le_mul (le_trans hsq_le hpow_le_exp) he1 (Real.exp_nonneg _) (Real.exp_nonneg _)
    have hterm2 : (Nat.choose (2 * n + D ^ 4 - 1) (2 * n) : ℝ) *
        (Real.exp (-(n : ℝ) * δ ^ 2 / 512) + Real.exp (-b_γ * (n : ℝ))) ≤
        Real.exp (lam0 * (n : ℝ) / 2) * (Real.exp (-lam0 * (n : ℝ)) + Real.exp (-lam0 * (n : ℝ))) :=
      mul_le_mul (le_trans hckr_le hpow_le_exp) (add_le_add he2 he3)
        (add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
    have hexp_comb : Real.exp (lam0 * (n : ℝ) / 2) * Real.exp (-lam0 * (n : ℝ)) =
        Real.exp (-lam0 * (n : ℝ) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith only [hterm1, hterm2, hexp_comb]
  · -- Part 9: trace-distance decoupling arithmetic
    intro p_acc F_acc ε_n hp hF hε hprod
    constructor
    · rw [ge_iff_le, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hp]
      linarith
    · have h1 : p_acc * Real.sqrt (1 - F_acc) ≤ Real.sqrt (p_acc * ε_n) := by
        have hsq : p_acc * Real.sqrt (1 - F_acc) = Real.sqrt (p_acc ^ 2 * (1 - F_acc)) := by
          rw [Real.sqrt_mul (sq_nonneg p_acc), Real.sqrt_sq (le_of_lt hp)]
        rw [hsq]
        apply Real.sqrt_le_sqrt
        nlinarith
      linarith
  · -- Part 10: compound rank-truncation arithmetic
    intro n m μ hm hmn hμ hμlog ℓ k_tar
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hℓ_ge : 1 ≤ ℓ := Nat.div_pos hmn hm
    have hlt_nat : n < (ℓ + 1) * m := by
      dsimp only [ℓ]
      have hmod := Nat.mod_lt n hm
      have hdiv := Nat.div_add_mod n m
      nlinarith
    have hle_2ℓ : n ≤ 2 * ℓ * m := by
      have : ℓ + 1 ≤ 2 * ℓ := by omega
      nlinarith
    have hle_2ℓR : (n : ℝ) ≤ 2 * (ℓ : ℝ) * (m : ℝ) := by exact_mod_cast hle_2ℓ
    have hratio : (n : ℝ) * μ / (4 * (m : ℝ) * Real.log 2) ≤ (ℓ : ℝ) * μ / (2 * Real.log 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (n : ℝ) * μ * (2 * Real.log 2) ≤ (2 * (ℓ : ℝ) * (m : ℝ)) * μ * (2 * Real.log 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_2ℓR (le_of_lt hμ)) (by positivity)
      linarith only [h1]
    have hfloor_le : (k_tar : ℝ) ≤ (n : ℝ) * μ / (4 * (m : ℝ) * Real.log 2) :=
      Nat.floor_le (by positivity)
    constructor
    · have hk_leR : (k_tar : ℝ) ≤ (ℓ : ℝ) := by
        have hhalf : (ℓ : ℝ) * μ / (2 * Real.log 2) ≤ (ℓ : ℝ) / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]
        have hℓ_nonneg : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
        linarith only [hfloor_le, hratio, hhalf, hℓ_nonneg]
      exact_mod_cast hk_leR
    · have h1 : (k_tar : ℝ) ≤ (ℓ : ℝ) * μ / (2 * Real.log 2) := le_trans hfloor_le hratio
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hlog2_pos)
      have h3 : (ℓ : ℝ) * μ / (2 * Real.log 2) * Real.log 2 = (ℓ : ℝ) * μ / 2 := by
        have hne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
        field_simp [hne]
      rwa [h3] at h2

end CHSHDistillation
