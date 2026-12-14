-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CHSHDistillation.Core.SynthesisInterfaces
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Proof of C07 — Explicit Finite-Length Outer Code Arithmetic and Unconditional Onset Bound at `2.16`
-/

@[expose] public section

open scoped BigOperators

namespace CHSHDistillation

private lemma c07_choose_add_le_pow (a r : ℕ) : (a + r).choose a ≤ (a + 1) ^ r := by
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

private lemma c07_uhlmann_cs {m : ℕ} (s f : Fin m → ℝ) (hm : 1 ≤ m)
    (hs : ∀ j, 0 ≤ s j) (_hf : ∀ j, 0 ≤ f j) :
    (∑ j : Fin m, Real.sqrt (s j / (m : ℝ)) * f j) ^ 2 ≤
      ∑ j : Fin m, s j * (f j) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun _ => (1 : ℝ)) (fun j => Real.sqrt (s j) * f j)
  have hlhs : (∑ j : Fin m, Real.sqrt (s j / (m : ℝ)) * f j) =
      (Real.sqrt (m : ℝ))⁻¹ * ∑ j : Fin m, (1 : ℝ) * (Real.sqrt (s j) * f j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Real.sqrt_div (hs j), div_eq_inv_mul, one_mul]
    ring
  rw [hlhs, mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hm_pos)]
  have h1 : (∑ _j : Fin m, (1 : ℝ) ^ 2) = (m : ℝ) := by simp
  have h2 : (∑ j : Fin m, (Real.sqrt (s j) * f j) ^ 2) = ∑ j : Fin m, s j * (f j) ^ 2 := by
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_pow, Real.sq_sqrt (hs j)]
  rw [h1, h2] at hcs
  have hmul := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (le_of_lt hm_pos))
  rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hm_pos), one_mul] at hmul

private lemma c07_H_out_bounds :
    1 ≤ 1 + Real.log (2 * ((8 * ((201 : ℕ) : ℝ) ^ 2) ^ (2 * 10 ^ 44))) ∧
    1 + Real.log (2 * ((8 * ((201 : ℕ) : ℝ) ^ 2) ^ (2 * 10 ^ 44))) < 3 * (10 : ℝ) ^ 45 := by
  have hbase_ge1 : (1 : ℝ) ≤ 8 * ((201 : ℕ) : ℝ) ^ 2 := by norm_num
  have hbase_pos : (0 : ℝ) < 8 * ((201 : ℕ) : ℝ) ^ 2 := by norm_num
  have hpow_ge1 : (1 : ℝ) ≤ (8 * ((201 : ℕ) : ℝ) ^ 2) ^ (2 * 10 ^ 44) := one_le_pow₀ hbase_ge1
  have hpow_ne : (8 * ((201 : ℕ) : ℝ) ^ 2) ^ (2 * 10 ^ 44) ≠ 0 :=
    ne_of_gt (pow_pos hbase_pos _)
  constructor
  · have h2X : (1 : ℝ) ≤ 2 * (8 * ((201 : ℕ) : ℝ) ^ 2) ^ (2 * 10 ^ 44) := by
      calc (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ 2 * (8 * ((201 : ℕ) : ℝ) ^ 2) ^ (2 * 10 ^ 44) :=
            mul_le_mul (by norm_num) hpow_ge1 (by norm_num) (by norm_num)
    exact le_add_of_nonneg_right (Real.log_nonneg h2X)
  · rw [Real.log_mul (by norm_num) hpow_ne, Real.log_pow]
    have hlog2_lt : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
    have hlog_base : Real.log (8 * ((201 : ℕ) : ℝ) ^ 2) < 19 * Real.log 2 := by
      have hval : (8 * ((201 : ℕ) : ℝ) ^ 2) = 323208 := by norm_num
      rw [hval, ← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      apply Real.log_lt_log (by norm_num)
      norm_num
    have hm_cast : ((2 * 10 ^ 44 : ℕ) : ℝ) = 2 * (10 : ℝ) ^ 44 := by
      rw [Nat.cast_mul, Nat.cast_pow]; norm_num
    have h45 : (10 : ℝ) ^ 45 = 10 * (10 : ℝ) ^ 44 := by
      rw [show (45 : ℕ) = 1 + 44 by rfl, pow_add, pow_one]
    have h44_ge1 : (1 : ℝ) ≤ (10 : ℝ) ^ 44 := one_le_pow₀ (by norm_num)
    rw [hm_cast, h45]
    generalize (10 : ℝ) ^ 44 = t at h44_ge1 ⊢
    nlinarith only [hlog2_lt, hlog_base, h44_ge1]

private lemma c07_log_4n1_bound (n : ℕ) (hn : 10 ^ 160 ≤ n) :
    Real.log (4 * (n : ℝ) + 1) ≤ 400 * ((n : ℝ) / (10 : ℝ) ^ 160) := by
  have hlog2_lt : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
  have ht160_pos : (0 : ℝ) < (10 : ℝ) ^ 160 := pow_pos (by norm_num) 160
  have hn_ge_R : (10 : ℝ) ^ 160 ≤ (n : ℝ) := by exact_mod_cast hn
  have h4n1_pos : (0 : ℝ) < 4 * (n : ℝ) + 1 := by linarith only [ht160_pos, hn_ge_R]
  have h4N₀_lt : 4 * (10 : ℝ) ^ 160 + 1 < (2 : ℝ) ^ 536 := by
    have h10 : (10 : ℝ) ^ 3 < (2 : ℝ) ^ 10 := by norm_num
    have h53 : ((10 : ℝ) ^ 3) ^ 53 < ((2 : ℝ) ^ 10) ^ 53 :=
      pow_lt_pow_left₀ h10 (by positivity) (by norm_num)
    have h159 : (10 : ℝ) ^ 159 < (2 : ℝ) ^ 530 := by
      calc (10 : ℝ) ^ 159 = ((10 : ℝ) ^ 3) ^ 53 := by rw [← pow_mul]
        _ < ((2 : ℝ) ^ 10) ^ 53 := h53
        _ = (2 : ℝ) ^ 530 := by rw [← pow_mul]
    have h64 : (2 : ℝ) ^ 536 = 64 * (2 : ℝ) ^ 530 := by
      rw [show (536 : ℕ) = 6 + 530 by rfl, pow_add]; norm_num
    have h160 : (10 : ℝ) ^ 160 = 10 * (10 : ℝ) ^ 159 := by
      rw [show (160 : ℕ) = 1 + 159 by rfl, pow_add, pow_one]
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ 530 := one_le_pow₀ (by norm_num)
    rw [h64, h160]
    generalize (10 : ℝ) ^ 159 = u at h159 ⊢
    generalize (2 : ℝ) ^ 530 = v at h159 hge1 ⊢
    linarith only [h159, hge1]
  have hlog4N₀ : Real.log (4 * (10 : ℝ) ^ 160 + 1) < 400 := by
    have h1 : Real.log (4 * (10 : ℝ) ^ 160 + 1) < Real.log ((2 : ℝ) ^ 536) :=
      Real.log_lt_log (by linarith only [ht160_pos]) h4N₀_lt
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith only [h1, hlog2_lt]
  have h4N₀_pos : (0 : ℝ) < 4 * (10 : ℝ) ^ 160 + 1 := by linarith only [ht160_pos]
  have hratio_le : (4 * (n : ℝ) + 1) / (4 * (10 : ℝ) ^ 160 + 1) ≤ (n : ℝ) / (10 : ℝ) ^ 160 := by
    rw [div_le_div_iff₀ h4N₀_pos ht160_pos]
    generalize (10 : ℝ) ^ 160 = T at hn_ge_R ⊢
    nlinarith only [hn_ge_R]
  have hlog_ratio :
      Real.log ((4 * (n : ℝ) + 1) / (4 * (10 : ℝ) ^ 160 + 1)) ≤ (n : ℝ) / (10 : ℝ) ^ 160 - 1 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos h4n1_pos h4N₀_pos)
    linarith only [h1, hratio_le]
  have hsplit : Real.log (4 * (n : ℝ) + 1) =
      Real.log (4 * (10 : ℝ) ^ 160 + 1) +
        Real.log ((4 * (n : ℝ) + 1) / (4 * (10 : ℝ) ^ 160 + 1)) := by
    rw [Real.log_div (ne_of_gt h4n1_pos) (ne_of_gt h4N₀_pos)]
    ring
  have hge1 : 1 ≤ (n : ℝ) / (10 : ℝ) ^ 160 := (one_le_div ht160_pos).mpr hn_ge_R
  calc Real.log (4 * (n : ℝ) + 1)
      = Real.log (4 * (10 : ℝ) ^ 160 + 1) +
          Real.log ((4 * (n : ℝ) + 1) / (4 * (10 : ℝ) ^ 160 + 1)) := hsplit
    _ ≤ 400 + ((n : ℝ) / (10 : ℝ) ^ 160 - 1) := add_le_add (le_of_lt hlog4N₀) hlog_ratio
    _ ≤ 400 * ((n : ℝ) / (10 : ℝ) ^ 160) := by
        generalize (n : ℝ) / (10 : ℝ) ^ 160 = q at hge1 ⊢
        linarith only [hge1]

private lemma c07_cor_b2_core (n : ℕ) (hn : 10 ^ 160 ≤ n) (H_out : ℝ)
    (hH_ge1 : 1 ≤ H_out) (hH_lt : H_out < 3 * (10 : ℝ) ^ 45) :
    let D : ℕ := 201
    let m_blk : ℕ := 2 * 10 ^ 44
    let μ : ℝ := (9 : ℝ) / 10000
    let η₁ : ℝ := (1 : ℝ) / 1000
    let η₂ : ℝ := (1 : ℝ) / 1000
    ((n / m_blk : ℕ) : ℝ) ≥ (n : ℝ) / (4 * (10 : ℝ) ^ 44) ∧
    ((n / m_blk : ℕ) : ℝ) * μ ^ 2 / (1024 * H_out ^ 2) ≥ (n : ℝ) / (10 : ℝ) ^ 145 ∧
    ((n / m_blk : ℕ) : ℝ) * μ / 8 ≥ (n : ℝ) / (10 : ℝ) ^ 49 ∧
    prop71ErrorBound n D η₁ η₂ (outerCodeErrorE n m_blk D μ H_out) ≤
      Real.exp (-(n : ℝ) / (10 : ℝ) ^ 146) ∧
    μ / (4 * (m_blk : ℝ) * Real.log 2) > (10 : ℝ) ^ (-48 : ℤ) := by
  intro D m_blk μ η₁ η₂
  have hlog2_lt : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hH_pos : 0 < H_out := by linarith only [hH_ge1]
  have ht44_pos : (0 : ℝ) < (10 : ℝ) ^ 44 := pow_pos (by norm_num) 44
  have ht45_pos : (0 : ℝ) < (10 : ℝ) ^ 45 := pow_pos (by norm_num) 45
  have ht49_pos : (0 : ℝ) < (10 : ℝ) ^ 49 := pow_pos (by norm_num) 49
  have ht145_pos : (0 : ℝ) < (10 : ℝ) ^ 145 := pow_pos (by norm_num) 145
  have ht146_pos : (0 : ℝ) < (10 : ℝ) ^ 146 := pow_pos (by norm_num) 146
  have ht160_pos : (0 : ℝ) < (10 : ℝ) ^ 160 := pow_pos (by norm_num) 160
  have hn_ge_R : (10 : ℝ) ^ 160 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le ht160_pos hn_ge_R
  have hm_cast : (m_blk : ℝ) = 2 * (10 : ℝ) ^ 44 := by
    dsimp only [m_blk]; rw [Nat.cast_mul, Nat.cast_pow]; norm_num
  have hℓ_ge : ((n / m_blk : ℕ) : ℝ) ≥ (n : ℝ) / (4 * (10 : ℝ) ^ 44) := by
    have hm_pos : 0 < m_blk := Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num))
    have hm_le_n : m_blk ≤ n := by
      have h1 : m_blk ≤ 10 ^ 160 := by
        calc m_blk = 2 * 10 ^ 44 := rfl
          _ ≤ 10 * 10 ^ 159 :=
              Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
          _ = 10 ^ 160 := by rw [show (160 : ℕ) = 1 + 159 by rfl, pow_add, pow_one]
      exact le_trans h1 hn
    have hℓ_ge1 : 1 ≤ n / m_blk := Nat.div_pos hm_le_n hm_pos
    have hlt : n < (n / m_blk + 1) * m_blk := by
      calc n = m_blk * (n / m_blk) + n % m_blk := (Nat.div_add_mod n m_blk).symm
        _ < m_blk * (n / m_blk) + m_blk := Nat.add_lt_add_left (Nat.mod_lt n hm_pos) _
        _ = (n / m_blk + 1) * m_blk := by
            have := mul_comm m_blk (n / m_blk)
            rw [Nat.add_mul, one_mul, this]
    have hle : n ≤ 2 * (n / m_blk) * m_blk := by
      have hq : n / m_blk + 1 ≤ 2 * (n / m_blk) := by
        generalize n / m_blk = q at hℓ_ge1 ⊢; omega
      exact le_trans (le_of_lt hlt) (Nat.mul_le_mul_right m_blk hq)
    have hleR : (n : ℝ) ≤ ((n / m_blk : ℕ) : ℝ) * (4 * (10 : ℝ) ^ 44) := by
      have h1 : (n : ℝ) ≤ (2 : ℝ) * ((n / m_blk : ℕ) : ℝ) * (m_blk : ℝ) := by exact_mod_cast hle
      rw [hm_cast] at h1
      generalize (10 : ℝ) ^ 44 = t at h1 ⊢
      linarith only [h1]
    rw [ge_iff_le, div_le_iff₀ (mul_pos (by norm_num) ht44_pos)]
    exact hleR
  have hexp1 : ((n / m_blk : ℕ) : ℝ) * μ ^ 2 / (1024 * H_out ^ 2) ≥ (n : ℝ) / (10 : ℝ) ^ 145 := by
    rw [ge_iff_le, div_le_div_iff₀ ht145_pos (mul_pos (by norm_num) (sq_pos_of_pos hH_pos))]
    have hH2 : H_out ^ 2 ≤ (3 * (10 : ℝ) ^ 45) ^ 2 := by
      exact pow_le_pow_left₀ (le_of_lt hH_pos) (le_of_lt hH_lt) 2
    have hnum : ((n / m_blk : ℕ) : ℝ) * μ ^ 2 ≥
        ((n : ℝ) / (4 * (10 : ℝ) ^ 44)) * ((9 : ℝ) / 10000) ^ 2 := by
      dsimp only [μ]
      exact mul_le_mul_of_nonneg_right hℓ_ge (by norm_num)
    have hpow_id : (10 : ℝ) ^ 145 =
        (10 : ℝ) ^ 3 * (10 : ℝ) ^ 44 * ((10 : ℝ) ^ 45) ^ 2 * (10 : ℝ) ^ 8 := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    have hconst : (1024 * (3 * (10 : ℝ) ^ 45) ^ 2) * (4 * (10 : ℝ) ^ 44) * (10 : ℝ) ^ 8 ≤
        81 * (10 : ℝ) ^ 145 := by
      rw [hpow_id]
      have hpos_f : (0 : ℝ) ≤ (10 : ℝ) ^ 44 * ((10 : ℝ) ^ 45) ^ 2 * (10 : ℝ) ^ 8 := by
        exact mul_nonneg (mul_nonneg (le_of_lt ht44_pos) (sq_nonneg _)) (by norm_num)
      have h3 : (10 : ℝ) ^ 3 = 1000 := by norm_num
      rw [h3]
      generalize (10 : ℝ) ^ 44 = a at hpos_f ⊢
      generalize (10 : ℝ) ^ 45 = b at hpos_f ⊢
      generalize (10 : ℝ) ^ 8 = c at hpos_f ⊢
      have h1 : 1024 * (3 * b) ^ 2 * (4 * a) * c = 36864 * (a * b ^ 2 * c) := by ring
      have h2 : 81 * (1000 * a * b ^ 2 * c) = 81000 * (a * b ^ 2 * c) := by ring
      rw [h1, h2]
      linarith only [hpos_f]
    have hA : (n : ℝ) * (1024 * H_out ^ 2) ≤ (n : ℝ) * (1024 * (3 * (10 : ℝ) ^ 45) ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH2 (by norm_num)) (le_of_lt hn_pos)
    have hB : (n : ℝ) * (1024 * (3 * (10 : ℝ) ^ 45) ^ 2) ≤
        ((n : ℝ) / (4 * (10 : ℝ) ^ 44)) * ((9 : ℝ) / 10000) ^ 2 * (10 : ℝ) ^ 145 := by
      have hden : (0 : ℝ) < (4 * (10 : ℝ) ^ 44) * (10 : ℝ) ^ 8 :=
        mul_pos (mul_pos (by norm_num) ht44_pos) (by norm_num)
      have h1 : ((n : ℝ) / (4 * (10 : ℝ) ^ 44)) * ((9 : ℝ) / 10000) ^ 2 * (10 : ℝ) ^ 145 =
          (n : ℝ) * (81 * (10 : ℝ) ^ 145) / ((4 * (10 : ℝ) ^ 44) * (10 : ℝ) ^ 8) := by
        have h10_8 : (10000 : ℝ) ^ 2 = (10 : ℝ) ^ 8 := by norm_num
        rw [div_pow, h10_8]
        generalize (10 : ℝ) ^ 44 = a
        generalize (10 : ℝ) ^ 8 = c
        generalize (10 : ℝ) ^ 145 = d
        ring
      rw [h1, le_div_iff₀ hden]
      have hmul := mul_le_mul_of_nonneg_left hconst (le_of_lt hn_pos)
      have hre : (n : ℝ) * (1024 * (3 * (10 : ℝ) ^ 45) ^ 2) * ((4 * (10 : ℝ) ^ 44) * (10 : ℝ) ^ 8) =
          (n : ℝ) * ((1024 * (3 * (10 : ℝ) ^ 45) ^ 2) * (4 * (10 : ℝ) ^ 44) * (10 : ℝ) ^ 8) := by
        generalize (10 : ℝ) ^ 44 = a; generalize (10 : ℝ) ^ 45 = b; generalize (10 : ℝ) ^ 8 = c
        ring
      rwa [hre]
    have hC : ((n : ℝ) / (4 * (10 : ℝ) ^ 44)) * ((9 : ℝ) / 10000) ^ 2 * (10 : ℝ) ^ 145 ≤
        ((n / m_blk : ℕ) : ℝ) * μ ^ 2 * (10 : ℝ) ^ 145 :=
      mul_le_mul_of_nonneg_right hnum (le_of_lt ht145_pos)
    exact le_trans (le_trans hA hB) hC
  have hexp2 : ((n / m_blk : ℕ) : ℝ) * μ / 8 ≥ (n : ℝ) / (10 : ℝ) ^ 49 := by
    dsimp only [μ]
    have ht49_eq : (10 : ℝ) ^ 49 = 100000 * (10 : ℝ) ^ 44 := by
      rw [show (49 : ℕ) = 5 + 44 by rfl, pow_add]; norm_num
    have h1 : ((n : ℝ) / (4 * (10 : ℝ) ^ 44)) * ((9 : ℝ) / 10000) / 8 ≤
        ((n / m_blk : ℕ) : ℝ) * ((9 : ℝ) / 10000) / 8 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hℓ_ge (by norm_num)) (by norm_num)
    have h2 : (n : ℝ) / (10 : ℝ) ^ 49 ≤ ((n : ℝ) / (4 * (10 : ℝ) ^ 44)) * ((9 : ℝ) / 10000) / 8 := by
      rw [ht49_eq]
      have hq : 0 ≤ (n : ℝ) / (10 : ℝ) ^ 44 := div_nonneg (le_of_lt hn_pos) (le_of_lt ht44_pos)
      have hne : (10 : ℝ) ^ 44 ≠ 0 := ne_of_gt ht44_pos
      have hr1 : ((n : ℝ) / (4 * (10 : ℝ) ^ 44)) * ((9 : ℝ) / 10000) / 8 =
          (9 / 320000) * ((n : ℝ) / (10 : ℝ) ^ 44) := by
        generalize (10 : ℝ) ^ 44 = t at hne ⊢; field_simp [hne]; ring
      have hr2 : (n : ℝ) / (100000 * (10 : ℝ) ^ 44) = (1 / 100000) * ((n : ℝ) / (10 : ℝ) ^ 44) := by
        generalize (10 : ℝ) ^ 44 = t at hne ⊢; field_simp [hne]
      rw [hr1, hr2]
      linarith only [hq]
    exact le_trans h2 h1
  have hrate : μ / (4 * (m_blk : ℝ) * Real.log 2) > (10 : ℝ) ^ (-48 : ℤ) := by
    dsimp only [μ]
    have h10_48 : (10 : ℝ) ^ 48 = 10000 * (10 : ℝ) ^ 44 := by
      rw [show (48 : ℕ) = 4 + 44 by rfl, pow_add]; norm_num
    have ht48_pos : (0 : ℝ) < (10 : ℝ) ^ 48 := pow_pos (by norm_num) 48
    rw [gt_iff_lt, zpow_neg, show ((10 : ℝ) ^ (48 : ℤ)) = (10 : ℝ) ^ 48 from zpow_natCast _ _,
      inv_eq_one_div, hm_cast, div_lt_div_iff₀ ht48_pos (mul_pos (mul_pos (by norm_num) (mul_pos (by norm_num) ht44_pos)) hlog2_pos),
      h10_48]
    generalize (10 : ℝ) ^ 44 = t at ht44_pos ⊢
    nlinarith only [hlog2_lt, ht44_pos]
  refine ⟨hℓ_ge, hexp1, hexp2, ?_, hrate⟩
  -- Final Corollary B.2 error bound ≤ exp(-n / 10^146)
  unfold prop71ErrorBound outerCodeErrorE
  have hD4_le : D ^ 4 - 1 ≤ 2 * 10 ^ 9 := by dsimp only [D]; norm_num
  have hD4_pos : 1 ≤ D ^ 4 := by dsimp only [D]; norm_num
  have h4n1_ge : (1 : ℝ) ≤ 4 * (n : ℝ) + 1 := by linarith only [hn_pos]
  have h4n1_pos : (0 : ℝ) < 4 * (n : ℝ) + 1 := by linarith only [hn_pos]
  have hckr1 : (Nat.choose (2 * n + D ^ 4 - 1) (2 * n) : ℝ) ≤
      (4 * (n : ℝ) + 1) ^ (2 * 10 ^ 9) := by
    have h1 : (Nat.choose (2 * n + D ^ 4 - 1) (2 * n) : ℝ) ≤ (2 * (n : ℝ) + 1) ^ (D ^ 4 - 1) := by
      have hnat := c07_choose_add_le_pow (2 * n) (D ^ 4 - 1)
      have hcast : ((Nat.choose (2 * n + (D ^ 4 - 1)) (2 * n) : ℕ) : ℝ) ≤
          (((2 * n + 1) ^ (D ^ 4 - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      rw [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hcast
      rwa [Nat.add_sub_assoc hD4_pos (2 * n)]
    have h2 : (2 * (n : ℝ) + 1) ^ (D ^ 4 - 1) ≤ (4 * (n : ℝ) + 1) ^ (D ^ 4 - 1) :=
      pow_le_pow_left₀ (by linarith only [hn_pos]) (by linarith only [hn_pos]) _
    exact le_trans (le_trans h1 h2) (pow_le_pow_right₀ h4n1_ge hD4_le)
  have hckr2 : (Nat.choose (m_blk * (n / m_blk) + D ^ 4 - 1) (m_blk * (n / m_blk)) : ℝ) ≤
      (4 * (n : ℝ) + 1) ^ (2 * 10 ^ 9) := by
    have hmul_le : m_blk * (n / m_blk) ≤ n := Nat.mul_div_le n m_blk
    have h1 : (Nat.choose (m_blk * (n / m_blk) + D ^ 4 - 1) (m_blk * (n / m_blk)) : ℝ) ≤
        (((m_blk * (n / m_blk) : ℕ) : ℝ) + 1) ^ (D ^ 4 - 1) := by
      have hnat := c07_choose_add_le_pow (m_blk * (n / m_blk)) (D ^ 4 - 1)
      have hcast : ((Nat.choose (m_blk * (n / m_blk) + (D ^ 4 - 1)) (m_blk * (n / m_blk)) : ℕ) : ℝ) ≤
          (((m_blk * (n / m_blk) + 1) ^ (D ^ 4 - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one] at hcast
      rwa [Nat.add_sub_assoc hD4_pos (m_blk * (n / m_blk))]
    have hmulR : ((m_blk * (n / m_blk) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmul_le
    have h2 : (((m_blk * (n / m_blk) : ℕ) : ℝ) + 1) ^ (D ^ 4 - 1) ≤
        (4 * (n : ℝ) + 1) ^ (D ^ 4 - 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hmulR, hn_pos]) _
    exact le_trans (le_trans h1 h2) (pow_le_pow_right₀ h4n1_ge hD4_le)
  have hsq_le : (4 * (n : ℝ) + 1) ^ 2 ≤ (4 * (n : ℝ) + 1) ^ (4 * 10 ^ 9) :=
    pow_le_pow_right₀ h4n1_ge (by norm_num)
  have hpoly_le : (4 * (n : ℝ) + 1) ^ (2 * 10 ^ 9) ≤ (4 * (n : ℝ) + 1) ^ (4 * 10 ^ 9) :=
    pow_le_pow_right₀ h4n1_ge (by norm_num)
  have hpoly_sq : (4 * (n : ℝ) + 1) ^ (2 * 10 ^ 9) * (4 * (n : ℝ) + 1) ^ (2 * 10 ^ 9) =
      (4 * (n : ℝ) + 1) ^ (4 * 10 ^ 9) := by
    rw [← pow_add, show 2 * 10 ^ 9 + 2 * 10 ^ 9 = 4 * 10 ^ 9 by norm_num]
  have ht145_ge49 : (10 : ℝ) ^ 49 ≤ (10 : ℝ) ^ 145 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have ht145_ge128 : 128 * (10 : ℝ) ^ 6 ≤ (10 : ℝ) ^ 145 := by
    have h1 : (10 : ℝ) ^ 9 ≤ (10 : ℝ) ^ 145 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h2 : (128 : ℝ) * (10 : ℝ) ^ 6 ≤ (10 : ℝ) ^ 9 := by norm_num
    exact le_trans h2 h1
  have he1 : Real.exp (-(n : ℝ) * η₁ ^ 2 / 128) ≤ Real.exp (-(n : ℝ) / (10 : ℝ) ^ 145) := by
    apply Real.exp_le_exp.mpr
    dsimp only [η₁]
    have hrew : -(n : ℝ) * ((1 : ℝ) / 1000) ^ 2 / 128 = -((n : ℝ) / (128 * (10 : ℝ) ^ 6)) := by ring
    rw [hrew, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left (le_of_lt hn_pos) (by norm_num) ht145_ge128)
  have he2 : Real.exp (-(n : ℝ) * η₂ ^ 2 / 32) ≤ Real.exp (-(n : ℝ) / (10 : ℝ) ^ 145) := by
    apply Real.exp_le_exp.mpr
    dsimp only [η₂]
    have hrew : -(n : ℝ) * ((1 : ℝ) / 1000) ^ 2 / 32 = -((n : ℝ) / (32 * (10 : ℝ) ^ 6)) := by ring
    rw [hrew, neg_div]
    have h32 : (32 : ℝ) * (10 : ℝ) ^ 6 ≤ (10 : ℝ) ^ 145 :=
      le_trans (by norm_num : (32 : ℝ) * (10 : ℝ) ^ 6 ≤ 128 * (10 : ℝ) ^ 6) ht145_ge128
    exact neg_le_neg (div_le_div_of_nonneg_left (le_of_lt hn_pos) (by norm_num) h32)
  have he3 : Real.exp (-(((n / m_blk : ℕ) : ℝ) * μ ^ 2) / (1024 * H_out ^ 2)) ≤
      Real.exp (-(n : ℝ) / (10 : ℝ) ^ 145) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div]
    exact neg_le_neg hexp1
  have he4 : Real.exp (-(((n / m_blk : ℕ) : ℝ) * μ) / 8) ≤
      Real.exp (-(n : ℝ) / (10 : ℝ) ^ 145) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div]
    exact neg_le_neg (le_trans (div_le_div_of_nonneg_left (le_of_lt hn_pos) ht49_pos ht145_ge49) hexp2)
  have hP4_nonneg : 0 ≤ (4 * (n : ℝ) + 1) ^ (4 * 10 ^ 9) := pow_nonneg (le_of_lt h4n1_pos) _
  have hE145_nonneg : 0 ≤ Real.exp (-(n : ℝ) / (10 : ℝ) ^ 145) := Real.exp_nonneg _
  have hA : (4 * (n : ℝ) + 1) ^ 2 * Real.exp (-(n : ℝ) * η₁ ^ 2 / 128) ≤
      (4 * (n : ℝ) + 1) ^ (4 * 10 ^ 9) * Real.exp (-(n : ℝ) / (10 : ℝ) ^ 145) :=
    mul_le_mul hsq_le he1 (Real.exp_nonneg _) hP4_nonneg
  have hB1 : (Nat.choose (2 * n + D ^ 4 - 1) (2 * n) : ℝ) * Real.exp (-(n : ℝ) * η₂ ^ 2 / 32) ≤
      (4 * (n : ℝ) + 1) ^ (4 * 10 ^ 9) * Real.exp (-(n : ℝ) / (10 : ℝ) ^ 145) :=
    mul_le_mul (le_trans hckr1 hpoly_le) he2 (Real.exp_nonneg _) hP4_nonneg
  have hB2 : (Nat.choose (2 * n + D ^ 4 - 1) (2 * n) : ℝ) *
      (6 * Real.exp (-(((n / m_blk : ℕ) : ℝ) * μ ^ 2) / (1024 * H_out ^ 2))) ≤
      6 * ((4 * (n : ℝ) + 1) ^ (4 * 10 ^ 9) * Real.exp (-(n : ℝ) / (10 : ℝ) ^ 145)) := by
    calc (Nat.choose (2 * n + D ^ 4 - 1) (2 * n) : ℝ) *
          (6 * Real.exp (-(((n / m_blk : ℕ) : ℝ) * μ ^ 2) / (1024 * H_out ^ 2)))
        ≤ (4 * (n : ℝ) + 1) ^ (4 * 10 ^ 9) * (6 * Real.exp (-(n : ℝ) / (10 : ℝ) ^ 145)) :=
          mul_le_mul (le_trans hckr1 hpoly_le)
            (mul_le_mul_of_nonneg_left he3 (by norm_num : (0 : ℝ) ≤ 6))
            (mul_nonneg (by norm_num) (Real.exp_nonneg _)) hP4_nonneg
      _ = 6 * ((4 * (n : ℝ) + 1) ^ (4 * 10 ^ 9) * Real.exp (-(n : ℝ) / (10 : ℝ) ^ 145)) := by
          rw [← mul_assoc, mul_comm ((4 * (n : ℝ) + 1) ^ (4 * 10 ^ 9)) 6, mul_assoc]
  have hB3 : (Nat.choose (2 * n + D ^ 4 - 1) (2 * n) : ℝ) *
      ((Nat.choose (m_blk * (n / m_blk) + D ^ 4 - 1) (m_blk * (n / m_blk)) : ℝ) *
        Real.exp (-(((n / m_blk : ℕ) : ℝ) * μ) / 8)) ≤
      (4 * (n : ℝ) + 1) ^ (4 * 10 ^ 9) * Real.exp (-(n : ℝ) / (10 : ℝ) ^ 145) := by
    have hmul_c : (Nat.choose (2 * n + D ^ 4 - 1) (2 * n) : ℝ) *
        (Nat.choose (m_blk * (n / m_blk) + D ^ 4 - 1) (m_blk * (n / m_blk)) : ℝ) ≤
        (4 * (n : ℝ) + 1) ^ (4 * 10 ^ 9) := by
      rw [← hpoly_sq]
      exact mul_le_mul hckr1 hckr2 (Nat.cast_nonneg _) (pow_nonneg (le_of_lt h4n1_pos) _)
    calc (Nat.choose (2 * n + D ^ 4 - 1) (2 * n) : ℝ) *
          ((Nat.choose (m_blk * (n / m_blk) + D ^ 4 - 1) (m_blk * (n / m_blk)) : ℝ) *
            Real.exp (-(((n / m_blk : ℕ) : ℝ) * μ) / 8))
        = ((Nat.choose (2 * n + D ^ 4 - 1) (2 * n) : ℝ) *
            (Nat.choose (m_blk * (n / m_blk) + D ^ 4 - 1) (m_blk * (n / m_blk)) : ℝ)) *
            Real.exp (-(((n / m_blk : ℕ) : ℝ) * μ) / 8) := (mul_assoc _ _ _).symm
      _ ≤ (4 * (n : ℝ) + 1) ^ (4 * 10 ^ 9) * Real.exp (-(n : ℝ) / (10 : ℝ) ^ 145) :=
          mul_le_mul hmul_c he4 (Real.exp_nonneg _) hP4_nonneg
  have hsum9 : (4 * (n : ℝ) + 1) ^ 2 * Real.exp (-(n : ℝ) * η₁ ^ 2 / 128) +
      (Nat.choose (2 * n + D ^ 4 - 1) (2 * n) : ℝ) *
        (Real.exp (-(n : ℝ) * η₂ ^ 2 / 32) +
          (6 * Real.exp (-(((n / m_blk : ℕ) : ℝ) * μ ^ 2) / (1024 * H_out ^ 2)) +
            (Nat.choose (m_blk * (n / m_blk) + D ^ 4 - 1) (m_blk * (n / m_blk)) : ℝ) *
              Real.exp (-(((n / m_blk : ℕ) : ℝ) * μ) / 8))) ≤
      9 * ((4 * (n : ℝ) + 1) ^ (4 * 10 ^ 9) * Real.exp (-(n : ℝ) / (10 : ℝ) ^ 145)) := by
    rw [mul_add, mul_add]
    have hstep := add_le_add hA (add_le_add hB1 (add_le_add hB2 hB3))
    generalize (4 * (n : ℝ) + 1) ^ (4 * 10 ^ 9) * Real.exp (-(n : ℝ) / (10 : ℝ) ^ 145) = z at hstep ⊢
    linarith only [hstep]
  have hP4_exp : (4 * (n : ℝ) + 1) ^ (4 * 10 ^ 9) =
      Real.exp (((4 * 10 ^ 9 : ℕ) : ℝ) * Real.log (4 * (n : ℝ) + 1)) := by
    rw [Real.exp_nat_mul, Real.exp_log h4n1_pos]
  have h9_exp : (9 : ℝ) ≤ Real.exp 4 := by
    have h1 := Real.add_one_le_exp (1 : ℝ)
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [h1]
    have h16 : (16 : ℝ) ≤ (Real.exp 1) ^ 4 := by
      calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he2 4
    rw [← Real.exp_nat_mul] at h16
    norm_num at h16
    linarith only [h16]
  have hlog4n1 := c07_log_4n1_bound n hn
  have hfinal : 9 * ((4 * (n : ℝ) + 1) ^ (4 * 10 ^ 9) * Real.exp (-(n : ℝ) / (10 : ℝ) ^ 145)) ≤
      Real.exp (-(n : ℝ) / (10 : ℝ) ^ 146) := by
    calc 9 * ((4 * (n : ℝ) + 1) ^ (4 * 10 ^ 9) * Real.exp (-(n : ℝ) / (10 : ℝ) ^ 145))
        ≤ Real.exp 4 * (Real.exp (((4 * 10 ^ 9 : ℕ) : ℝ) * Real.log (4 * (n : ℝ) + 1)) *
            Real.exp (-(n : ℝ) / (10 : ℝ) ^ 145)) := by
          rw [← hP4_exp]
          exact mul_le_mul_of_nonneg_right h9_exp (mul_nonneg hP4_nonneg hE145_nonneg)
      _ = Real.exp (4 + (((4 * 10 ^ 9 : ℕ) : ℝ) * Real.log (4 * (n : ℝ) + 1) +
            (-(n : ℝ) / (10 : ℝ) ^ 145))) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-(n : ℝ) / (10 : ℝ) ^ 146) := by
          apply Real.exp_le_exp.mpr
          have hcast : ((4 * 10 ^ 9 : ℕ) : ℝ) = 4000000000 := by norm_num
          rw [hcast]
          have hq_ge1 : 1 ≤ (n : ℝ) / (10 : ℝ) ^ 160 := (one_le_div ht160_pos).mpr hn_ge_R
          have h160_145 : (10 : ℝ) ^ 160 = (10 : ℝ) ^ 15 * (10 : ℝ) ^ 145 := by
            rw [show (160 : ℕ) = 15 + 145 by rfl, pow_add]
          have h160_146 : (10 : ℝ) ^ 160 = (10 : ℝ) ^ 14 * (10 : ℝ) ^ 146 := by
            rw [show (160 : ℕ) = 14 + 146 by rfl, pow_add]
          have hn145 : (n : ℝ) / (10 : ℝ) ^ 145 = 1000000000000000 * ((n : ℝ) / (10 : ℝ) ^ 160) := by
            rw [h160_145]
            have h15 : (10 : ℝ) ^ 15 = 1000000000000000 := by norm_num
            have hne := ne_of_gt ht145_pos
            rw [h15]
            generalize (10 : ℝ) ^ 145 = t at hne ⊢
            field_simp [hne]
          have hn146 : (n : ℝ) / (10 : ℝ) ^ 146 = 100000000000000 * ((n : ℝ) / (10 : ℝ) ^ 160) := by
            rw [h160_146]
            have h14 : (10 : ℝ) ^ 14 = 100000000000000 := by norm_num
            have hne := ne_of_gt ht146_pos
            rw [h14]
            generalize (10 : ℝ) ^ 146 = t at hne ⊢
            field_simp [hne]
          rw [neg_div, neg_div, hn145, hn146]
          generalize (n : ℝ) / (10 : ℝ) ^ 160 = q at hq_ge1 hlog4n1 ⊢
          nlinarith only [hlog4n1, hq_ge1]
  exact le_trans hsum9 hfinal

theorem c07_explicit_outer_code_and_onset_216 :
    (∀ (d_sp : ℕ) (p : Fin d_sp → ℝ) (t : ℝ), 1 ≤ d_sp → (∀ k, 0 ≤ p k) → 0 ≤ t →
        ∑ k ∈ Finset.univ.filter (fun k => p k < Real.exp (-t) / (d_sp : ℝ)), p k ≤
          Real.exp (-t)) ∧
    (∀ μ H_out : ℝ, 0 < μ → μ ≤ Real.log 2 → 1 ≤ H_out →
        let a_cut := μ / 8
        let u := a_cut / (4 * H_out ^ 2)
        |u| * H_out ≤ 1 / 2 ∧
        2 * u ^ 2 * H_out ^ 2 - u * a_cut = -(μ ^ 2 / (512 * H_out ^ 2))) ∧
    (∀ (ℓ : ℕ) (μ S_B S_E r_i b_norm K_tar : ℝ), 0 < μ → S_B - S_E ≥ μ →
        0 ≤ r_i → 0 ≤ b_norm → 0 ≤ K_tar →
        r_i ≤ Real.exp ((ℓ : ℝ) * (S_E + μ / 8)) →
        b_norm ≤ Real.exp (-(ℓ : ℝ) * (S_B - μ / 8)) →
        K_tar ≤ Real.exp ((ℓ : ℝ) * μ / 2) →
        r_i * b_norm ≤ Real.exp (-3 * (ℓ : ℝ) * μ / 4) ∧
        Real.sqrt (K_tar * r_i * b_norm) ≤ Real.exp (-(ℓ : ℝ) * μ / 8)) ∧
    (∀ K q : ℝ, 1 ≤ K → K ≤ q → 2 ≤ q → (K ^ 2 - K / q) / (q ^ 2 - 1) ≤ (K / q) ^ 2) ∧
    (∀ (m : ℕ) (s f : Fin m → ℝ), 1 ≤ m → (∀ j, 0 ≤ s j) → (∀ j, 0 ≤ f j) →
        (∑ j : Fin m, Real.sqrt (s j / (m : ℝ)) * f j) ^ 2 ≤
          ∑ j : Fin m, s j * (f j) ^ 2) ∧
    ((∀ ξ : ℝ, 0 < ξ → 4 * Real.sqrt (2 * ξ) < 6 * Real.sqrt ξ) ∧
      (∀ E : ℝ, (1 - E / 2) ^ 2 ≥ 1 - E)) ∧
    (∀ n : ℕ, 10 ^ 160 ≤ n →
        let D : ℕ := 201
        let m_blk : ℕ := 2 * 10 ^ 44
        let μ : ℝ := (9 : ℝ) / 10000
        let H_out : ℝ := 1 + Real.log (2 * ((8 * (D : ℝ) ^ 2) ^ m_blk))
        let η₁ : ℝ := (1 : ℝ) / 1000
        let η₂ : ℝ := (1 : ℝ) / 1000
        H_out < 3 * (10 : ℝ) ^ 45 ∧
        ((n / m_blk : ℕ) : ℝ) ≥ (n : ℝ) / (4 * (10 : ℝ) ^ 44) ∧
        ((n / m_blk : ℕ) : ℝ) * μ ^ 2 / (1024 * H_out ^ 2) ≥ (n : ℝ) / (10 : ℝ) ^ 145 ∧
        ((n / m_blk : ℕ) : ℝ) * μ / 8 ≥ (n : ℝ) / (10 : ℝ) ^ 49 ∧
        prop71ErrorBound n D η₁ η₂ (outerCodeErrorE n m_blk D μ H_out) ≤
          Real.exp (-(n : ℝ) / (10 : ℝ) ^ 146) ∧
        μ / (4 * (m_blk : ℝ) * Real.log 2) > (10 : ℝ) ^ (-48 : ℤ)) := by
  refine ⟨?_, ?_, ?_, ?_, fun m s f hm hs hf => c07_uhlmann_cs s f hm hs hf, ?_, ?_⟩
  · -- Part 1: finite-support entropy tail bound
    intro d_sp p t hd _ _
    have hd_pos : (0 : ℝ) < (d_sp : ℝ) := by exact_mod_cast hd
    have hd_ne : (d_sp : ℝ) ≠ 0 := ne_of_gt hd_pos
    calc ∑ k ∈ Finset.univ.filter (fun k => p k < Real.exp (-t) / (d_sp : ℝ)), p k
        ≤ ∑ _k ∈ Finset.univ.filter (fun k => p k < Real.exp (-t) / (d_sp : ℝ)),
            (Real.exp (-t) / (d_sp : ℝ)) := by
          apply Finset.sum_le_sum
          intro k hk
          exact le_of_lt (Finset.mem_filter.mp hk).2
      _ = ((Finset.univ.filter (fun k => p k < Real.exp (-t) / (d_sp : ℝ))).card : ℝ) *
            (Real.exp (-t) / (d_sp : ℝ)) := by simp
      _ ≤ (d_sp : ℝ) * (Real.exp (-t) / (d_sp : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hcard : (Finset.univ.filter (fun k => p k < Real.exp (-t) / (d_sp : ℝ))).card ≤ d_sp := by
            simpa using Finset.card_filter_le (Finset.univ : Finset (Fin d_sp)) _
          exact_mod_cast hcard
      _ = Real.exp (-t) := by field_simp [hd_ne]
  · -- Part 2: spectral-cut MGF calibration
    intro μ H_out hμ hμlog hH a_cut u
    have hH_pos : 0 < H_out := by linarith
    have hH_ne : H_out ≠ 0 := ne_of_gt hH_pos
    have hlog2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
    have hu_pos : 0 ≤ u := by
      dsimp only [u, a_cut]; positivity
    constructor
    · rw [abs_of_nonneg hu_pos]
      dsimp only [u, a_cut]
      have hsimpl : μ / 8 / (4 * H_out ^ 2) * H_out = μ / (32 * H_out) := by
        field_simp [hH_ne]; ring
      rw [hsimpl, div_le_iff₀ (by positivity)]
      nlinarith
    · dsimp only [u, a_cut]
      field_simp [hH_ne]; ring
  · -- Part 3: rank-norm product
    intro ℓ μ S_B S_E r_i b_norm K_tar hμ hdiff hr hb hK hr_le hb_le hK_le
    have hprod : r_i * b_norm ≤ Real.exp (-3 * (ℓ : ℝ) * μ / 4) := by
      calc r_i * b_norm
          ≤ Real.exp ((ℓ : ℝ) * (S_E + μ / 8)) * Real.exp (-(ℓ : ℝ) * (S_B - μ / 8)) :=
            mul_le_mul hr_le hb_le hb (Real.exp_nonneg _)
        _ = Real.exp ((ℓ : ℝ) * (S_E + μ / 8) + -(ℓ : ℝ) * (S_B - μ / 8)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (-3 * (ℓ : ℝ) * μ / 4) := by
            apply Real.exp_le_exp.mpr
            have hℓ0 : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
            nlinarith
    refine ⟨hprod, ?_⟩
    have htriple : K_tar * r_i * b_norm ≤ Real.exp (-(ℓ : ℝ) * μ / 4) := by
      calc K_tar * r_i * b_norm = K_tar * (r_i * b_norm) := by ring
        _ ≤ Real.exp ((ℓ : ℝ) * μ / 2) * Real.exp (-3 * (ℓ : ℝ) * μ / 4) :=
            mul_le_mul hK_le hprod (mul_nonneg hr hb) (Real.exp_nonneg _)
        _ = Real.exp (-(ℓ : ℝ) * μ / 4) := by rw [← Real.exp_add]; congr 1; ring
    have hsq : Real.sqrt (Real.exp (-(ℓ : ℝ) * μ / 4)) = Real.exp (-(ℓ : ℝ) * μ / 8) := by
      rw [← Real.exp_half]; congr 1; ring
    rw [← hsq]
    exact Real.sqrt_le_sqrt htriple
  · -- Part 4: Haar 2-design variance prefactor
    intro K q hK hKq hq
    have hq_pos : 0 < q := by linarith
    have hq2_pos : 0 < q ^ 2 - 1 := by nlinarith
    rw [div_pow, div_le_div_iff₀ hq2_pos (sq_pos_of_pos hq_pos)]
    have hq_ne : q ≠ 0 := ne_of_gt hq_pos
    have hsimpl : (K ^ 2 - K / q) * q ^ 2 = K ^ 2 * q ^ 2 - K * q := by
      field_simp [hq_ne]
    rw [hsimpl]
    nlinarith
  · -- Part 6: 4 √(2 ξ) < 6 √ξ and (1 - E/2)² ≥ 1 - E
    refine ⟨?_, fun E => by nlinarith [sq_nonneg (E / 2)]⟩
    intro ξ hξ
    have hsq : 0 < Real.sqrt ξ := Real.sqrt_pos.mpr hξ
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hrt2 : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith
  · -- Part 7: Corollary B.2
    intro n hn
    have hHb := c07_H_out_bounds
    exact ⟨hHb.2, c07_cor_b2_core n hn _ hHb.1 hHb.2⟩

end CHSHDistillation
