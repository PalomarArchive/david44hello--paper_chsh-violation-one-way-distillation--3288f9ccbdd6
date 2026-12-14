-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CHSHDistillation.Core.SynthesisInterfaces
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Proof of C08 — Fock-Pair Witnesses, Receiver Degradation Covering, Exact `{0, 1}` Spectrum, Binomial Radical Cancellation, and True-Channel Tail Bounds
-/

@[expose] public section

open scoped BigOperators

namespace CHSHDistillation

private lemma c08_choose_id1 (m d i : ℕ) (hi : i ≤ m) :
    (m + d - i).choose d * (m + d).choose i = (m + d).choose d * m.choose i := by
  have h1 : (m + d - i).choose d * d.factorial * (m - i).factorial = (m + d - i).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show d ≤ m + d - i by omega)
    rwa [show m + d - i - d = m - i by omega] at h
  have h2 : (m + d).choose i * i.factorial * (m + d - i).factorial = (m + d).factorial :=
    Nat.choose_mul_factorial_mul_factorial (show i ≤ m + d by omega)
  have h3 : (m + d).choose d * d.factorial * m.factorial = (m + d).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show d ≤ m + d by omega)
    rwa [show m + d - d = m by omega] at h
  have h4 : m.choose i * i.factorial * (m - i).factorial = m.factorial :=
    Nat.choose_mul_factorial_mul_factorial hi
  have hpos : 0 < d.factorial * (m - i).factorial * i.factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc (m + d - i).choose d * (m + d).choose i * (d.factorial * (m - i).factorial * i.factorial)
      = (m + d).choose i * i.factorial * ((m + d - i).choose d * d.factorial * (m - i).factorial) := by ring
    _ = (m + d).choose i * i.factorial * (m + d - i).factorial := by rw [h1]
    _ = (m + d).factorial := h2
    _ = (m + d).choose d * d.factorial * m.factorial := h3.symm
    _ = (m + d).choose d * d.factorial * (m.choose i * i.factorial * (m - i).factorial) := by rw [h4]
    _ = (m + d).choose d * m.choose i * (d.factorial * (m - i).factorial * i.factorial) := by ring

private lemma c08_choose_id2 (m d n_fock i : ℕ) (hi : i ≤ m) (hmn : m - i ≤ n_fock) :
    (m + d - i).choose d * (n_fock + d).choose (m + d - i) =
      (n_fock + d).choose d * n_fock.choose (m - i) := by
  have h1 : (m + d - i).choose d * d.factorial * (m - i).factorial = (m + d - i).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show d ≤ m + d - i by omega)
    rwa [show m + d - i - d = m - i by omega] at h
  have h2 : (n_fock + d).choose (m + d - i) * (m + d - i).factorial *
      (n_fock - (m - i)).factorial = (n_fock + d).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m + d - i ≤ n_fock + d by omega)
    rwa [show n_fock + d - (m + d - i) = n_fock - (m - i) by omega] at h
  have h3 : (n_fock + d).choose d * d.factorial * n_fock.factorial = (n_fock + d).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show d ≤ n_fock + d by omega)
    rwa [show n_fock + d - d = n_fock by omega] at h
  have h4 : n_fock.choose (m - i) * (m - i).factorial * (n_fock - (m - i)).factorial =
      n_fock.factorial :=
    Nat.choose_mul_factorial_mul_factorial hmn
  have hpos : 0 < d.factorial * (m - i).factorial * (n_fock - (m - i)).factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc (m + d - i).choose d * (n_fock + d).choose (m + d - i) *
        (d.factorial * (m - i).factorial * (n_fock - (m - i)).factorial)
      = (n_fock + d).choose (m + d - i) * ((m + d - i).choose d * d.factorial * (m - i).factorial) *
          (n_fock - (m - i)).factorial := by ring
    _ = (n_fock + d).choose (m + d - i) * (m + d - i).factorial * (n_fock - (m - i)).factorial := by
          rw [h1]
    _ = (n_fock + d).factorial := h2
    _ = (n_fock + d).choose d * d.factorial * n_fock.factorial := h3.symm
    _ = (n_fock + d).choose d * d.factorial *
          (n_fock.choose (m - i) * (m - i).factorial * (n_fock - (m - i)).factorial) := by rw [h4]
    _ = (n_fock + d).choose d * n_fock.choose (m - i) *
          (d.factorial * (m - i).factorial * (n_fock - (m - i)).factorial) := by ring

private lemma c08_radical_cancel (s b : ℝ) (m d n_fock i : ℕ) (hi : i ≤ m) :
    ((Nat.choose (m + d - i) d : ℝ) ^ 2) * fockWeight s b (m + d) (n_fock + d) i =
      (Nat.choose (m + d) d : ℝ) * (Nat.choose (n_fock + d) d : ℝ) *
        (s * b) ^ d * fockWeight s b m n_fock i := by
  unfold fockWeight
  have hcond : (i ≤ m + d ∧ m + d - i ≤ n_fock + d) ↔ (i ≤ m ∧ m - i ≤ n_fock) := by omega
  by_cases hmn : m - i ≤ n_fock
  · have hc1 : i ≤ m + d ∧ m + d - i ≤ n_fock + d := hcond.mpr ⟨hi, hmn⟩
    have hc2 : i ≤ m ∧ m - i ≤ n_fock := ⟨hi, hmn⟩
    simp only [hc1, hc2, and_self, ↓reduceIte]
    have hid1 : ((m + d - i).choose d : ℝ) * ((m + d).choose i : ℝ) =
        ((m + d).choose d : ℝ) * (m.choose i : ℝ) := by
      exact_mod_cast c08_choose_id1 m d i hi
    have hid2 : ((m + d - i).choose d : ℝ) * ((n_fock + d).choose (m + d - i) : ℝ) =
        ((n_fock + d).choose d : ℝ) * (n_fock.choose (m - i) : ℝ) := by
      exact_mod_cast c08_choose_id2 m d n_fock i hi hmn
    have hexp1 : m + d - i = (m - i) + d := by omega
    have hexp2 : n_fock + d - (m + d - i) = n_fock - (m - i) := by omega
    rw [hexp2]
    have hs_pow : s ^ (m + d - i) = s ^ d * s ^ (m - i) := by
      rw [hexp1, pow_add]; ring
    have hb_pow : b ^ (m + d - i + 1) = b ^ d * b ^ (m - i + 1) := by
      rw [show m + d - i + 1 = d + (m - i + 1) by omega, pow_add]
    rw [hs_pow, hb_pow, mul_pow]
    calc ((m + d - i).choose d : ℝ) ^ 2 *
          (((m + d).choose i : ℝ) * (s ^ d * s ^ (m - i)) * (1 - s) ^ i *
            ((n_fock + d).choose (m + d - i) : ℝ) * (b ^ d * b ^ (m - i + 1)) *
            (1 - b) ^ (n_fock - (m - i)))
        = (((m + d - i).choose d : ℝ) * ((m + d).choose i : ℝ)) *
          (((m + d - i).choose d : ℝ) * ((n_fock + d).choose (m + d - i) : ℝ)) *
          (s ^ d * b ^ d * s ^ (m - i) * (1 - s) ^ i * b ^ (m - i + 1) *
            (1 - b) ^ (n_fock - (m - i))) := by ring
      _ = (((m + d).choose d : ℝ) * (m.choose i : ℝ)) *
          (((n_fock + d).choose d : ℝ) * (n_fock.choose (m - i) : ℝ)) *
          (s ^ d * b ^ d * s ^ (m - i) * (1 - s) ^ i * b ^ (m - i + 1) *
            (1 - b) ^ (n_fock - (m - i))) := by rw [hid1, hid2]
      _ = ((m + d).choose d : ℝ) * ((n_fock + d).choose d : ℝ) * (s ^ d * b ^ d) *
          ((m.choose i : ℝ) * s ^ (m - i) * (1 - s) ^ i * (n_fock.choose (m - i) : ℝ) *
            b ^ (m - i + 1) * (1 - b) ^ (n_fock - (m - i))) := by ring
  · have hc1 : ¬(i ≤ m + d ∧ m + d - i ≤ n_fock + d) := by omega
    have hc2 : ¬(i ≤ m ∧ m - i ≤ n_fock) := by omega
    simp only [hc1, hc2, ↓reduceIte, mul_zero]

private lemma c08_fockWeight_nonneg {s b : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (m n_fock i : ℕ) :
    0 ≤ fockWeight s b m n_fock i := by
  unfold fockWeight
  split_ifs
  · have h1s : 0 ≤ 1 - s := by linarith
    have h1b : 0 ≤ 1 - b := by linarith
    positivity
  · exact le_rfl

theorem c08_fock_witnesses_degradation_and_radical_cancellation :
    (∀ η r η_j r_max Δ : ℝ, |1 - η| ≤ r → r ≤ r_max → |η_j - η| ≤ Δ →
        degradeNoise r η η_j ≤ r_max + Δ ∧ |1 - η_j| ≤ r_max + Δ) ∧
    (∀ η r : ℝ, 0 < η → |1 - η| ≤ r →
        let s := lossTransmissivity η r
        let b := ampParam η r
        0 < s ∧ s ≤ 1 ∧ 0 < b ∧ b ≤ 1 ∧ s / b = 1 / η ∧ (2 - s) / b - 1 = r / η) ∧
    (∀ S η r : ℝ, S ≥ Real.sqrt (24 / 5) → |1 - η| ≤ r → r ≤ 8 / S ^ 2 - 1 →
        r ≤ witness01RMax ∧
        ∃ j : ℤ, -67 ≤ j ∧ j ≤ 67 ∧ |gridEta j - η| ≤ 1 / 200 ∧
          degradeNoise r η (gridEta j) ≤ witness01RGrid ∧
          |1 - gridEta j| ≤ witness01RGrid) ∧
    (∀ S η r : ℝ, S ≥ Real.sqrt (200 / 43) → |1 - η| ≤ r → r ≤ 8 / S ^ 2 - 1 →
        r ≤ witness516RMax ∧
        ∃ j : ℤ, -72 ≤ j ∧ j ≤ 72 ∧ |gridEta j - η| ≤ 1 / 200 ∧
          degradeNoise r η (gridEta j) ≤ witness516RGrid ∧
          |1 - gridEta j| ≤ witness516RGrid) ∧
    (∀ (p₀ p₁ s b : ℝ) (C : ℕ),
        (∑ i ∈ Finset.range (C + 1), lowA p₀ b i) + lowUov p₀ b C = p₀ ∧
        (∑ i ∈ Finset.range (C + 1), lowD p₁ s b i) + lowVov p₁ s b C = p₁ ∧
        (∀ i : ℕ,
          lowA p₀ b i * lowD p₁ s b (i + 1) - lowA p₀ b i * lowT p₁ s b (i + 1) =
            lowA p₀ b i * lowL p₁ s b (i + 1))) ∧
    (∀ (s b : ℝ) (m d n_fock i : ℕ), i ≤ m →
        ((Nat.choose (m + d - i) d : ℝ) ^ 2) * fockWeight s b (m + d) (n_fock + d) i =
          (Nat.choose (m + d) d : ℝ) * (Nat.choose (n_fock + d) d : ℝ) *
            (s * b) ^ d * fockWeight s b m n_fock i) ∧
    (∀ (p s b : ℝ) (m d n_fock : ℕ), 0 ≤ p → p ≤ 1 → 0 ≤ s → s ≤ 1 → 0 ≤ b → b ≤ 1 →
        (∑ i ∈ Finset.range (m + 1),
          Real.sqrt (p * (1 - p) * fockWeight s b m n_fock i *
            fockWeight s b (m + d) (n_fock + d) i)) ^ 2 =
          p * (1 - p) * (Nat.choose (m + d) d : ℝ) * (Nat.choose (n_fock + d) d : ℝ) *
            (s * b) ^ d *
            (∑ i ∈ Finset.range (m + 1),
              fockWeight s b m n_fock i / (Nat.choose (m + d - i) d : ℝ)) ^ 2) ∧
    (∀ η r : ℝ, 0 < η → |1 - η| ≤ r → r ≤ 18 / 25 →
        let z_amp := 1 - ampParam η r
        z_amp ≤ r ∧ (1 - z_amp) / (1 - z_amp * ((6 : ℝ) / 5)) ≤ 35 / 17) ∧
    (((5 : ℝ) / 6) ^ 369 * ((35 : ℝ) / 17) ^ 17 < (10 : ℝ) ^ (-23 : ℤ) ∧
      2 * Real.sqrt ((10 : ℝ) ^ (-23 : ℤ)) +
        ((2 : ℝ) ^ 19 * (385 : ℝ) ^ 4) / (((7 : ℝ) / 25) * (10 : ℝ) ^ 22) <
          5 * (10 : ℝ) ^ (-6 : ℤ) ∧
      Real.sqrt (200 / 43) < (2157 : ℝ) / 1000 ∧
      1 - (pathContrast 100) ^ 2 < 1 / 4000 ∧
      (pathContrast 100) ^ 2 * ((216 : ℝ) / 100) - (2158 : ℝ) / 1000 > 1 / 1000 ∧
      (dyadicScaleP : ℝ) * ((9 : ℝ) / 4) * ((3 : ℝ) ^ (-65 : ℤ)) < 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, c08_radical_cancel, ?_, ?_, ?_⟩
  · -- Part 1: receiver degradation cone preservation
    intro η r η_j r_max Δ hcone hr hΔ
    unfold degradeNoise
    constructor
    · linarith
    · have htri : |1 - η_j| ≤ |1 - η| + |η_j - η| := by
        have h := abs_add_le (1 - η) (η - η_j)
        rw [show (1 - η) + (η - η_j) = 1 - η_j by ring, abs_sub_comm η η_j] at h
        exact h
      linarith
  · -- Part 2: pure-loss + amplifier factorization
    intro η r hη hcone s b
    have h1 : 1 - η ≤ r := (abs_le.mp hcone).2
    have h2 : η - 1 ≤ r := by linarith [(abs_le.mp hcone).1]
    have hden_ge2 : 2 ≤ 1 + η + r := by linarith
    have hden_ge2η : 2 * η ≤ 1 + η + r := by linarith
    have hden_pos : 0 < 1 + η + r := by linarith
    have hden_ne : 1 + η + r ≠ 0 := ne_of_gt hden_pos
    have hη_ne : η ≠ 0 := ne_of_gt hη
    dsimp only [s, b, ampParam, lossTransmissivity]
    refine ⟨by positivity, ?_, by positivity, ?_, ?_, ?_⟩
    · rw [div_le_one hden_pos]; linarith
    · rw [div_mul_eq_mul_div, div_le_one hden_pos]; linarith
    · field_simp [hden_ne, hη_ne]
    · field_simp [hden_ne, hη_ne]; ring
  · -- Part 3: {0, 1} continuum covering
    intro S η r hS hcone hr
    have hS_pos : 0 < S := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hS
    have hS2 : (24 : ℝ) / 5 ≤ S ^ 2 := by
      have h := mul_self_le_mul_self (Real.sqrt_nonneg _) hS
      rwa [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 24 / 5), ← sq] at h
    have hr_le : r ≤ witness01RMax := by
      unfold witness01RMax
      have h8 : 8 / S ^ 2 ≤ 8 / ((24 : ℝ) / 5) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hS2
      linarith
    refine ⟨hr_le, ?_⟩
    let j : ℤ := Int.floor (100 * (η - 1) + 1 / 2)
    have hlo : (j : ℝ) ≤ 100 * (η - 1) + 1 / 2 := Int.floor_le _
    have hhi : 100 * (η - 1) + 1 / 2 < (j : ℝ) + 1 := Int.lt_floor_add_one _
    have hdist : |gridEta j - η| ≤ 1 / 200 := by
      unfold gridEta
      rw [abs_le]
      constructor <;> linarith
    have hη_lo : -(2 : ℝ) / 3 ≤ η - 1 := by
      have := (abs_le.mp hcone).2
      unfold witness01RMax at hr_le; linarith
    have hη_hi : η - 1 ≤ (2 : ℝ) / 3 := by
      have := (abs_le.mp hcone).1
      unfold witness01RMax at hr_le; linarith
    have hj_ge : -67 ≤ j := by
      apply Int.le_floor.mpr
      push_cast; linarith
    have hj_le : j ≤ 67 := by
      have hlt : j < 68 := by
        apply Int.floor_lt.mpr
        push_cast; linarith
      omega
    refine ⟨j, hj_ge, hj_le, hdist, ?_, ?_⟩
    · unfold degradeNoise witness01RGrid witness01RMax at *
      linarith
    · have htri : |1 - gridEta j| ≤ |1 - η| + |gridEta j - η| := by
        have h := abs_add_le (1 - η) (η - gridEta j)
        rw [show (1 - η) + (η - gridEta j) = 1 - gridEta j by ring, abs_sub_comm η (gridEta j)] at h
        exact h
      unfold witness01RGrid witness01RMax at *
      linarith
  · -- Part 4: {5, 16} continuum covering
    intro S η r hS hcone hr
    have hS2 : (200 : ℝ) / 43 ≤ S ^ 2 := by
      have h := mul_self_le_mul_self (Real.sqrt_nonneg _) hS
      rwa [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 200 / 43), ← sq] at h
    have hr_le : r ≤ witness516RMax := by
      unfold witness516RMax
      have h8 : 8 / S ^ 2 ≤ 8 / ((200 : ℝ) / 43) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hS2
      linarith
    refine ⟨hr_le, ?_⟩
    let j : ℤ := Int.floor (100 * (η - 1) + 1 / 2)
    have hlo : (j : ℝ) ≤ 100 * (η - 1) + 1 / 2 := Int.floor_le _
    have hhi : 100 * (η - 1) + 1 / 2 < (j : ℝ) + 1 := Int.lt_floor_add_one _
    have hdist : |gridEta j - η| ≤ 1 / 200 := by
      unfold gridEta
      rw [abs_le]
      constructor <;> linarith
    have hη_lo : -(18 : ℝ) / 25 ≤ η - 1 := by
      have := (abs_le.mp hcone).2
      unfold witness516RMax at hr_le; linarith
    have hη_hi : η - 1 ≤ (18 : ℝ) / 25 := by
      have := (abs_le.mp hcone).1
      unfold witness516RMax at hr_le; linarith
    have hj_ge : -72 ≤ j := by
      apply Int.le_floor.mpr
      push_cast; linarith
    have hj_le : j ≤ 72 := by
      have hlt : j < 73 := by
        apply Int.floor_lt.mpr
        push_cast; linarith
      omega
    refine ⟨j, hj_ge, hj_le, hdist, ?_, ?_⟩
    · unfold degradeNoise witness516RGrid witness516RMax at *
      linarith
    · have htri : |1 - gridEta j| ≤ |1 - η| + |gridEta j - η| := by
        have h := abs_add_le (1 - η) (η - gridEta j)
        rw [show (1 - η) + (η - gridEta j) = 1 - gridEta j by ring, abs_sub_comm η (gridEta j)] at h
        exact h
      unfold witness516RGrid witness516RMax at *
      linarith
  · -- Part 5: {0, 1} exact overflow normalization and determinant identity
    intro p₀ p₁ s b C
    refine ⟨?_, ?_, ?_⟩
    · induction C with
      | zero => simp [lowA, lowUov]; ring
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hstep : lowA p₀ b (k + 1) + lowUov p₀ b (k + 1) = lowUov p₀ b k := by
          unfold lowA lowUov; ring
        linarith
    · induction C with
      | zero => simp [lowD, lowL, lowT, lowVov]; ring
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hstep : lowD p₁ s b (k + 1) + lowVov p₁ s b (k + 1) = lowVov p₁ s b k := by
          unfold lowD lowL lowT lowVov
          push_cast
          ring
        linarith
    · intro i
      unfold lowD; ring
  · -- Part 7: radical-free formula for t_n²
    intro p s b m d n_fock hp0 hp1 hs0 hs1 hb0 hb1
    set K : ℝ := p * (1 - p) * ((m + d).choose d : ℝ) * ((n_fock + d).choose d : ℝ) * (s * b) ^ d
    have hK_nonneg : 0 ≤ K := by
      dsimp only [K]
      have h1p : 0 ≤ 1 - p := by linarith
      positivity
    have hterm : ∀ i ∈ Finset.range (m + 1),
        Real.sqrt (p * (1 - p) * fockWeight s b m n_fock i *
          fockWeight s b (m + d) (n_fock + d) i) =
        Real.sqrt K * (fockWeight s b m n_fock i / ((m + d - i).choose d : ℝ)) := by
      intro i hi_mem
      have hi : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
      have hc_pos : (0 : ℝ) < ((m + d - i).choose d : ℝ) := by
        exact_mod_cast Nat.choose_pos (show d ≤ m + d - i by omega)
      have hc_ne : ((m + d - i).choose d : ℝ) ≠ 0 := ne_of_gt hc_pos
      have hfw : fockWeight s b (m + d) (n_fock + d) i =
          ((m + d).choose d : ℝ) * ((n_fock + d).choose d : ℝ) * (s * b) ^ d *
            fockWeight s b m n_fock i / (((m + d - i).choose d : ℝ) ^ 2) := by
        have h := c08_radical_cancel s b m d n_fock i hi
        rw [eq_div_iff (pow_ne_zero 2 hc_ne)]
        linarith only [h]
      have hprod : p * (1 - p) * fockWeight s b m n_fock i *
          fockWeight s b (m + d) (n_fock + d) i =
          K * (fockWeight s b m n_fock i / ((m + d - i).choose d : ℝ)) ^ 2 := by
        rw [hfw]; dsimp only [K]; field_simp [hc_ne]
      rw [hprod, Real.sqrt_mul hK_nonneg,
        Real.sqrt_sq (div_nonneg (c08_fockWeight_nonneg hs0 hs1 hb0 hb1 m n_fock i) (le_of_lt hc_pos))]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_pow, Real.sq_sqrt hK_nonneg]
  · -- Part 8: true-channel z_amp ≤ r and (1 - z_amp) / (1 - 6 z_amp / 5) ≤ 35 / 17
    intro η r hη hcone hr z_amp
    have h1 : 1 - η ≤ r := (abs_le.mp hcone).2
    have h2 : η - 1 ≤ r := by linarith [(abs_le.mp hcone).1]
    have hden_pos : 0 < 1 + η + r := by linarith
    have hz_eq : z_amp = (1 - η + r) / (1 + η + r) := by
      dsimp only [z_amp, ampParam, lossTransmissivity]
      field_simp [ne_of_gt hden_pos]; ring
    have hz_le : z_amp ≤ r := by
      rw [hz_eq, div_le_iff₀ hden_pos]
      nlinarith
    have hz_nonneg : 0 ≤ z_amp := by
      rw [hz_eq]; exact div_nonneg (by linarith) (le_of_lt hden_pos)
    refine ⟨hz_le, ?_⟩
    have hden2 : 0 < 1 - z_amp * ((6 : ℝ) / 5) := by linarith
    rw [div_le_iff₀ hden2]
    linarith
  · -- Part 9: numerical bounds
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h13 : ((5 : ℝ) / 6) ^ 13 < (19 : ℝ) / 200 := by norm_num
      have h5 : ((5 : ℝ) / 6) ^ 5 < (1 : ℝ) / 2 := by norm_num
      have h14 : ((19 : ℝ) / 20) ^ 14 < (1 : ℝ) / 2 := by norm_num
      have h28 : (((5 : ℝ) / 6) ^ 13) ^ 28 < (1 / 4) * ((10 : ℝ) ^ (-28 : ℤ)) := by
        have hstep1 : (((5 : ℝ) / 6) ^ 13) ^ 28 < ((19 : ℝ) / 200) ^ 28 :=
          pow_lt_pow_left₀ h13 (by positivity) (by norm_num)
        have hstep2 : ((19 : ℝ) / 200) ^ 28 = (((19 : ℝ) / 20) ^ 14) ^ 2 * ((10 : ℝ) ^ (-28 : ℤ)) := by
          have h1 : (19 : ℝ) / 200 = ((19 : ℝ) / 20) * (10 : ℝ) ^ (-1 : ℤ) := by norm_num
          rw [h1, mul_pow, ← pow_mul, ← zpow_natCast ((10 : ℝ) ^ (-1 : ℤ)), ← zpow_mul]
          norm_num
        have hstep3 : (((19 : ℝ) / 20) ^ 14) ^ 2 < (1 / 2 : ℝ) ^ 2 :=
          pow_lt_pow_left₀ h14 (by positivity) (by norm_num)
        rw [hstep2] at hstep1
        have hpos : (0 : ℝ) < (10 : ℝ) ^ (-28 : ℤ) := by positivity
        nlinarith only [hstep1, hstep3, hpos]
      have h369 : ((5 : ℝ) / 6) ^ 369 < (1 / 8) * ((10 : ℝ) ^ (-28 : ℤ)) := by
        have hsplit : ((5 : ℝ) / 6) ^ 369 = (((5 : ℝ) / 6) ^ 13) ^ 28 * ((5 : ℝ) / 6) ^ 5 := by
          rw [← pow_mul, ← pow_add]
        rw [hsplit]
        have hpos1 : (0 : ℝ) < (((5 : ℝ) / 6) ^ 13) ^ 28 := by positivity
        have hpos2 : (0 : ℝ) < ((5 : ℝ) / 6) ^ 5 := by positivity
        nlinarith only [h28, h5, hpos1, hpos2]
      have h17 : ((35 : ℝ) / 17) ^ 17 < 3 * (10 : ℝ) ^ 5 := by norm_num
      have hprod : ((5 : ℝ) / 6) ^ 369 * ((35 : ℝ) / 17) ^ 17 <
          ((1 / 8) * ((10 : ℝ) ^ (-28 : ℤ))) * (3 * (10 : ℝ) ^ 5) :=
        mul_lt_mul'' h369 h17 (by positivity) (by positivity)
      have hten : ((10 : ℝ) ^ (-28 : ℤ)) * ((10 : ℝ) ^ 5) = (10 : ℝ) ^ (-23 : ℤ) := by
        rw [← zpow_natCast (10 : ℝ) 5, ← zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0)]
        norm_num
      have hpos23 : (0 : ℝ) < (10 : ℝ) ^ (-23 : ℤ) := by positivity
      calc ((5 : ℝ) / 6) ^ 369 * ((35 : ℝ) / 17) ^ 17
          < ((1 / 8) * ((10 : ℝ) ^ (-28 : ℤ))) * (3 * (10 : ℝ) ^ 5) := hprod
        _ = (3 / 8 : ℝ) * (10 : ℝ) ^ (-23 : ℤ) := by rw [← hten]; ring
        _ < (10 : ℝ) ^ (-23 : ℤ) := by linarith only [hpos23]
    · have hrt : Real.sqrt ((10 : ℝ) ^ (-23 : ℤ)) < (10 : ℝ) ^ (-11 : ℤ) := by
        rw [Real.sqrt_lt' (by positivity)]
        norm_num
      have hnum : (2 : ℝ) * ((10 : ℝ) ^ (-11 : ℤ)) +
          ((2 : ℝ) ^ 19 * (385 : ℝ) ^ 4) / (((7 : ℝ) / 25) * (10 : ℝ) ^ 22) <
            5 * (10 : ℝ) ^ (-6 : ℤ) := by norm_num
      exact lt_trans (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hrt two_pos) le_rfl) hnum
    · rw [Real.sqrt_lt' (by norm_num)]; norm_num
    · have hc_eq : 1 - (pathContrast 100) ^ 2 = (Real.sin (Real.pi / 202)) ^ 2 := by
        unfold pathContrast
        have h202 : (2 : ℝ) * ((100 : ℕ) : ℝ) + 2 = 202 := by norm_num
        rw [h202]
        linarith [Real.sin_sq_add_cos_sq (Real.pi / 202)]
      rw [hc_eq]
      have hpos : 0 ≤ Real.pi / 202 := by positivity
      have hsin_nn : 0 ≤ Real.sin (Real.pi / 202) := by
        apply Real.sin_nonneg_of_nonneg_of_le_pi hpos
        linarith [Real.pi_pos]
      have hsin_le : Real.sin (Real.pi / 202) ≤ Real.pi / 202 := Real.sin_le hpos
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have hsq : (Real.sin (Real.pi / 202)) ^ 2 ≤ (Real.pi / 202) ^ 2 :=
        pow_le_pow_left₀ hsin_nn hsin_le 2
      have hnum : (Real.pi / 202) ^ 2 < 1 / 4000 := by
        have hlt : Real.pi / 202 < 3.15 / 202 := by linarith
        have h1 : (Real.pi / 202) ^ 2 < (3.15 / 202) ^ 2 :=
          pow_lt_pow_left₀ hlt hpos (by norm_num)
        have h2 : (3.15 / 202 : ℝ) ^ 2 < 1 / 4000 := by norm_num
        linarith
      linarith
    · have h1m : 1 - (pathContrast 100) ^ 2 < 1 / 4000 := by
        have hc_eq : 1 - (pathContrast 100) ^ 2 = (Real.sin (Real.pi / 202)) ^ 2 := by
          unfold pathContrast
          have h202 : (2 : ℝ) * ((100 : ℕ) : ℝ) + 2 = 202 := by norm_num
          rw [h202]
          linarith [Real.sin_sq_add_cos_sq (Real.pi / 202)]
        rw [hc_eq]
        have hpos : 0 ≤ Real.pi / 202 := by positivity
        have hsin_nn : 0 ≤ Real.sin (Real.pi / 202) :=
          Real.sin_nonneg_of_nonneg_of_le_pi hpos (by linarith [Real.pi_pos])
        have hsin_le : Real.sin (Real.pi / 202) ≤ Real.pi / 202 := Real.sin_le hpos
        have hsq : (Real.sin (Real.pi / 202)) ^ 2 ≤ (Real.pi / 202) ^ 2 :=
          pow_le_pow_left₀ hsin_nn hsin_le 2
        have hlt : Real.pi / 202 < 3.15 / 202 := by linarith [Real.pi_lt_d2]
        have h1 : (Real.pi / 202) ^ 2 < (3.15 / 202) ^ 2 :=
          pow_lt_pow_left₀ hlt hpos (by norm_num)
        linarith [show (3.15 / 202 : ℝ) ^ 2 < 1 / 4000 by norm_num]
      linarith
    · unfold dyadicScaleP; norm_num

end CHSHDistillation
