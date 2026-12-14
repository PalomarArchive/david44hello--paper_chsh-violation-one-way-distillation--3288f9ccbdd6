-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CHSHDistillation.Core.OscillatorTransfer
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Proof of C04: Uniform Oscillator Harmonic-Measure and Entropy Bounds (Section 4, Lemma 4.1)
-/

@[expose] public section

open scoped BigOperators Matrix

namespace CHSHDistillation

private lemma c04_part1 (τ : ℝ) (hτ : 0 < τ) : Matrix.det (symplecticM τ) = 1 := by
  unfold symplecticM
  simp only [Matrix.det_fin_two_of]
  by_cases hle : τ ≤ 1
  · simp only [hle, ↓reduceIte, abs_of_nonneg (by linarith : 0 ≤ 1 - τ)]
    have h1 : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt hτ.le
    have h2 : Real.sqrt (1 - τ) * Real.sqrt (1 - τ) = 1 - τ :=
      Real.mul_self_sqrt (by linarith)
    nlinarith
  · simp only [hle, ↓reduceIte, abs_of_neg (by linarith : 1 - τ < 0)]
    have h1 : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt hτ.le
    have h2 : Real.sqrt (-(1 - τ)) * Real.sqrt (-(1 - τ)) = τ - 1 := by
      have := Real.mul_self_sqrt (by linarith : 0 ≤ -(1 - τ))
      linarith
    nlinarith

private lemma sqrt_oscAStar : Real.sqrt oscAStar = (256 : ℝ)⁻¹ := by
  unfold oscAStar
  rw [show ((2 : ℝ) ^ 16)⁻¹ = ((256 : ℝ)⁻¹) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma c04_part2 (z : ℝ) :
    |z| * Real.exp (-z ^ 2 / 2 + Real.sqrt oscAStar * |z|) ≤ 2 := by
  rw [sqrt_oscAStar]
  have hpos : 0 < Real.exp (z ^ 2 / 2 - (256 : ℝ)⁻¹ * |z|) := Real.exp_pos _
  have hinv : Real.exp (-z ^ 2 / 2 + (256 : ℝ)⁻¹ * |z|) =
      (Real.exp (z ^ 2 / 2 - (256 : ℝ)⁻¹ * |z|))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hinv, ← div_eq_mul_inv, div_le_iff₀ hpos]
  have hexp := Real.add_one_le_exp (z ^ 2 / 2 - (256 : ℝ)⁻¹ * |z|)
  have hsq : |z| ^ 2 = z ^ 2 := sq_abs z
  nlinarith [sq_nonneg (|z| - 129 / 256)]

private lemma c04_part3 : (1 : ℝ) / 32 - 2 * Real.sqrt oscAStar > 1 / 64 := by
  rw [sqrt_oscAStar]; norm_num

private lemma c04_part4 (h : ℝ) (hh0 : 0 < h) (hh1 : h ≤ 1) :
    let R := oscR h
    let L := R ^ 2
    let a := oscAStar
    (∀ t : ℝ, |t| < L → 0 ≤ harmonicDensity a L t) ∧
    (∀ x : ℝ, 0 < x → x < R → 2 * x * harmonicDensity a L (x ^ 2) ≤ (Real.sqrt a)⁻¹) ∧
    (∀ t : ℝ, 1 ≤ t → t ≤ L / 2 → harmonicDensity a L t ≥ a / (4 * Real.pi * t ^ 2)) ∧
    2 * a / Real.pi < 1 ∧
    (1 / 2 : ℝ) * Real.log (1 + (Real.sqrt a)⁻¹) < 3 ∧
    1 + Real.log (1 / oscRhoStar h) + 3 -
      (a * oscDelta0 h / (4 * Real.pi)) * Real.log (L / 2) < -Real.log 64 := by
  intro R L a
  have hρ_pos : 0 < oscRhoStar h := by unfold oscRhoStar; positivity
  have h1ρ_ge : 1000 ≤ 1 / oscRhoStar h := by
    unfold oscRhoStar
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hlog_ρ_nn : 0 ≤ Real.log (1 / oscRhoStar h) :=
    Real.log_nonneg (by linarith)
  have hlogR_ge : (2 : ℝ) ^ 24 * 12 ≤ oscLogR h := by
    unfold oscLogR
    have h1 : (2 : ℝ) ^ 24 * 12 ≤ (2 : ℝ) ^ 24 * (12 + Real.log (1 / oscRhoStar h)) := by
      nlinarith
    have h2 : (2 : ℝ) ^ 24 * (12 + Real.log (1 / oscRhoStar h)) ≤
        (2 : ℝ) ^ 24 * (12 + Real.log (1 / oscRhoStar h)) / h := by
      rw [le_div_iff₀ hh0]; nlinarith
    linarith
  have hR_ge : (2 : ℝ) ^ 24 * 12 ≤ R := by
    have := Real.add_one_le_exp (oscLogR h)
    simp only [R, oscR]; linarith
  have hR_pos : 0 < R := by linarith
  have hL_ge : (2 : ℝ) ^ 48 ≤ L := by
    simp only [L]; nlinarith
  have hL_pos : 0 < L := by linarith
  have ha_val : a = ((2 : ℝ) ^ 16)⁻¹ := rfl
  have ha_pos : 0 < a := by rw [ha_val]; positivity
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 3.15 := by linarith [Real.pi_lt_d2]
  -- (1) Nonnegativity on |t| < L
  have h1 : ∀ t : ℝ, |t| < L → 0 ≤ harmonicDensity a L t := by
    intro t ht
    unfold harmonicDensity
    have hd1 : 0 < t ^ 2 + a ^ 2 := by positivity
    have hd2 : 0 < L ^ 4 + a ^ 2 * t ^ 2 := by positivity
    have hsub : 1 / (t ^ 2 + a ^ 2) - L ^ 2 / (L ^ 4 + a ^ 2 * t ^ 2) =
        (L ^ 2 - a ^ 2) * (L ^ 2 - t ^ 2) / ((t ^ 2 + a ^ 2) * (L ^ 4 + a ^ 2 * t ^ 2)) := by
      field_simp [ne_of_gt hd1, ne_of_gt hd2]; ring
    rw [hsub]
    have ht2 : t ^ 2 < L ^ 2 := by
      have : |t| ^ 2 < L ^ 2 := sq_lt_sq' (by linarith [abs_nonneg t]) ht
      rwa [sq_abs] at this
    have haL : a ^ 2 < L ^ 2 := by rw [ha_val]; nlinarith
    have hnum_nn : 0 ≤ (L ^ 2 - a ^ 2) * (L ^ 2 - t ^ 2) := by nlinarith
    have hden_pos : 0 < (t ^ 2 + a ^ 2) * (L ^ 4 + a ^ 2 * t ^ 2) := by positivity
    exact mul_nonneg (div_nonneg ha_pos.le Real.pi_pos.le) (div_nonneg hnum_nn hden_pos.le)
  -- (2) 2 x H_hm(x^2) ≤ 1 / √a
  have h2 : ∀ x : ℝ, 0 < x → x < R → 2 * x * harmonicDensity a L (x ^ 2) ≤ (Real.sqrt a)⁻¹ := by
    intro x hx0 _hxR
    have hdrop : harmonicDensity a L (x ^ 2) ≤ (a / Real.pi) * (1 / ((x ^ 2) ^ 2 + a ^ 2)) := by
      unfold harmonicDensity
      have hsub_nn : 0 ≤ L ^ 2 / (L ^ 4 + a ^ 2 * (x ^ 2) ^ 2) := by positivity
      have hcoef_nn : 0 ≤ a / Real.pi := by positivity
      nlinarith
    have h1_le : 2 * x * harmonicDensity a L (x ^ 2) ≤
        2 * x * a / (Real.pi * (x ^ 4 + a ^ 2)) := by
      have : 2 * x * ((a / Real.pi) * (1 / ((x ^ 2) ^ 2 + a ^ 2))) =
          2 * x * a / (Real.pi * (x ^ 4 + a ^ 2)) := by
        field_simp [ne_of_gt Real.pi_pos, show x ^ 4 + a ^ 2 ≠ 0 by positivity]
      rw [← this]
      exact mul_le_mul_of_nonneg_left hdrop (by positivity)
    refine h1_le.trans ?_
    have hsqa_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
    have hden_pos : 0 < Real.pi * (x ^ 4 + a ^ 2) := by positivity
    rw [inv_eq_one_div, div_le_div_iff₀ hden_pos hsqa_pos, one_mul]
    set u : ℝ := x / Real.sqrt a
    have hu_pos : 0 < u := div_pos hx0 hsqa_pos
    have hx_eq : x = u * Real.sqrt a := (div_mul_cancel₀ x (ne_of_gt hsqa_pos)).symm
    have ha_sq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha_pos.le
    have h3u : 2 * u ≤ 3 * (u ^ 4 + 1) := by
      by_cases hule : u ≤ 1
      · nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]
      · nlinarith [sq_nonneg (u - 1), sq_nonneg (u ^ 2 - 1)]
    have hpiu : 2 * u ≤ Real.pi * (u ^ 4 + 1) := by
      have : 0 ≤ u ^ 4 + 1 := by positivity
      nlinarith
    have hmul : 2 * u * a ^ 2 ≤ Real.pi * (u ^ 4 + 1) * a ^ 2 :=
      mul_le_mul_of_nonneg_right hpiu (by positivity)
    have hlhs : 2 * x * a * Real.sqrt a = 2 * u * a ^ 2 := by
      rw [hx_eq]
      calc 2 * (u * Real.sqrt a) * a * Real.sqrt a = 2 * u * a * (Real.sqrt a ^ 2) := by ring
      _ = 2 * u * a ^ 2 := by rw [ha_sq]; ring
    have hrhs : Real.pi * (x ^ 4 + a ^ 2) = Real.pi * (u ^ 4 + 1) * a ^ 2 := by
      rw [hx_eq, mul_pow]
      have : Real.sqrt a ^ 4 = a ^ 2 := by
        calc Real.sqrt a ^ 4 = (Real.sqrt a ^ 2) ^ 2 := by ring
        _ = a ^ 2 := by rw [ha_sq]
      rw [this]; ring
    linarith
  -- (3) Lower bound H_hm(t) ≥ a / (4 π t^2) on 1 ≤ t ≤ L / 2
  have h3 : ∀ t : ℝ, 1 ≤ t → t ≤ L / 2 → harmonicDensity a L t ≥ a / (4 * Real.pi * t ^ 2) := by
    intro t ht1 htL
    unfold harmonicDensity
    have ht_pos : 0 < t := by linarith
    have ha_le1 : a ≤ 1 := by rw [ha_val]; norm_num
    have hterm1 : 1 / (2 * t ^ 2) ≤ 1 / (t ^ 2 + a ^ 2) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have hterm2 : L ^ 2 / (L ^ 4 + a ^ 2 * t ^ 2) ≤ 1 / (4 * t ^ 2) := by
      have h1 : L ^ 2 / (L ^ 4 + a ^ 2 * t ^ 2) ≤ L ^ 2 / L ^ 4 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      have h2 : L ^ 2 / L ^ 4 = 1 / L ^ 2 := by field_simp [ne_of_gt hL_pos]
      have h3' : 1 / L ^ 2 ≤ 1 / (4 * t ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      linarith
    have hdiff : 1 / (4 * t ^ 2) ≤ 1 / (t ^ 2 + a ^ 2) - L ^ 2 / (L ^ 4 + a ^ 2 * t ^ 2) := by
      have : 1 / (2 * t ^ 2) - 1 / (4 * t ^ 2) = 1 / (4 * t ^ 2) := by
        field_simp [ne_of_gt ht_pos]; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : (0 : ℝ) ≤ a / Real.pi)
    have hsimp : a / Real.pi * (1 / (4 * t ^ 2)) = a / (4 * Real.pi * t ^ 2) := by ring
    linarith
  -- (4) 2 a / π < 1
  have h4 : 2 * a / Real.pi < 1 := by
    rw [div_lt_one Real.pi_pos, ha_val]; linarith
  -- (5) (1/2) log(1 + 1/√a) < 3
  have h5 : (1 / 2 : ℝ) * Real.log (1 + (Real.sqrt a)⁻¹) < 3 := by
    rw [show a = oscAStar from rfl, sqrt_oscAStar]
    have h257 : (1 : ℝ) + ((256 : ℝ)⁻¹)⁻¹ = 257 := by norm_num
    rw [h257]
    have he6 : (257 : ℝ) < Real.exp 6 := by
      have he1 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow : (2.71 : ℝ) ^ 6 < (Real.exp 1) ^ 6 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow ⊢
      linarith
    have hlog257 : Real.log 257 < 6 := by
      rw [← Real.log_exp 6]
      exact Real.log_lt_log (by norm_num) he6
    linarith
  -- (6) Contradiction inequality < -log 64
  have h6 : 1 + Real.log (1 / oscRhoStar h) + 3 -
      (a * oscDelta0 h / (4 * Real.pi)) * Real.log (L / 2) < -Real.log 64 := by
    have hlogL2 : oscLogR h ≤ Real.log (L / 2) := by
      simp only [L, R, oscR]
      rw [Real.log_div (by positivity) (by norm_num), Real.log_pow, Real.log_exp]
      have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      push_cast; linarith
    have hcoef_pos : 0 < a * oscDelta0 h / (4 * Real.pi) := by
      unfold oscDelta0; positivity
    have hprod_ge : (a * oscDelta0 h / (4 * Real.pi)) * oscLogR h ≤
        (a * oscDelta0 h / (4 * Real.pi)) * Real.log (L / 2) :=
      mul_le_mul_of_nonneg_left hlogL2 hcoef_pos.le
    have hprod_simp : (a * oscDelta0 h / (4 * Real.pi)) * oscLogR h =
        (8 / Real.pi) * (12 + Real.log (1 / oscRhoStar h)) := by
      unfold oscDelta0 oscLogR
      rw [ha_val]
      have hhne : h ≠ 0 := ne_of_gt hh0
      have hpine : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      field_simp [hhne, hpine]
      ring
    have h8pi : (2 : ℝ) < 8 / Real.pi := by
      rw [lt_div_iff₀ Real.pi_pos]; linarith
    have hprod_gt : 2 * (12 + Real.log (1 / oscRhoStar h)) <
        (8 / Real.pi) * (12 + Real.log (1 / oscRhoStar h)) := by
      nlinarith
    have hlog64 : Real.log 64 < 6 := by
      have h64 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
      rw [h64, Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    linarith
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private lemma c04_part5 (a_u q : ℝ) (_ha : 0 < a_u) :
    -Real.log (softPredPlus a_u q) ≤
      Real.exp (-a_u * q ^ 2) + if q < 0 then 1 + a_u * q ^ 2 else 0 := by
  unfold softPredPlus
  rw [Real.log_inv, neg_neg]
  by_cases hq : q < 0
  · simp only [hq, ↓reduceIte, abs_of_neg hq]
    have harg : -a_u * q * -q = a_u * q ^ 2 := by ring
    rw [harg]
    have hfac : 1 + Real.exp (a_u * q ^ 2) =
        Real.exp (a_u * q ^ 2) * (1 + Real.exp (-a_u * q ^ 2)) := by
      rw [mul_add, mul_one, ← Real.exp_add]
      have : a_u * q ^ 2 + -a_u * q ^ 2 = 0 := by ring
      rw [this, Real.exp_zero]; ring
    rw [hfac, Real.log_mul (ne_of_gt (Real.exp_pos _)) (by positivity), Real.log_exp]
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp (-a_u * q ^ 2))
    linarith
  · simp only [hq, ↓reduceIte, add_zero, abs_of_nonneg (not_lt.mp hq)]
    have harg : -a_u * q * q = -a_u * q ^ 2 := by ring
    rw [harg]
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp (-a_u * q ^ 2))
    linarith

private lemma c04_part6 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Real.log 2 - binEntNat ((1 + r) / 2) ≥ r ^ 2 / 2 := by
  by_cases hreq : r = 1
  · subst hreq
    have h1 : binEntNat ((1 + 1 : ℝ) / 2) = 0 := by
      unfold binEntNat; norm_num
    rw [h1, sub_zero]
    linarith [Real.log_two_gt_d9]
  · have hr_lt : r < 1 := lt_of_le_of_ne hr1 hreq
    -- Step 1: prove f'(x) = (1/2) * (log(1+x) - log(1-x)) - x ≥ 0 on [0, 1)
    let f' : ℝ → ℝ := fun x => (1 / 2 : ℝ) * (Real.log (1 + x) - Real.log (1 - x)) - x
    have hf'_deriv : ∀ x ∈ Set.Ico (0 : ℝ) 1,
        HasDerivAt f' (x ^ 2 / (1 - x ^ 2)) x := by
      intro x hx
      have h1 : HasDerivAt (fun t => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
      have h2 : HasDerivAt (fun t => 1 - t) (-1) x := by
        have := (hasDerivAt_id x).const_sub (1 : ℝ)
        simpa using this
      have hl1 : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + x)) x := by
        simpa using h1.log (by linarith [hx.1])
      have hl2 : HasDerivAt (fun t => Real.log (1 - t)) (-1 / (1 - x)) x := by
        simpa using h2.log (by linarith [hx.2])
      have hcomb : HasDerivAt (fun t => (1 / 2 : ℝ) * (Real.log (1 + t) - Real.log (1 - t)) - t)
          ((1 / 2 : ℝ) * (1 / (1 + x) - -1 / (1 - x)) - 1) x :=
        ((hl1.sub hl2).const_mul (1 / 2 : ℝ)).sub (hasDerivAt_id x)
      have hval : (1 / 2 : ℝ) * (1 / (1 + x) - -1 / (1 - x)) - 1 = x ^ 2 / (1 - x ^ 2) := by
        have h1ne : 1 + x ≠ 0 := by linarith [hx.1]
        have h2ne : 1 - x ≠ 0 := by linarith [hx.2]
        have hsqne : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
        field_simp [h1ne, h2ne, hsqne]
        ring
      exact hval ▸ hcomb
    have hf'_mono : MonotoneOn f' (Set.Ico (0 : ℝ) 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      · exact fun x hx => (hf'_deriv x hx).continuousAt.continuousWithinAt
      · intro x hx
        exact (hf'_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        rw [(hf'_deriv x hx').deriv]
        have : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
        positivity
    have hf'_nn : ∀ x ∈ Set.Ico (0 : ℝ) 1, 0 ≤ f' x := by
      intro x hx
      have h0 : f' 0 = 0 := by simp [f']
      rw [← h0]
      exact hf'_mono ⟨le_rfl, by norm_num⟩ hx hx.1
    -- Step 2: prove g(x) = log 2 + ((1+x)/2) log((1+x)/2) + ((1-x)/2) log((1-x)/2) - x^2/2 ≥ 0
    let g : ℝ → ℝ := fun x =>
      Real.log 2 + ((1 + x) / 2) * Real.log ((1 + x) / 2) +
        ((1 - x) / 2) * Real.log ((1 - x) / 2) - x ^ 2 / 2
    have hg_deriv : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (f' x) x := by
      intro x hx
      have hp_pos : (1 + x) / 2 ≠ 0 := by linarith [hx.1]
      have hm_pos : (1 - x) / 2 ≠ 0 := by linarith [hx.2]
      have h1 : HasDerivAt (fun t => (1 + t) / 2) (1 / 2) x := by
        simpa using ((hasDerivAt_id x).const_add 1).div_const 2
      have h2 : HasDerivAt (fun t => (1 - t) / 2) (-1 / 2) x := by
        have := ((hasDerivAt_id x).const_sub (1 : ℝ)).div_const 2
        simpa using this
      have hd1 : HasDerivAt (fun t => ((1 + t) / 2) * Real.log ((1 + t) / 2))
          ((1 / 2) * Real.log ((1 + x) / 2) + (1 / 2)) x := by
        have hmul : HasDerivAt (fun t => ((1 + t) / 2) * Real.log ((1 + t) / 2))
            ((1 / 2) * Real.log ((1 + x) / 2) + (1 + x) / 2 * (1 / 2 / ((1 + x) / 2))) x :=
          h1.mul (h1.log hp_pos)
        have hval : (1 / 2 : ℝ) * Real.log ((1 + x) / 2) + (1 + x) / 2 * (1 / 2 / ((1 + x) / 2)) =
            (1 / 2) * Real.log ((1 + x) / 2) + (1 / 2) := by
          have h1x : 1 + x ≠ 0 := by linarith [hx.1]
          field_simp [hp_pos, h1x]
        exact hval ▸ hmul
      have hd2 : HasDerivAt (fun t => ((1 - t) / 2) * Real.log ((1 - t) / 2))
          ((-1 / 2) * Real.log ((1 - x) / 2) - (1 / 2)) x := by
        have hmul : HasDerivAt (fun t => ((1 - t) / 2) * Real.log ((1 - t) / 2))
            ((-1 / 2) * Real.log ((1 - x) / 2) + (1 - x) / 2 * (-1 / 2 / ((1 - x) / 2))) x :=
          h2.mul (h2.log hm_pos)
        have hval : (-1 / 2 : ℝ) * Real.log ((1 - x) / 2) + (1 - x) / 2 * (-1 / 2 / ((1 - x) / 2)) =
            (-1 / 2) * Real.log ((1 - x) / 2) - (1 / 2) := by
          have h1mx : 1 - x ≠ 0 := by linarith [hx.2]
          field_simp [hm_pos, h1mx]; ring
        exact hval ▸ hmul
      have hd3 : HasDerivAt (fun t => t ^ 2 / 2) x x := by
        have := ((hasDerivAt_pow 2 x).div_const 2)
        convert this using 1; ring
      have htot := (((hasDerivAt_const x (Real.log 2)).add hd1).add hd2).sub hd3
      convert htot using 1
      simp only [f']
      rw [Real.log_div (by linarith [hx.1]) (by norm_num),
        Real.log_div (by linarith [hx.2]) (by norm_num)]
      ring
    have hg_mono : MonotoneOn g (Set.Ico (0 : ℝ) 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      · exact fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
      · intro x hx
        exact (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        rw [(hg_deriv x hx').deriv]
        exact hf'_nn x hx'
    have hg0 : g 0 = 0 := by
      simp only [g, add_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div,
        one_div, Real.log_inv]
      ring
    have hgr : 0 ≤ g r := by
      rw [← hg0]
      exact hg_mono ⟨le_rfl, by norm_num⟩ ⟨hr0, hr_lt⟩ hr0
    have hbin : binEntNat ((1 + r) / 2) =
        -((1 + r) / 2) * Real.log ((1 + r) / 2) - ((1 - r) / 2) * Real.log ((1 - r) / 2) := by
      unfold binEntNat
      have hcond : 0 < (1 + r) / 2 ∧ (1 + r) / 2 < 1 := ⟨by linarith, by linarith⟩
      simp only [hcond, and_self, ↓reduceIte]
      have : 1 - (1 + r) / 2 = (1 - r) / 2 := by ring
      rw [this]
    simp only [g] at hgr
    linarith

private lemma c04_part7 (h τ y : ℝ) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hτ0 : 0 < τ) (hcone : |1 - τ| ≤ y) (hy : y ≤ (1 - h) * τ) :
    let V := probeV τ y h
    0 < 4 * τ * oscAlpha0 h - y ∧ 0 < V ∧
    probeAlpha τ y V = oscAlpha0 h ∧
    0 ≤ probeLambda τ y V ∧ probeLambda τ y V ≤ 1 / 4 ∧
    τ ≤ 1 / h ∧ τ * V ≤ 2 / h ∧ probeCV τ y V ≥ h / 5 := by
  intro V
  have hden_ge : h * τ / 2 ≤ 4 * τ * oscAlpha0 h - y := by
    unfold oscAlpha0; nlinarith
  have hden_pos : 0 < 4 * τ * oscAlpha0 h - y := by nlinarith [mul_pos hh0 hτ0]
  have hV_pos : 0 < V := by unfold V probeV; exact inv_pos.mpr hden_pos
  have hα : probeAlpha τ y V = oscAlpha0 h := by
    unfold probeAlpha V probeV
    rw [inv_inv]
    field_simp [ne_of_gt hτ0]
    ring
  have hy_nn : 0 ≤ y := le_trans (abs_nonneg _) hcone
  have hVy_pos : 0 < V + y := by linarith
  have hlam_nn : 0 ≤ probeLambda τ y V := by
    unfold probeLambda probeAlpha
    have hnum : τ ^ 2 ≤ (y + V⁻¹) * (V + y) := by
      have hid : (y + V⁻¹) * (V + y) = (1 + y) ^ 2 + y * (V - 1) ^ 2 / V := by
        field_simp [ne_of_gt hV_pos]; ring
      rw [hid]
      have hτle : τ ≤ 1 + y := by
        have := (abs_le.mp hcone).1
        linarith
      have hsq : τ ^ 2 ≤ (1 + y) ^ 2 := sq_le_sq' (by linarith) hτle
      have hrem : 0 ≤ y * (V - 1) ^ 2 / V := by positivity
      linarith
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hlam_le : probeLambda τ y V ≤ 1 / 4 := by
    unfold probeLambda
    rw [hα]
    unfold oscAlpha0
    have hterm : 0 < τ / (4 * (V + y)) := by positivity
    linarith
  have hτ_le : τ ≤ 1 / h := by
    have h1m : -y ≤ 1 - τ := (abs_le.mp hcone).1
    rw [le_div_iff₀ hh0]
    nlinarith
  have hτV_le : τ * V ≤ 2 / h := by
    unfold V probeV
    rw [← div_eq_mul_inv, div_le_div_iff₀ hden_pos hh0]
    nlinarith
  have hcV_ge : probeCV τ y V ≥ h / 5 := by
    unfold probeCV
    rw [ge_iff_le, inv_eq_one_div, div_le_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr (by positivity)),
      one_mul]
    have hτy : τ * y ≤ (1 - h) / h ^ 2 := by
      have h1 : τ * y ≤ (1 - h) * τ ^ 2 := by nlinarith
      have h2 : τ ^ 2 ≤ (1 / h) ^ 2 := sq_le_sq' (by linarith [div_pos one_pos hh0]) hτ_le
      have h3 : (1 - h) * τ ^ 2 ≤ (1 - h) * (1 / h) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      have h4 : (1 - h) * (1 / h) ^ 2 = (1 - h) / h ^ 2 := by ring
      linarith
    have hsum : τ * (V + y) ≤ 2 / h ^ 2 := by
      have h2h : 2 / h = 2 * h / h ^ 2 := by field_simp [ne_of_gt hh0]
      have : τ * V + τ * y ≤ 2 * h / h ^ 2 + (1 - h) / h ^ 2 := by linarith
      have hcomb : 2 * h / h ^ 2 + (1 - h) / h ^ 2 = (1 + h) / h ^ 2 := by ring
      have h1h : (1 + h) / h ^ 2 ≤ 2 / h ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hprod : 2 * Real.pi * τ * (V + y) ≤ 25 / h ^ 2 := by
      have hpi : Real.pi < 3.15 := by linarith [Real.pi_lt_d2]
      have h1 : 2 * Real.pi * (τ * (V + y)) ≤ 2 * Real.pi * (2 / h ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      have h2 : 2 * Real.pi * (2 / h ^ 2) = 4 * Real.pi / h ^ 2 := by ring
      have h3 : 4 * Real.pi / h ^ 2 ≤ 25 / h ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hsqrt : Real.sqrt (2 * Real.pi * τ * (V + y)) ≤ 5 / h := by
      calc
        Real.sqrt (2 * Real.pi * τ * (V + y)) ≤ Real.sqrt (25 / h ^ 2) :=
          Real.sqrt_le_sqrt hprod
        _ = 5 / h := by
          rw [show (25 : ℝ) / h ^ 2 = (5 / h) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have := mul_le_mul_of_nonneg_left hsqrt hh0.le
    rw [mul_div_cancel₀ _ (ne_of_gt hh0)] at this
    linarith
  exact ⟨hden_pos, hV_pos, hα, hlam_nn, hlam_le, hτ_le, hτV_le, hcV_ge⟩

private lemma winterShiftNat_le_four_sqrt (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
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

private lemma c04_part8 (h : ℝ) (hh0 : 0 < h) (hh1 : h ≤ 1) :
    (h / 5) * ((9 : ℝ) / 10) ^ 2 * (((9 : ℝ) / 10) ^ 2 / 2) -
      2 * (oscRhoStar h) ^ 2 / h ≥ h / 20 ∧
    winterShiftNat (3 * Real.exp (-13 * oscB h)) < (h / 40) * Real.exp (-oscB h / 2) := by
  refine ⟨?_, ?_⟩
  · unfold oscRhoStar
    have hsimp : 2 * (h / 1000) ^ 2 / h = h / 500000 := by
      field_simp [ne_of_gt hh0]; norm_num
    rw [hsimp]
    linarith
  · set B := oscB h
    have hρ_pos : 0 < oscRhoStar h := by unfold oscRhoStar; positivity
    have hlog_ρ_nn : 0 ≤ Real.log (1 / oscRhoStar h) := by
      apply Real.log_nonneg
      unfold oscRhoStar
      rw [le_div_iff₀ (by positivity)]; linarith
    have hlogR_gt : 1000 + Real.log (1 / h) < oscLogR h := by
      unfold oscLogR oscRhoStar
      have h1 : 1 / (h / 1000) = 1000 * (1 / h) := by field_simp [ne_of_gt hh0]
      rw [h1, Real.log_mul (by norm_num) (by positivity)]
      have hlog1000 : 0 ≤ Real.log 1000 := Real.log_nonneg (by norm_num)
      have hlog1h : 0 ≤ Real.log (1 / h) := Real.log_nonneg (by rw [le_div_iff₀ hh0]; linarith)
      have hdiv_ge : (2 : ℝ) ^ 24 * (12 + (Real.log 1000 + Real.log (1 / h))) ≤
          (2 : ℝ) ^ 24 * (12 + (Real.log 1000 + Real.log (1 / h))) / h := by
        rw [le_div_iff₀ hh0]; nlinarith
      nlinarith
    have hR_gt : 1000 / h < oscR h := by
      unfold oscR
      have h1 : 1000 / h < Real.exp (1000 + Real.log (1 / h)) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
        have he1000 : (1000 : ℝ) < Real.exp 1000 := by
          have := Real.add_one_le_exp (1000 : ℝ); linarith
        have : 1000 * (1 / h) < Real.exp 1000 * (1 / h) :=
          mul_lt_mul_of_pos_right he1000 (by positivity)
        linarith [show (1000 : ℝ) / h = 1000 * (1 / h) by ring]
      exact lt_trans h1 (Real.exp_lt_exp.mpr hlogR_gt)
    have hB_gt : 1000 < B := by
      simp only [B, oscB]
      have : (1000 : ℝ) < oscR h := by
        have : (1000 : ℝ) ≤ 1000 / h := by rw [le_div_iff₀ hh0]; linarith
        linarith
      nlinarith
    have h1h_lt_B : 1 / h < B := by
      simp only [B, oscB]
      have : 1 / h < oscR h := by
        have : 1 / h < 1000 / h := by
          apply div_lt_div_of_pos_right (by norm_num) hh0
        linarith
      nlinarith [show (0 : ℝ) < 1 / h by positivity]
    set ε := 3 * Real.exp (-13 * B)
    have hε_pos : 0 < ε := by positivity
    have hε_le1 : ε ≤ 1 := by
      simp only [ε]
      have h13B : (3 : ℝ) ≤ Real.exp (13 * B) := by
        have := Real.add_one_le_exp (13 * B); linarith
      have : 3 * Real.exp (-13 * B) = 3 / Real.exp (13 * B) := by
        rw [show -13 * B = -(13 * B) by ring, Real.exp_neg, div_eq_mul_inv]
      rw [this, div_le_one (Real.exp_pos _)]
      exact h13B
    have hw := winterShiftNat_le_four_sqrt ε hε_pos hε_le1
    have hsq_le : 4 * Real.sqrt ε ≤ 8 * Real.exp (-6 * B) := by
      have hsq3 : Real.sqrt 3 ≤ 2 := by
        calc Real.sqrt 3 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
        _ = 2 := by norm_num
      have hsqe : Real.sqrt (Real.exp (-13 * B)) = Real.exp (-13 * B / 2) := by
        rw [← Real.exp_half]
      have hmon : Real.exp (-13 * B / 2) ≤ Real.exp (-6 * B) :=
        Real.exp_le_exp.mpr (by linarith)
      simp only [ε]
      rw [Real.sqrt_mul (by norm_num), hsqe]
      nlinarith [Real.exp_pos (-13 * B / 2)]
    have hfinal : 8 * Real.exp (-6 * B) < (h / 40) * Real.exp (-B / 2) := by
      have hexp_ratio : 320 * B < Real.exp (11 * B / 2) := by
        have h1 : 1 + 11 * B / 2 + (11 * B / 2) ^ 2 / 2 ≤ Real.exp (11 * B / 2) := by
          have := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ 11 * B / 2) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        nlinarith
      have h320h : 320 / h < Real.exp (11 * B / 2) := by
        have : 320 / h = 320 * (1 / h) := by ring
        linarith
      have hmul : 320 < h * Real.exp (11 * B / 2) := by
        have := (div_lt_iff₀ hh0).mp h320h
        linarith
      have hmul2 : 8 * Real.exp (-6 * B) < (h / 40) * Real.exp (11 * B / 2) * Real.exp (-6 * B) := by
        have := mul_lt_mul_of_pos_right (by linarith : (8 : ℝ) < (h / 40) * Real.exp (11 * B / 2))
          (Real.exp_pos (-6 * B))
        exact this
      have hcomb : Real.exp (11 * B / 2) * Real.exp (-6 * B) = Real.exp (-B / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [mul_assoc, hcomb] at hmul2
      exact hmul2
    linarith

theorem c04_uniform_oscillator_harmonic_and_entropy_bounds :
    (∀ τ : ℝ, 0 < τ → Matrix.det (symplecticM τ) = 1) ∧
    (∀ z : ℝ, |z| * Real.exp (-z ^ 2 / 2 + Real.sqrt oscAStar * |z|) ≤ 2) ∧
    ((1 : ℝ) / 32 - 2 * Real.sqrt oscAStar > 1 / 64) ∧
    (∀ h : ℝ, 0 < h → h ≤ 1 →
        let R := oscR h
        let L := R ^ 2
        let a := oscAStar
        (∀ t : ℝ, |t| < L → 0 ≤ harmonicDensity a L t) ∧
        (∀ x : ℝ, 0 < x → x < R → 2 * x * harmonicDensity a L (x ^ 2) ≤ (Real.sqrt a)⁻¹) ∧
        (∀ t : ℝ, 1 ≤ t → t ≤ L / 2 → harmonicDensity a L t ≥ a / (4 * Real.pi * t ^ 2)) ∧
        2 * a / Real.pi < 1 ∧
        (1 / 2 : ℝ) * Real.log (1 + (Real.sqrt a)⁻¹) < 3 ∧
        1 + Real.log (1 / oscRhoStar h) + 3 -
          (a * oscDelta0 h / (4 * Real.pi)) * Real.log (L / 2) < -Real.log 64) ∧
    (∀ a_u q : ℝ, 0 < a_u →
        -Real.log (softPredPlus a_u q) ≤
          Real.exp (-a_u * q ^ 2) + if q < 0 then 1 + a_u * q ^ 2 else 0) ∧
    (∀ r : ℝ, 0 ≤ r → r ≤ 1 → Real.log 2 - binEntNat ((1 + r) / 2) ≥ r ^ 2 / 2) ∧
    (∀ h τ y : ℝ, 0 < h → h ≤ 1 → 0 < τ → |1 - τ| ≤ y → y ≤ (1 - h) * τ →
        let V := probeV τ y h
        0 < 4 * τ * oscAlpha0 h - y ∧ 0 < V ∧
        probeAlpha τ y V = oscAlpha0 h ∧
        0 ≤ probeLambda τ y V ∧ probeLambda τ y V ≤ 1 / 4 ∧
        τ ≤ 1 / h ∧ τ * V ≤ 2 / h ∧ probeCV τ y V ≥ h / 5) ∧
    (∀ h : ℝ, 0 < h → h ≤ 1 →
        (h / 5) * ((9 : ℝ) / 10) ^ 2 * (((9 : ℝ) / 10) ^ 2 / 2) -
          2 * (oscRhoStar h) ^ 2 / h ≥ h / 20 ∧
        winterShiftNat (3 * Real.exp (-13 * oscB h)) < (h / 40) * Real.exp (-oscB h / 2)) :=
  ⟨c04_part1, c04_part2, c04_part3, c04_part4, c04_part5, c04_part6, c04_part7, c04_part8⟩

end CHSHDistillation
