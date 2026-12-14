-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CHSHDistillation.Core.OscillatorTransfer
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Placement of Explicit Fock Witnesses Inside the Prior Weak-Violation Gap `(2, S_*)`

Proves unconditionally that `2 < √(200/43) < √(24/5) < 2.20` and that for every
`S ∈ (2, 2.20]` the Arnon-Friedman–Bancal independent-`X, Z` Bell-diagonal conditional
entropy `2 h₂(1/2 - S / (4 √2)) - 1` is strictly positive.
-/

@[expose] public section

namespace CHSHDistillation

private lemma log_ge_pade (y : ℝ) (hy : 1 ≤ y) :
    2 * (y - 1) / (y + 1) ≤ Real.log y := by
  let g : ℝ → ℝ := fun t => Real.log t - 2 * (t - 1) / (t + 1)
  have hg_deriv : ∀ t ∈ Set.Ici (1 : ℝ),
      HasDerivAt g ((t - 1) ^ 2 / (t * (t + 1) ^ 2)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have ht1_pos : 0 < t + 1 := by linarith
    have hlog : HasDerivAt Real.log (1 / t) t := by
      simpa using Real.hasDerivAt_log (ne_of_gt ht_pos)
    have hnum : HasDerivAt (fun x => 2 * (x - 1)) 2 t := by
      simpa using ((hasDerivAt_id t).sub_const (1 : ℝ)).const_mul (2 : ℝ)
    have hden : HasDerivAt (fun x => x + 1) 1 t := by
      simpa using (hasDerivAt_id t).add_const (1 : ℝ)
    have hdiv := hnum.div hden (ne_of_gt ht1_pos)
    have hsub : HasDerivAt g (1 / t - (2 * (t + 1) - 2 * (t - 1) * 1) / (t + 1) ^ 2) t :=
      hlog.sub hdiv
    have hval : 1 / t - (2 * (t + 1) - 2 * (t - 1) * 1) / (t + 1) ^ 2 =
        (t - 1) ^ 2 / (t * (t + 1) ^ 2) := by
      field_simp [ne_of_gt ht_pos, ne_of_gt ht1_pos]
      ring
    exact hval ▸ hsub
  have hg_mono : MonotoneOn g (Set.Ici (1 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hg_deriv t ht').deriv]
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht'
      positivity
  have hg1 : g 1 = 0 := by simp [g]
  have hgy : 0 ≤ g y := by
    rw [← hg1]
    exact hg_mono le_rfl hy hy
  simp only [g] at hgy
  linarith

private lemma binEntNat_mono_on_half :
    MonotoneOn binEntNat (Set.Ioo (0 : ℝ) (1 / 2)) := by
  let f : ℝ → ℝ := fun x => -x * Real.log x - (1 - x) * Real.log (1 - x)
  have hf_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt f (Real.log ((1 - x) / x)) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have h1mx : 0 < 1 - x := by linarith [hx.2]
    have hd1 : HasDerivAt (fun t => -t * Real.log t) (-Real.log x - 1) x := by
      have hneg : HasDerivAt (fun t => -t) (-1) x := (hasDerivAt_id x).neg
      have hmul : HasDerivAt (fun t => -t * Real.log t)
          (-1 * Real.log x + -x * x⁻¹) x := hneg.mul (Real.hasDerivAt_log (ne_of_gt hx0))
      have hval : -1 * Real.log x + -x * x⁻¹ = -Real.log x - 1 := by
        field_simp [ne_of_gt hx0]; ring
      exact hval ▸ hmul
    have hd2 : HasDerivAt (fun t => (1 - t) * Real.log (1 - t)) (-Real.log (1 - x) - 1) x := by
      have h1m : HasDerivAt (fun t => 1 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      have hmul : HasDerivAt (fun t => (1 - t) * Real.log (1 - t))
          (-1 * Real.log (1 - x) + (1 - x) * (-1 / (1 - x))) x :=
        h1m.mul (h1m.log (ne_of_gt h1mx))
      have hval : -1 * Real.log (1 - x) + (1 - x) * (-1 / (1 - x)) = -Real.log (1 - x) - 1 := by
        field_simp [ne_of_gt h1mx]; ring
      exact hval ▸ hmul
    have hsub := hd1.sub hd2
    have hval : (-Real.log x - 1) - (-Real.log (1 - x) - 1) = Real.log ((1 - x) / x) := by
      rw [Real.log_div (ne_of_gt h1mx) (ne_of_gt hx0)]; ring
    exact hval ▸ hsub
  have hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 (1 / 2))
    · exact fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hf_deriv x hx').deriv]
      apply Real.log_nonneg
      rw [one_le_div hx'.1]
      linarith [hx'.2]
  intro x hx y hy hxy
  have hbin : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), binEntNat t = f t := by
    intro t ht
    unfold binEntNat
    have hcond : 0 < t ∧ t < 1 := ⟨ht.1, by linarith [ht.2]⟩
    simp only [hcond, and_self, ↓reduceIte, f]
  rw [hbin x hx, hbin y hy]
  exact hf_mono hx hy hxy

theorem gap_placement_inside_afb19 :
    2 < Real.sqrt (200 / 43) ∧ Real.sqrt (200 / 43) < Real.sqrt (24 / 5) ∧
    Real.sqrt (24 / 5) < (220 : ℝ) / 100 ∧
    ∀ S : ℝ, 2 < S → S ≤ (220 : ℝ) / 100 →
      2 * binEnt2 ((1 : ℝ) / 2 - S / (4 * Real.sqrt 2)) - 1 > 0 := by
  have h1 : (2 : ℝ) < Real.sqrt (200 / 43) := by
    calc (2 : ℝ) = Real.sqrt 4 := by norm_num
    _ < Real.sqrt (200 / 43) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt (200 / 43) < Real.sqrt (24 / 5) :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3 : Real.sqrt (24 / 5) < (220 : ℝ) / 100 := by
    calc Real.sqrt (24 / 5) < Real.sqrt (((220 : ℝ) / 100) ^ 2) :=
          Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    _ = (220 : ℝ) / 100 := Real.sqrt_sq (by norm_num)
  refine ⟨h1, h2, h3, ?_⟩
  intro S hS_gt hS_le
  set p : ℝ := (1 : ℝ) / 2 - S / (4 * Real.sqrt 2)
  have hsq2_gt : (1414 : ℝ) / 1000 < Real.sqrt 2 := by
    calc (1414 : ℝ) / 1000 = Real.sqrt (((1414 : ℝ) / 1000) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hp_lt : p < 1 / 2 := by
    have : 0 < S / (4 * Real.sqrt 2) := by positivity
    simp only [p]; linarith
  have hp_ge : (111 : ℝ) / 1000 ≤ p := by
    have hdiv : S / (4 * Real.sqrt 2) ≤ ((220 : ℝ) / 100) / (4 * ((1414 : ℝ) / 1000)) := by
      calc S / (4 * Real.sqrt 2)
        ≤ ((220 : ℝ) / 100) / (4 * Real.sqrt 2) :=
          div_le_div_of_nonneg_right hS_le (by positivity)
      _ ≤ ((220 : ℝ) / 100) / (4 * ((1414 : ℝ) / 1000)) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    simp only [p]; linarith
  have hp_pos : 0 < p := by linarith
  have hmono : binEntNat ((111 : ℝ) / 1000) ≤ binEntNat p :=
    binEntNat_mono_on_half ⟨by norm_num, by norm_num⟩ ⟨hp_pos, hp_lt⟩ hp_ge
  -- Lower bound binEntNat (111 / 1000) > (1 / 2) * Real.log 2
  have hbase : Real.log 2 < 2 * binEntNat ((111 : ℝ) / 1000) := by
    have hbin_eq : binEntNat ((111 : ℝ) / 1000) =
        ((111 : ℝ) / 1000) * Real.log (1000 / 111) +
        ((889 : ℝ) / 1000) * Real.log (1000 / 889) := by
      unfold binEntNat
      have hcond : (0 : ℝ) < 111 / 1000 ∧ (111 : ℝ) / 1000 < 1 := by norm_num
      simp only [hcond, and_self, ↓reduceIte]
      have h1m : 1 - (111 : ℝ) / 1000 = 889 / 1000 := by norm_num
      rw [h1m,
        show (1000 : ℝ) / 111 = ((111 : ℝ) / 1000)⁻¹ by norm_num,
        show (1000 : ℝ) / 889 = ((889 : ℝ) / 1000)⁻¹ by norm_num,
        Real.log_inv, Real.log_inv]
      ring
    rw [hbin_eq]
    have hlog9 : 2 * Real.log 2 + 4 / 5 ≤ Real.log (1000 / 111) := by
      have h32 : (2 : ℝ) / 5 ≤ Real.log (3 / 2) := by
        have := log_ge_pade (3 / 2) (by norm_num)
        linarith [show 2 * ((3 : ℝ) / 2 - 1) / ((3 : ℝ) / 2 + 1) = 2 / 5 by norm_num]
      have h3 : Real.log 2 + 2 / 5 ≤ Real.log 3 := by
        have hmul : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
        linarith
      have h9 : 2 * Real.log 3 = Real.log 9 := by
        rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      have h9le : Real.log 9 ≤ Real.log (1000 / 111) :=
        Real.log_le_log (by norm_num) (by norm_num)
      linarith
    have hlog889 : (222 : ℝ) / 1889 ≤ Real.log (1000 / 889) := by
      have := log_ge_pade (1000 / 889) (by norm_num)
      linarith [show 2 * ((1000 : ℝ) / 889 - 1) / ((1000 : ℝ) / 889 + 1) = 222 / 1889 by norm_num]
    have hlog2_lt : Real.log 2 < 693148 / 1000000 := by linarith [Real.log_two_lt_d9]
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold binEnt2
  have hgt : Real.log 2 < 2 * binEntNat p := lt_of_lt_of_le hbase (by linarith)
  have hdiv : 1 < 2 * (binEntNat p / Real.log 2) := by
    rw [show 2 * (binEntNat p / Real.log 2) = (2 * binEntNat p) / Real.log 2 by ring,
      one_lt_div hlog2_pos]
    exact hgt
  linarith

end CHSHDistillation
