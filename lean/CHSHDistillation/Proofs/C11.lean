-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CHSHDistillation.Proofs.C01
public import CHSHDistillation.Proofs.C02
public import CHSHDistillation.Proofs.C06
public import CHSHDistillation.Proofs.C07
public import CHSHDistillation.Proofs.C08
public import CHSHDistillation.Proofs.C09
public import CHSHDistillation.Proofs.C10
public import CHSHDistillation.Proofs.GapPlacement
public import CHSHDistillation.Core.SynthesisInterfaces
import Mathlib.Tactic

/-!
# Proof of C11: Component Synthesis, Scalar Adaptive Implications, Continuum Witness
# Deduction, and Placement Inside the Prior Weak-Violation Gap `(2, S_*)`
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace CHSHDistillation

theorem c11_headline_theorems_synthesis :
    (∀ δ : ℝ, 0 < δ → δ ≤ 2 * Real.sqrt 2 - 2 →
        1 - (pathContrast (compressionL δ)) ^ 2 ≤ δ / 16 ∧
        (pathContrast (compressionL δ)) ^ 2 * (2 + δ) ≥ 2 + 3 * δ / 4 ∧
        (∀ c : ℝ, 0 ≤ c → c ^ 2 * (2 + δ) > 2 → 1 - c < δ / 4)) ∧
    (sMem 1 = 1 + Real.sqrt 2 ∧
      (∀ k : ℕ, 1 ≤ k → sMem k < 2 * Real.sqrt 2) ∧
      vecInner (bellVec 0) (chshOp pauliZ pauliX idealB0 idealB1 *ᵥ bellVec 0) =
        ((2 * Real.sqrt 2 : ℝ) : ℂ) ∧
      Filter.Tendsto (fun N : ℕ => (Nat.ceil (Real.logb 2 (N : ℝ)) : ℝ) / (N : ℝ))
        Filter.atTop (nhds 0)) ∧
    (∀ (n D : ℕ) (δ b_γ : ℝ)
        (B : AdaptiveProtocolBundle n D (δ / 4) (δ / 4) (Real.exp (-b_γ * (n : ℝ)))),
        1 ≤ n → 1 ≤ D → 0 < δ → 0 < b_γ →
        B.p_acc * (1 - B.F_acc) ≤ thm11ErrorBound n D δ b_γ ∧
        (0 < B.p_acc →
          2 * B.p_acc * Real.sqrt (1 - B.F_acc) ≤
            2 * Real.sqrt (B.p_acc * thm11ErrorBound n D δ b_γ))) ∧
    (∀ (n : ℕ)
        (B : AdaptiveProtocolBundle n 201 ((1 : ℝ) / 1000) ((1 : ℝ) / 1000)
          (outerCodeErrorE n (2 * 10 ^ 44) 201 ((9 : ℝ) / 10000)
            (1 + Real.log (2 * ((8 * (201 : ℝ) ^ 2) ^ (2 * 10 ^ 44)))))),
        10 ^ 160 ≤ n →
        B.p_acc * (1 - B.F_acc) ≤ Real.exp (-(n : ℝ) / (10 : ℝ) ^ 146)) ∧
    (∀ cert : GridCoherentInfoCertificate,
        (∀ S η r : ℝ, S ≥ Real.sqrt (24 / 5) → |1 - η| ≤ r → r ≤ 8 / S ^ 2 - 1 →
          cert.Ic01 η r > (1 : ℝ) / 500) ∧
        (∀ S η r : ℝ, S ≥ Real.sqrt (200 / 43) → |1 - η| ≤ r → r ≤ 8 / S ^ 2 - 1 →
          cert.Ic516 η r > (1 : ℝ) / 1000)) ∧
    (2 < Real.sqrt (200 / 43) ∧ Real.sqrt (200 / 43) < Real.sqrt (24 / 5) ∧
      Real.sqrt (24 / 5) < (220 : ℝ) / 100 ∧
      ∀ S : ℝ, 2 < S → S ≤ (220 : ℝ) / 100 →
        2 * binEnt2 ((1 : ℝ) / 2 - S / (4 * Real.sqrt 2)) - 1 > 0) := by
  -- Helper: any AdaptiveProtocolBundle yields B.p_acc * (1 - B.F_acc) ≤ prop71ErrorBound
  have hbundle : ∀ (n D : ℕ) (η₁ η₂ e_comp : ℝ)
      (B : AdaptiveProtocolBundle n D η₁ η₂ e_comp),
      B.p_acc * (1 - B.F_acc) ≤ prop71ErrorBound n D η₁ η₂ e_comp := by
    intro n D η₁ η₂ e_comp B
    have hc6 := c06_compound_and_adaptive_martingale_engine
    have hcb1 : 0 < centralBinomProb (2 * n) := by
      have := hc6.2.2.2.2.1 (2 * n)
      have hpos : (0 : ℝ) < 1 / (2 * ((2 * n : ℕ) : ℝ) + 1) := by positivity
      linarith
    have hcb2 : 0 < centralBinomProb n := by
      have := hc6.2.2.2.2.1 n
      have hpos : (0 : ℝ) < 1 / (2 * (n : ℝ) + 1) := by positivity
      linarith
    have hcb_prod_pos : 0 < centralBinomProb (2 * n) * centralBinomProb n :=
      mul_pos hcb1 hcb2
    have hbal_inv : (centralBinomProb (2 * n) * centralBinomProb n)⁻¹ ≤
        (4 * (n : ℝ) + 1) ^ 2 :=
      (hc6.2.2.2.2.2.1 n).1.trans (hc6.2.2.2.2.2.1 n).2
    have hmismatch : B.p_mismatch ≤
        ((4 * (n : ℝ) + 1) ^ 2) * Real.exp (-(n : ℝ) * η₁ ^ 2 / 128) := by
      have h1 : B.p_mismatch ≤ B.p_unbal_mismatch * (centralBinomProb (2 * n) * centralBinomProb n)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hcb_prod_pos]
        exact B.h_balance
      have h2 : B.p_unbal_mismatch * (centralBinomProb (2 * n) * centralBinomProb n)⁻¹ ≤
          Real.exp (-(n : ℝ) * η₁ ^ 2 / 128) * (4 * (n : ℝ) + 1) ^ 2 :=
        mul_le_mul B.h_azuma hbal_inv (inv_nonneg.mpr hcb_prod_pos.le) (Real.exp_pos _).le
      linarith
    have hmock : B.p_mock_fail ≤
        (Nat.choose (2 * n + D ^ 4 - 1) (2 * n) : ℝ) *
          (Real.exp (-(n : ℝ) * η₂ ^ 2 / 32) + e_comp) :=
      B.h_ckr.trans (mul_le_mul_of_nonneg_left B.h_iid_dichotomy (Nat.cast_nonneg _))
    unfold prop71ErrorBound
    linarith [B.h_union]
  refine ⟨?_, ?_, ?_, ?_, ?_, gap_placement_inside_afb19⟩
  -- Part 1: Unconditional compression-contrast component
  · intro δ hδ0 hδ_le
    have hsq2 : Real.sqrt 2 < 2 := by
      calc Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 2 := by norm_num
    have hδ2 : δ ≤ 2 := by linarith
    have hc1 := c01_path_compression_and_pullback.2.2.2.2 δ hδ0 hδ2
    have hc2 := c02_compression_dimension_and_query_lower_bounds.2.2.2.2.2.2 δ
    exact ⟨hc1.2.1, hc1.2.2, fun c hc0 hgt => hc2 c hδ0 (by linarith) hc0 hgt⟩
  -- Part 2: Unconditional private-memory components
  · refine ⟨c09_private_memory_nogo_reflecting_walk.2.2.2.2.2.1.1,
      fun k hk => (c09_private_memory_nogo_reflecting_walk.2.2.2.2.1 k hk).1,
      c10_sublinear_memory_ideal_chsh_and_schmidt_bound.1.2.2.2.2,
      c10_sublinear_memory_ideal_chsh_and_schmidt_bound.2.2.2.2.2.2.2⟩
  -- Part 3: Scalar Theorem 1.1 implication & subnormalized decoupling
  · intro n D δ b_γ B _hn _hD _hδ _hb
    have h1 := hbundle n D (δ / 4) (δ / 4) (Real.exp (-b_γ * (n : ℝ))) B
    have heq : prop71ErrorBound n D (δ / 4) (δ / 4) (Real.exp (-b_γ * (n : ℝ))) =
        thm11ErrorBound n D δ b_γ := by
      unfold prop71ErrorBound thm11ErrorBound
      congr 2
      · congr 1; ring
      · congr 1; congr 1; ring
    rw [heq] at h1
    have hε_nn : 0 ≤ thm11ErrorBound n D δ b_γ := by
      unfold thm11ErrorBound; positivity
    refine ⟨h1, fun hp => ?_⟩
    exact (c06_compound_and_adaptive_martingale_engine.2.2.2.2.2.2.2.2.1
      B.p_acc B.F_acc (thm11ErrorBound n D δ b_γ) hp B.hF_acc_le_one hε_nn h1).2
  -- Part 4: Scalar Corollary B.2 implication at observed score 2.16
  · intro n B hn
    have h1 := hbundle n 201 ((1 : ℝ) / 1000) ((1 : ℝ) / 1000)
      (outerCodeErrorE n (2 * 10 ^ 44) 201 ((9 : ℝ) / 10000)
        (1 + Real.log (2 * ((8 * (201 : ℝ) ^ 2) ^ (2 * 10 ^ 44))))) B
    have h2 := (c07_explicit_outer_code_and_onset_216.2.2.2.2.2.2 n hn).2.2.2.2.1
    exact h1.trans h2
  -- Part 5: Theorem 1.4 continuum deduction over GridCoherentInfoCertificate
  · intro cert
    refine ⟨?_, ?_⟩
    · intro S η r hS hcone hr
      have hcov := c08_fock_witnesses_degradation_and_radical_cancellation.2.2.1 S η r hS hcone hr
      rcases hcov.2 with ⟨j, hjlo, hjhi, _, hdeg, _⟩
      have hη_pos : 0 < η := by
        have h1 : 1 - η ≤ r := (abs_le.mp hcone).2
        have h2 : r ≤ 2 / 3 := hcov.1
        linarith
      have hηj_pos : 0 < gridEta j := by
        unfold gridEta
        have : (-67 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjlo
        linarith
      have hdp := cert.h_dp01 η r (gridEta j) witness01RGrid hη_pos hηj_pos hcone hdeg
      have hgrid := cert.h_grid01 j hjlo hjhi
      linarith
    · intro S η r hS hcone hr
      have hcov := c08_fock_witnesses_degradation_and_radical_cancellation.2.2.2.1 S η r hS hcone hr
      rcases hcov.2 with ⟨j, hjlo, hjhi, _, hdeg, _⟩
      have hη_pos : 0 < η := by
        have h1 : 1 - η ≤ r := (abs_le.mp hcone).2
        have h2 : r ≤ 18 / 25 := hcov.1
        linarith
      have hηj_pos : 0 < gridEta j := by
        unfold gridEta
        have : (-72 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjlo
        linarith
      have hdp := cert.h_dp516 η r (gridEta j) witness516RGrid hη_pos hηj_pos hcone hdeg
      have hgrid := cert.h_grid516 j hjlo hjhi
      linarith

end CHSHDistillation
