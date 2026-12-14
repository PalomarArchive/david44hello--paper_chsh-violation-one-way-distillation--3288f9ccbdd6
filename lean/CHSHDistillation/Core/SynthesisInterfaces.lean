-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CHSHDistillation.Core.FockWitnesses
public import CHSHDistillation.Core.AdaptiveAndNoGo

/-!
# Operational Interfaces for Conditional Headline Synthesis (`c11`)

Defines the two clean, non-circular operational interfaces used in `c11`:
1. `AdaptiveProtocolBundle` — packages the event-level inputs of the hidden-mock
   martingale + CKR postselection + compound code reduction (Theorem 1.1 / Prop. 7.1 /
   Corollary B.2), without assuming the final combined or asymptotic error bounds.
2. `GridCoherentInfoCertificate` — packages receiver data processing together with
   the external `280`-point finite-grid coherent-information floors (`> 1/500` on the
   `135`-point `{0, 1}` grid and `> 1/1000` on the `145`-point `{5, 16}` grid) for
   Theorem 1.4.

Both interfaces are witnessed nonvacuous in `c12`.
-/

@[expose] public section

namespace CHSHDistillation

/-- Operational reduction bundle for Theorem 1.1 / Proposition 7.1 / Corollary B.2.
The fields capture the four structural steps (event inclusion, central-binomial
balance conditioning, independent-label Azuma tail, and post-compression CKR
postselection + i.i.d. Hoeffding/compound dichotomy); `c11` deduces the explicit
combined Theorem 1.1 / Proposition 7.1 / Corollary B.2 and trace-distance bounds. -/
structure AdaptiveProtocolBundle (n D : ℕ) (η₁ η₂ e_comp : ℝ) where
  p_acc : ℝ
  F_acc : ℝ
  p_mismatch : ℝ
  p_mock_fail : ℝ
  p_unbal_mismatch : ℝ
  p_iid_fail : ℝ
  hp_acc_nonneg : 0 ≤ p_acc
  hF_acc_le_one : F_acc ≤ 1
  h_union : p_acc * (1 - F_acc) ≤ p_mismatch + p_mock_fail
  h_unbal_nonneg : 0 ≤ p_unbal_mismatch
  h_balance : p_mismatch * (centralBinomProb (2 * n) * centralBinomProb n) ≤ p_unbal_mismatch
  h_azuma : p_unbal_mismatch ≤ Real.exp (-(n : ℝ) * η₁ ^ 2 / 128)
  h_ckr : p_mock_fail ≤ (Nat.choose (2 * n + D ^ 4 - 1) (2 * n) : ℝ) * p_iid_fail
  h_iid_dichotomy : p_iid_fail ≤ Real.exp (-(n : ℝ) * η₂ ^ 2 / 32) + e_comp

/-- External finite-grid coherent-information certificate for Theorem 1.4:
data processing for the uncut channel coherent informations `Ic01, Ic516` under
physical receiver degradation (`0 < η`, `0 < η'`) onto the finite covering grids,
plus the `135`-point `{0, 1}` uncut grid floor (`> 1/500`) and `145`-point `{5, 16}`
uncut grid floor (`> 1/1000`) implied by the 280 flagged-output enclosures via
flagged-cutoff data processing. -/
structure GridCoherentInfoCertificate where
  Ic01 : ℝ → ℝ → ℝ
  Ic516 : ℝ → ℝ → ℝ
  h_dp01 : ∀ η r η' r', 0 < η → 0 < η' → |1 - η| ≤ r → r' ≥ degradeNoise r η η' →
    Ic01 η r ≥ Ic01 η' r'
  h_dp516 : ∀ η r η' r', 0 < η → 0 < η' → |1 - η| ≤ r → r' ≥ degradeNoise r η η' →
    Ic516 η r ≥ Ic516 η' r'
  h_grid01 : ∀ j : ℤ, -67 ≤ j → j ≤ 67 → Ic01 (gridEta j) witness01RGrid > (1 : ℝ) / 500
  h_grid516 : ∀ j : ℤ, -72 ≤ j → j ≤ 72 → Ic516 (gridEta j) witness516RGrid > (1 : ℝ) / 1000

end CHSHDistillation
