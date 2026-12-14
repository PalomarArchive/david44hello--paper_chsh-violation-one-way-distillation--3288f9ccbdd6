-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CHSHDistillation.Core.PathCompression
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Proof of C02: Matching `Ω(δ^(-1/2))` Dimension and Query Lower-Bound Components (Section 2.1, Proposition 2.2)
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace CHSHDistillation

private lemma c02_part1 (θ : ℝ) :
    pauliZᴴ = pauliZ ∧ pauliZ * pauliZ = 1 ∧
    (qubitA1 θ)ᴴ = qubitA1 θ ∧ qubitA1 θ * qubitA1 θ = 1 ∧
    Matrix.trace (pauliZ * qubitA1 θ) = ((2 * Real.cos θ : ℝ) : ℂ) ∧
    Matrix.det (pauliZ * qubitA1 θ) = 1 := by
  have hsc : (Complex.cos (θ : ℂ)) ^ 2 + (Complex.sin (θ : ℂ)) ^ 2 = 1 :=
    Complex.cos_sq_add_sin_sq (θ : ℂ)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.conjTranspose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  · have hcc : (starRingEnd ℂ) (Complex.cos (θ : ℂ)) = Complex.cos (θ : ℂ) := by
      rw [← Complex.ofReal_cos, Complex.conj_ofReal]
    have hcs : (starRingEnd ℂ) (Complex.sin (θ : ℂ)) = Complex.sin (θ : ℂ) := by
      rw [← Complex.ofReal_sin, Complex.conj_ofReal]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [qubitA1, pauliZ, pauliX, Matrix.conjTranspose_apply, hcc, hcs]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [qubitA1, pauliZ, pauliX, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hsc
    · ring
    · ring
    · linear_combination hsc
  · simp [pauliZ, qubitA1, pauliX, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [pauliZ, qubitA1, pauliX, Matrix.det_fin_two]
    linear_combination hsc

private lemma c02_part2 (φ θ : ℝ) (hφ0 : 0 ≤ φ) (hφπ : φ ≤ Real.pi)
    (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    (((Real.cos ((φ - θ) / 2) ^ 2 : ℝ) : ℂ) • 1 -
      jordanBlockK φ θ * jordanBlockK φ θ).PosSemidef ∧
    jordanScalarK 1 θ * jordanScalarK 1 θ =
      (((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) • 1) ∧
    jordanScalarK (-1) θ * jordanScalarK (-1) θ =
      (((Real.cos ((Real.pi - θ) / 2) ^ 2 : ℝ) : ℂ) • 1) := by
  have hcos_half : ∀ x : ℝ, (Complex.cos ((x : ℂ) / 2)) ^ 2 = (1 + Complex.cos (x : ℂ)) / 2 := by
    intro x
    have h := Real.cos_two_mul (x / 2)
    have h2 : 2 * (x / 2) = x := by ring
    rw [h2] at h
    have hr : (Real.cos (x / 2) : ℂ) ^ 2 = ((1 + Real.cos x) / 2 : ℝ) := by
      exact_mod_cast (by linarith : Real.cos (x / 2) ^ 2 = (1 + Real.cos x) / 2)
    simpa [Complex.ofReal_cos] using hr
  refine ⟨?_, ?_, ?_⟩
  · let P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      1 + Matrix.kroneckerMap (· * ·) pauliY pauliY
    have hid :
        (((Real.cos ((φ - θ) / 2) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
          jordanBlockK φ θ * jordanBlockK φ θ) =
        (((Real.sin φ * Real.sin θ / 4 : ℝ) : ℂ)) • (Pᴴ * P) := by
      have hscφ : Complex.cos (φ : ℂ) ^ 2 + Complex.sin (φ : ℂ) ^ 2 = 1 :=
        Complex.cos_sq_add_sin_sq (φ : ℂ)
      have hscθ : Complex.cos (θ : ℂ) ^ 2 + Complex.sin (θ : ℂ) ^ 2 = 1 :=
        Complex.cos_sq_add_sin_sq (θ : ℂ)
      have hch : ((Real.cos ((φ - θ) / 2) ^ 2 : ℝ) : ℂ) =
          (1 + Complex.cos (φ : ℂ) * Complex.cos (θ : ℂ) +
            Complex.sin (φ : ℂ) * Complex.sin (θ : ℂ)) / 2 := by
        have h1 := hcos_half (φ - θ)
        have h2 : Complex.cos ((φ : ℂ) - (θ : ℂ)) =
            Complex.cos (φ : ℂ) * Complex.cos (θ : ℂ) +
              Complex.sin (φ : ℂ) * Complex.sin (θ : ℂ) := Complex.cos_sub _ _
        push_cast at h1 ⊢
        rw [h1, h2]
        ring
      have hI4 : Complex.I ^ 4 = 1 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
      have hprod :
          (Complex.cos (φ : ℂ) ^ 2 + Complex.sin (φ : ℂ) ^ 2) *
            (Complex.cos (θ : ℂ) ^ 2 + Complex.sin (θ : ℂ) ^ 2) = 1 := by
        rw [hscφ, hscθ, mul_one]
      ext ⟨i1, i2⟩ ⟨j1, j2⟩
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, hch]
      fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
        simp only [jordanBlockK, P, pauliZ, pauliX, pauliY, qubitA1, Matrix.mul_apply,
          Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
          Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
          Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          smul_eq_mul, Prod.mk.injEq, Fin.zero_eta, Fin.mk_one,
          zero_ne_one, one_ne_zero, and_self, and_false, false_and, ↓reduceIte,
          Complex.star_def, Complex.conj_I, map_add, map_mul,
          map_neg, map_zero, map_one] <;>
        push_cast
      all_goals
        ring_nf
      all_goals
        try simp only [Complex.I_sq, hI4]
      all_goals
        try ring1
      all_goals
        linear_combination (-1 / 4 : ℂ) * hprod
    rw [hid]
    have hnn : (0 : ℂ) ≤ ((Real.sin φ * Real.sin θ / 4 : ℝ) : ℂ) := by
      rw [Complex.zero_le_real]
      have hs1 := Real.sin_nonneg_of_nonneg_of_le_pi hφ0 hφπ
      have hs2 := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ
      positivity
    exact (Matrix.posSemidef_conjTranspose_mul_self P).smul hnn
  · have hsc : Complex.cos (θ : ℂ) ^ 2 + Complex.sin (θ : ℂ) ^ 2 = 1 :=
      Complex.cos_sq_add_sin_sq (θ : ℂ)
    have hch := hcos_half θ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jordanScalarK, pauliZ, pauliX, qubitA1, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [hch]; linear_combination (1 / 4 : ℂ) * hsc
    · ring
    · ring
    · rw [hch]; linear_combination (1 / 4 : ℂ) * hsc
  · have hsc : Complex.cos (θ : ℂ) ^ 2 + Complex.sin (θ : ℂ) ^ 2 = 1 :=
      Complex.cos_sq_add_sin_sq (θ : ℂ)
    have hch := hcos_half (Real.pi - θ)
    have hcp : Complex.cos ((Real.pi : ℂ) - (θ : ℂ)) = -Complex.cos (θ : ℂ) := by
      exact_mod_cast Real.cos_pi_sub θ
    push_cast at hch
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jordanScalarK, pauliZ, pauliX, qubitA1, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [hch, hcp]; linear_combination (1 / 4 : ℂ) * hsc
    · ring
    · ring
    · rw [hch, hcp]; linear_combination (1 / 4 : ℂ) * hsc

private lemma c02_part3 (ε : ℝ) (D m₁ m₂ : ℕ) (φ₂ : Fin m₂ → ℝ) (φ₁ : Fin m₁ → ℝ)
    (hε : 0 < ε) (hε64 : ε ≤ 1 / 64) (hD : 2 * m₂ + m₁ = 2 * D)
    (hφ₂ : ∀ j : Fin m₂, 0 ≤ φ₂ j ∧ φ₂ j ≤ Real.pi)
    (hφ₁ : ∀ i : Fin m₁, φ₁ i = 0 ∨ φ₁ i = Real.pi)
    (hcov : ∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi →
      (∃ j : Fin m₂, 1 - Real.cos ((φ₂ j - θ) / 2) ≤ ε) ∨
      (∃ i : Fin m₁, 1 - Real.cos ((φ₁ i - θ) / 2) ≤ ε)) :
    (D : ℝ) ≥ Real.pi / (4 * Real.arccos (1 - ε)) := by
  set α : ℝ := Real.arccos (1 - ε)
  set r : ℝ := 2 * α
  have h1mε_lt : 1 - ε < 1 := by linarith
  have h1mε_ge : -1 ≤ 1 - ε := by linarith
  have hα_pos : 0 < α := by
    have h1 : Real.arccos 1 < Real.arccos (1 - ε) :=
      Real.arccos_lt_arccos h1mε_ge h1mε_lt le_rfl
    simpa only [Real.arccos_one] using h1
  have hα_le : α ≤ Real.pi / 2 := by
    have h1 : Real.arccos (1 - ε) ≤ Real.arccos 0 :=
      Real.arccos_le_arccos (by linarith : (0 : ℝ) ≤ 1 - ε)
    simpa only [Real.arccos_zero] using h1
  have hr_pos : 0 < r := by positivity
  -- Key angle-to-interval implication on [0, π]
  have hdist : ∀ φ θ : ℝ, 0 ≤ φ → φ ≤ Real.pi → 0 ≤ θ → θ ≤ Real.pi →
      1 - Real.cos ((φ - θ) / 2) ≤ ε → |φ - θ| ≤ r := by
    intro φ θ hφ0 hφπ hθ0 hθπ hle
    have hcos_ge : 1 - ε ≤ Real.cos (|φ - θ| / 2) := by
      have : Real.cos (|φ - θ| / 2) = Real.cos ((φ - θ) / 2) := by
        cases abs_cases (φ - θ) with
        | inl h => rw [h.1]
        | inr h => rw [h.1, neg_div, Real.cos_neg]
      linarith
    have hhalf_nn : 0 ≤ |φ - θ| / 2 := by positivity
    have hhalf_le : |φ - θ| / 2 ≤ Real.pi := by
      have : |φ - θ| ≤ Real.pi := by rw [abs_le]; constructor <;> linarith
      linarith
    have harc : |φ - θ| / 2 ≤ α := by
      rw [← Real.arccos_cos hhalf_nn hhalf_le]
      exact Real.arccos_le_arccos hcos_ge
    linarith
  -- Cover [0, π] by m₂ intervals of length 2r and m₁ intervals of length r
  let J2 : Fin m₂ → Set ℝ := fun j => Set.Icc (φ₂ j - r) (φ₂ j + r)
  let J1 : Fin m₁ → Set ℝ := fun i =>
    if φ₁ i = 0 then Set.Icc 0 r else Set.Icc (Real.pi - r) Real.pi
  have hsub : Set.Icc (0 : ℝ) Real.pi ⊆
      (⋃ j ∈ (Finset.univ : Finset (Fin m₂)), J2 j) ∪
      (⋃ i ∈ (Finset.univ : Finset (Fin m₁)), J1 i) := by
    intro θ ⟨hθ0, hθπ⟩
    rcases hcov θ hθ0 hθπ with ⟨j, hj⟩ | ⟨i, hi⟩
    · left
      refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, ?_⟩
      have hd := hdist (φ₂ j) θ (hφ₂ j).1 (hφ₂ j).2 hθ0 hθπ hj
      rw [abs_le] at hd
      exact ⟨by linarith, by linarith⟩
    · right
      refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, ?_⟩
      rcases hφ₁ i with h0 | hπ
      · have hd := hdist (φ₁ i) θ (by linarith) (by linarith [Real.pi_pos]) hθ0 hθπ hi
        rw [h0] at hd
        rw [abs_le] at hd
        simp only [J1, h0, ↓reduceIte]
        exact ⟨hθ0, by linarith⟩
      · have hd := hdist (φ₁ i) θ (by linarith [Real.pi_pos]) (by linarith) hθ0 hθπ hi
        rw [hπ] at hd
        rw [abs_le] at hd
        have hne : φ₁ i ≠ 0 := by linarith [Real.pi_pos]
        simp only [J1, hne, ↓reduceIte]
        exact ⟨by linarith, hθπ⟩
  have hvol := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
  have hle_union := hvol.trans (MeasureTheory.measure_union_le _ _)
  have hvol2 : MeasureTheory.volume (⋃ j ∈ (Finset.univ : Finset (Fin m₂)), J2 j) ≤
      ENNReal.ofReal ((m₂ : ℝ) * (2 * r)) := by
    calc
      MeasureTheory.volume (⋃ j ∈ (Finset.univ : Finset (Fin m₂)), J2 j)
        ≤ ∑ j : Fin m₂, MeasureTheory.volume (J2 j) :=
          MeasureTheory.measure_biUnion_finset_le _ _
      _ = ∑ _j : Fin m₂, ENNReal.ofReal (2 * r) := by
          apply Finset.sum_congr rfl
          intro j _
          simp only [J2, Real.volume_Icc]
          congr 1; ring
      _ = (m₂ : ℕ) • ENNReal.ofReal (2 * r) := by simp
      _ = ENNReal.ofReal ((m₂ : ℝ) * (2 * r)) := by
          rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hvol1 : MeasureTheory.volume (⋃ i ∈ (Finset.univ : Finset (Fin m₁)), J1 i) ≤
      ENNReal.ofReal ((m₁ : ℝ) * r) := by
    calc
      MeasureTheory.volume (⋃ i ∈ (Finset.univ : Finset (Fin m₁)), J1 i)
        ≤ ∑ i : Fin m₁, MeasureTheory.volume (J1 i) :=
          MeasureTheory.measure_biUnion_finset_le _ _
      _ = ∑ _i : Fin m₁, ENNReal.ofReal r := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [J1]
          split_ifs <;> simp [Real.volume_Icc]
      _ = (m₁ : ℕ) • ENNReal.ofReal r := by simp
      _ = ENNReal.ofReal ((m₁ : ℝ) * r) := by
          rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have htot : ENNReal.ofReal Real.pi ≤ ENNReal.ofReal (((m₂ : ℝ) * (2 * r)) + (m₁ : ℝ) * r) := by
    have hL : MeasureTheory.volume (Set.Icc (0 : ℝ) Real.pi) = ENNReal.ofReal Real.pi := by
      simp [Real.volume_Icc]
    rw [← hL]
    calc
      MeasureTheory.volume (Set.Icc (0 : ℝ) Real.pi)
        ≤ ENNReal.ofReal ((m₂ : ℝ) * (2 * r)) + ENNReal.ofReal ((m₁ : ℝ) * r) :=
          hle_union.trans (add_le_add hvol2 hvol1)
      _ = ENNReal.ofReal ((m₂ : ℝ) * (2 * r) + (m₁ : ℝ) * r) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  have hreal : Real.pi ≤ (m₂ : ℝ) * (2 * r) + (m₁ : ℝ) * r :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htot
  have hDR : (m₂ : ℝ) * (2 * r) + (m₁ : ℝ) * r = 4 * (D : ℝ) * α := by
    have hD' : 2 * (m₂ : ℝ) + (m₁ : ℝ) = 2 * (D : ℝ) := by exact_mod_cast hD
    simp only [r]; nlinarith
  rw [hDR] at hreal
  rw [ge_iff_le, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * α)]
  linarith

private lemma c02_part4 (u : ℝ) (hu : |u| ≤ Real.pi) :
    Real.sin (|u| / 4) ≥ |u| / (2 * Real.pi) ∧
    1 - Real.cos (u / 2) ≥ u ^ 2 / (2 * Real.pi ^ 2) := by
  have hx0 : 0 ≤ |u| / 4 := by positivity
  have hxle : |u| / 4 ≤ Real.pi / 2 := by linarith
  have hchord : 2 / Real.pi * (|u| / 4) ≤ Real.sin (|u| / 4) := Real.mul_le_sin hx0 hxle
  have h1 : Real.sin (|u| / 4) ≥ |u| / (2 * Real.pi) := by
    have heq : 2 / Real.pi * (|u| / 4) = |u| / (2 * Real.pi) := by ring
    linarith
  have hcos : 1 - Real.cos (u / 2) = 2 * Real.sin (|u| / 4) ^ 2 := by
    have h2 : Real.cos (u / 2) = Real.cos (2 * (|u| / 4)) := by
      have hmul : 2 * (|u| / 4) = |u| / 2 := by ring
      rw [hmul]
      cases abs_cases u with
      | inl h => rw [h.1]
      | inr h => rw [h.1, neg_div, Real.cos_neg]
    rw [h2, Real.cos_two_mul]
    have hsc := Real.sin_sq_add_cos_sq (|u| / 4)
    linarith
  have h2 : 1 - Real.cos (u / 2) ≥ u ^ 2 / (2 * Real.pi ^ 2) := by
    rw [hcos]
    have hsq : (|u| / (2 * Real.pi)) ^ 2 ≤ Real.sin (|u| / 4) ^ 2 :=
      sq_le_sq' (by linarith [show (0 : ℝ) ≤ |u| / (2 * Real.pi) by positivity]) h1
    have hl : 2 * (|u| / (2 * Real.pi)) ^ 2 = u ^ 2 / (2 * Real.pi ^ 2) := by
      rw [div_pow, sq_abs]; ring
    linarith
  exact ⟨h1, h2⟩

private lemma c02_part5 (Δ : ℝ) :
    (qubitA1 Δ - qubitA1 0)ᴴ * (qubitA1 Δ - qubitA1 0) =
      (((2 * Real.sin (Δ / 2)) ^ 2 : ℝ) : ℂ) • 1 ∧
    (0 ≤ Δ → 2 * Real.sin (Δ / 2) ≤ Δ) := by
  refine ⟨?_, ?_⟩
  · have hsc : Complex.cos (Δ : ℂ) ^ 2 + Complex.sin (Δ : ℂ) ^ 2 = 1 :=
      Complex.cos_sq_add_sin_sq (Δ : ℂ)
    have hsin2 : (2 * Complex.sin ((Δ : ℂ) / 2)) ^ 2 = 2 - 2 * Complex.cos (Δ : ℂ) := by
      have h := Real.cos_two_mul (Δ / 2)
      have h2 : 2 * (Δ / 2) = Δ := by ring
      rw [h2] at h
      have hsc2 := Real.sin_sq_add_cos_sq (Δ / 2)
      have hr : ((2 * Real.sin (Δ / 2)) ^ 2 : ℝ) = 2 - 2 * Real.cos Δ := by linarith
      have hc : (((2 * Real.sin (Δ / 2)) ^ 2 : ℝ) : ℂ) = ((2 - 2 * Real.cos Δ : ℝ) : ℂ) :=
        congrArg Complex.ofReal hr
      simpa [Complex.ofReal_sin, Complex.ofReal_cos] using hc
    have hcc : (starRingEnd ℂ) (Complex.cos (Δ : ℂ)) = Complex.cos (Δ : ℂ) := by
      rw [← Complex.ofReal_cos, Complex.conj_ofReal]
    have hcs : (starRingEnd ℂ) (Complex.sin (Δ : ℂ)) = Complex.sin (Δ : ℂ) := by
      rw [← Complex.ofReal_sin, Complex.conj_ofReal]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [qubitA1, pauliZ, pauliX, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, hcc, hcs]
    · rw [hsin2]; linear_combination hsc
    · ring
    · ring
    · rw [hsin2]; linear_combination hsc
  · intro hΔ
    have h := Real.sin_le (by positivity : (0 : ℝ) ≤ Δ / 2)
    linarith

private lemma c02_part6 (ε q tv : ℝ) (hε : 0 < ε) (hε64 : ε ≤ 1 / 64) :
    let Δ := 8 * Real.pi * Real.sqrt ε
    Δ ≤ Real.pi ∧
    2 * Real.pi ^ 2 * ε / (Δ / 2) ^ 2 = 1 / 8 ∧
    (tv ≥ 1 - 1 / 8 - 1 / 8 → tv ≤ q * Δ →
      q ≥ 3 / (32 * Real.pi * Real.sqrt ε)) := by
  intro Δ
  have hsq : Real.sqrt ε ≤ 1 / 8 := by
    calc
      Real.sqrt ε ≤ Real.sqrt (1 / 64) := Real.sqrt_le_sqrt hε64
      _ = 1 / 8 := by norm_num
  have hΔ_le : Δ ≤ Real.pi := by
    simp only [Δ]; nlinarith [Real.pi_pos]
  have hΔ_pos : 0 < Δ := by
    simp only [Δ]; positivity
  have hmarkov : 2 * Real.pi ^ 2 * ε / (Δ / 2) ^ 2 = 1 / 8 := by
    simp only [Δ]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hεne : ε ≠ 0 := ne_of_gt hε
    have hsq2 : (Real.sqrt ε) ^ 2 = ε := Real.sq_sqrt hε.le
    field_simp [hpi, hεne]
    nlinarith [hsq2]
  refine ⟨hΔ_le, hmarkov, ?_⟩
  intro htv1 htv2
  have hq : 3 / 4 ≤ q * Δ := by linarith
  rw [ge_iff_le, div_le_iff₀ (by positivity : (0 : ℝ) < 32 * Real.pi * Real.sqrt ε)]
  simp only [Δ] at hq
  linarith

private lemma c02_part7 (δ c : ℝ) (hδ0 : 0 < δ) (hδ6 : δ < 6) (hc0 : 0 ≤ c)
    (hgt : c ^ 2 * (2 + δ) > 2) : 1 - c < δ / 4 := by
  by_contra h
  push Not at h
  have hcle : c ≤ 1 - δ / 4 := by linarith
  have hsq : c ^ 2 ≤ (1 - δ / 4) ^ 2 := sq_le_sq' (by linarith) hcle
  have hprod : c ^ 2 * (2 + δ) ≤ (1 - δ / 4) ^ 2 * (2 + δ) :=
    mul_le_mul_of_nonneg_right hsq (by linarith)
  have hrem : (1 - δ / 4) ^ 2 * (2 + δ) = 2 - δ ^ 2 * (6 - δ) / 16 := by ring
  have hpos : 0 < δ ^ 2 * (6 - δ) / 16 := by positivity
  linarith

theorem c02_compression_dimension_and_query_lower_bounds :
    (∀ θ : ℝ,
        pauliZᴴ = pauliZ ∧ pauliZ * pauliZ = 1 ∧
        (qubitA1 θ)ᴴ = qubitA1 θ ∧ qubitA1 θ * qubitA1 θ = 1 ∧
        Matrix.trace (pauliZ * qubitA1 θ) = ((2 * Real.cos θ : ℝ) : ℂ) ∧
        Matrix.det (pauliZ * qubitA1 θ) = 1) ∧
    (∀ φ θ : ℝ, 0 ≤ φ → φ ≤ Real.pi → 0 ≤ θ → θ ≤ Real.pi →
        (((Real.cos ((φ - θ) / 2) ^ 2 : ℝ) : ℂ) • 1 -
          jordanBlockK φ θ * jordanBlockK φ θ).PosSemidef ∧
        jordanScalarK 1 θ * jordanScalarK 1 θ =
          (((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) • 1) ∧
        jordanScalarK (-1) θ * jordanScalarK (-1) θ =
          (((Real.cos ((Real.pi - θ) / 2) ^ 2 : ℝ) : ℂ) • 1)) ∧
    (∀ (ε : ℝ) (D m₁ m₂ : ℕ) (φ₂ : Fin m₂ → ℝ) (φ₁ : Fin m₁ → ℝ),
        0 < ε → ε ≤ 1 / 64 → 2 * m₂ + m₁ = 2 * D →
        (∀ j : Fin m₂, 0 ≤ φ₂ j ∧ φ₂ j ≤ Real.pi) →
        (∀ i : Fin m₁, φ₁ i = 0 ∨ φ₁ i = Real.pi) →
        (∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi →
          (∃ j : Fin m₂, 1 - Real.cos ((φ₂ j - θ) / 2) ≤ ε) ∨
          (∃ i : Fin m₁, 1 - Real.cos ((φ₁ i - θ) / 2) ≤ ε)) →
        (D : ℝ) ≥ Real.pi / (4 * Real.arccos (1 - ε))) ∧
    (∀ u : ℝ, |u| ≤ Real.pi →
        Real.sin (|u| / 4) ≥ |u| / (2 * Real.pi) ∧
        1 - Real.cos (u / 2) ≥ u ^ 2 / (2 * Real.pi ^ 2)) ∧
    (∀ Δ : ℝ,
        (qubitA1 Δ - qubitA1 0)ᴴ * (qubitA1 Δ - qubitA1 0) =
          (((2 * Real.sin (Δ / 2)) ^ 2 : ℝ) : ℂ) • 1 ∧
        (0 ≤ Δ → 2 * Real.sin (Δ / 2) ≤ Δ)) ∧
    (∀ ε q tv : ℝ, 0 < ε → ε ≤ 1 / 64 →
        let Δ := 8 * Real.pi * Real.sqrt ε
        Δ ≤ Real.pi ∧
        2 * Real.pi ^ 2 * ε / (Δ / 2) ^ 2 = 1 / 8 ∧
        (tv ≥ 1 - 1 / 8 - 1 / 8 → tv ≤ q * Δ →
          q ≥ 3 / (32 * Real.pi * Real.sqrt ε))) ∧
    (∀ δ c : ℝ, 0 < δ → δ < 6 → 0 ≤ c → c ^ 2 * (2 + δ) > 2 → 1 - c < δ / 4) :=
  ⟨c02_part1, c02_part2, c02_part3, c02_part4, c02_part5, c02_part6, c02_part7⟩

end CHSHDistillation
