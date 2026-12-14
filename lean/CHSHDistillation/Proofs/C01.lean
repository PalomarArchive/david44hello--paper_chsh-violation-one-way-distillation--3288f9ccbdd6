-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CHSHDistillation.Core.PathCompression
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Proof of C01: Local Path Compression and Exact Operator Pullback (Section 2, Lemma 2.1)
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace CHSHDistillation

private lemma block2x2_conjTranspose {d : ℕ}
    (M00 M01 M10 M11 : Matrix (Fin d) (Fin d) ℂ) :
    (block2x2 M00 M01 M10 M11)ᴴ = block2x2 M00ᴴ M10ᴴ M01ᴴ M11ᴴ := by
  ext ⟨i, r⟩ ⟨j, c⟩
  fin_cases i <;> fin_cases j <;> simp [block2x2, Matrix.conjTranspose_apply]

private lemma block2x2_mul {d : ℕ}
    (A00 A01 A10 A11 B00 B01 B10 B11 : Matrix (Fin d) (Fin d) ℂ) :
    block2x2 A00 A01 A10 A11 * block2x2 B00 B01 B10 B11 =
      block2x2 (A00 * B00 + A01 * B10) (A00 * B01 + A01 * B11)
        (A10 * B00 + A11 * B10) (A10 * B01 + A11 * B11) := by
  ext ⟨i, r⟩ ⟨j, c⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [block2x2, Matrix.mul_apply]

private lemma block2x2_one {d : ℕ} :
    block2x2 (1 : Matrix (Fin d) (Fin d) ℂ) 0 0 1 = 1 := by
  ext ⟨i, r⟩ ⟨j, c⟩
  fin_cases i <;> fin_cases j <;> simp [block2x2, Matrix.one_apply]

private lemma c01_part1 {d : ℕ} (A S : Matrix (Fin d) (Fin d) ℂ)
    (hAH : Aᴴ = A) (hSH : Sᴴ = S) (hS2 : S * S = 1 - A * A) (hAS : A * S = S * A) :
    (dilationReflection A S)ᴴ = dilationReflection A S ∧
      dilationReflection A S * dilationReflection A S = 1 := by
  refine ⟨?_, ?_⟩
  · unfold dilationReflection
    rw [block2x2_conjTranspose, hAH, hSH, Matrix.conjTranspose_neg, hAH]
  · unfold dilationReflection
    rw [block2x2_mul]
    have h00 : A * A + S * S = 1 := by rw [hS2]; abel
    have h01 : A * S + S * (-A) = 0 := by rw [Matrix.mul_neg, hAS]; abel
    have h10 : S * A + (-A) * S = 0 := by rw [Matrix.neg_mul, hAS]; abel
    have h11 : S * S + (-A) * (-A) = 1 := by rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hS2]; abel
    rw [h00, h01, h10, h11, block2x2_one]

/-- Partial involution pairing vertices across edges of color `x` along the path `0..2L`. -/
private def edgePartner (L : ℕ) (x : Bool) (i : Fin (2 * L + 1)) : Option (Fin (2 * L + 1)) :=
  if (i.1 % 2 == 1) = x then
    if h : i.1 + 1 < 2 * L + 1 then some ⟨i.1 + 1, h⟩ else none
  else
    if h : 0 < i.1 then some ⟨i.1 - 1, by omega⟩ else none

private lemma pathSwapMatrix_eq_partner (L : ℕ) (x : Bool) (i j : Fin (2 * L + 1)) :
    pathSwapMatrix L x i j = if edgePartner L x i = some j then 1 else 0 := by
  unfold pathSwapMatrix edgePartner
  simp only [Matrix.of_apply]
  by_cases h1 : (i.1 % 2 == 1) = x
  · simp only [h1, ↓reduceIte]
    by_cases hlt : i.1 + 1 < 2 * L + 1
    · simp only [hlt, ↓reduceDIte]
      by_cases hij : i.1 + 1 = j.1
      · have hjeq : (⟨i.1 + 1, hlt⟩ : Fin (2 * L + 1)) = j := Fin.ext hij
        simp [hij]
      · have hjne : (⟨i.1 + 1, hlt⟩ : Fin (2 * L + 1)) ≠ j := fun h => hij (congrArg Fin.val h)
        have h2 : ¬(j.1 + 1 = i.1 ∧ (j.1 % 2 == 1) = x) := by
          rintro ⟨hji, hjx⟩
          have hpar : (j.1 % 2 == 1) ≠ (i.1 % 2 == 1) := by
            cases hj : (j.1 % 2 == 1) <;> cases hi : (i.1 % 2 == 1) <;>
              simp_all <;> omega
          exact hpar (hjx.trans h1.symm)
        simp [hij, h2, hjne]
    · simp only [hlt, ↓reduceDIte, reduceCtorEq, ↓reduceIte]
      have hno1 : ¬(i.1 + 1 = j.1) := by omega
      have hno2 : ¬(j.1 + 1 = i.1 ∧ (j.1 % 2 == 1) = x) := by
        rintro ⟨hji, hjx⟩
        have hpar : (j.1 % 2 == 1) ≠ (i.1 % 2 == 1) := by
          cases hj : (j.1 % 2 == 1) <;> cases hi : (i.1 % 2 == 1) <;>
            simp_all <;> omega
        exact hpar (hjx.trans h1.symm)
      simp [hno1, hno2]
  · simp only [h1, ↓reduceIte]
    by_cases hpos : 0 < i.1
    · simp only [hpos, ↓reduceDIte]
      by_cases hji : j.1 + 1 = i.1
      · have hjx : (j.1 % 2 == 1) = x := by
          cases x <;> simp_all <;> omega
        have hjeq : (⟨i.1 - 1, by omega⟩ : Fin (2 * L + 1)) = j := Fin.ext (by simp; omega)
        simp [hji, hjx, hjeq]
      · have hjne : (⟨i.1 - 1, by omega⟩ : Fin (2 * L + 1)) ≠ j := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        simp [hji, hjne]
    · simp only [hpos, ↓reduceDIte, reduceCtorEq, ↓reduceIte]
      have hno2 : ¬(j.1 + 1 = i.1) := by omega
      simp [hno2]

private lemma edgePartner_symm (L : ℕ) (x : Bool) (i j : Fin (2 * L + 1))
    (h : edgePartner L x i = some j) : edgePartner L x j = some i := by
  unfold edgePartner at h ⊢
  by_cases h1 : (i.1 % 2 == 1) = x
  · simp only [h1, ↓reduceIte] at h
    split_ifs at h with hlt
    have hjeq : j.1 = i.1 + 1 := (congrArg Fin.val (Option.some.inj h)).symm
    have hjne : ¬((j.1 % 2 == 1) = x) := by
      cases x <;> simp_all <;> omega
    simp only [hjne, ↓reduceIte, show 0 < j.1 by omega, ↓reduceDIte]
    congr 1; exact Fin.ext (by simp; omega)
  · simp only [h1, ↓reduceIte] at h
    split_ifs at h with hpos
    have hjeq : j.1 = i.1 - 1 := (congrArg Fin.val (Option.some.inj h)).symm
    have hjx : (j.1 % 2 == 1) = x := by
      cases x <;> simp_all <;> omega
    simp only [hjx, ↓reduceIte, show j.1 + 1 < 2 * L + 1 by omega, ↓reduceDIte]
    congr 1; exact Fin.ext (by simp; omega)

private lemma pathSwapMatrix_sq (L : ℕ) (x : Bool) :
    pathSwapMatrix L x * pathSwapMatrix L x =
      Matrix.diagonal (fun i : Fin (2 * L + 1) =>
        if (edgePartner L x i).isSome then (1 : ℂ) else 0) := by
  ext i k
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp_rw [pathSwapMatrix_eq_partner]
  cases hp : edgePartner L x i with
  | none =>
    simp
  | some j =>
    have hj : edgePartner L x j = some i := edgePartner_symm L x i j hp
    rw [Finset.sum_eq_single j]
    · simp only [hj, ↓reduceIte, one_mul, Option.isSome_some]
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik]
    · intro b _ hbj
      simp [hbj.symm]
    · intro h; exact absurd (Finset.mem_univ j) h

private lemma c01_part2 (L : ℕ) (x : Bool) (_hL : 1 ≤ L) :
    (pathSwapMatrix L x)ᴴ = pathSwapMatrix L x ∧
      pathSwapMatrix L x * pathSwapMatrix L x * pathSwapMatrix L x = pathSwapMatrix L x ∧
      (1 - pathSwapMatrix L x * pathSwapMatrix L x).PosSemidef := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, pathSwapMatrix, Matrix.of_apply]
    by_cases h1 : (j.1 + 1 = i.1 ∧ (j.1 % 2 == 1) = x) ∨ (i.1 + 1 = j.1 ∧ (i.1 % 2 == 1) = x)
    · have h2 : (i.1 + 1 = j.1 ∧ (i.1 % 2 == 1) = x) ∨ (j.1 + 1 = i.1 ∧ (j.1 % 2 == 1) = x) :=
        h1.symm
      simp [h1, h2]
    · have h2 : ¬((i.1 + 1 = j.1 ∧ (i.1 % 2 == 1) = x) ∨ (j.1 + 1 = i.1 ∧ (j.1 % 2 == 1) = x)) :=
        fun h => h1 h.symm
      simp [h1, h2]
  · rw [pathSwapMatrix_sq]
    ext i k
    rw [Matrix.diagonal_mul, pathSwapMatrix_eq_partner]
    cases hp : edgePartner L x i with
    | none => simp
    | some j => simp
  · rw [pathSwapMatrix_sq]
    have hdiag :
        (1 : Matrix (Fin (2 * L + 1)) (Fin (2 * L + 1)) ℂ) -
          Matrix.diagonal (fun i => if (edgePartner L x i).isSome then (1 : ℂ) else 0) =
        Matrix.diagonal (fun i => if (edgePartner L x i).isSome then (0 : ℂ) else 1) := by
      ext i j
      by_cases hij : i = j
      · subst hij; cases hp : edgePartner L x i <;> simp [hp]
      · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
    rw [hdiag, Matrix.posSemidef_diagonal_iff]
    intro i
    split_ifs <;> simp

private lemma pathWeight_eq_pathWeightZ (L : ℕ) (j : Fin (2 * L + 1)) :
    pathWeight L j = pathWeightZ L (j.1 : ℤ) := by
  simp [pathWeight, pathWeightZ]

private lemma pathWeightZ_boundary (L : ℕ) :
    pathWeightZ L (-1) = 0 ∧ pathWeightZ L ((2 * L + 1 : ℕ) : ℤ) = 0 := by
  have hden : (2 * (L : ℝ) + 2) ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · unfold pathWeightZ
    have h0 : ((-1 : ℤ) : ℝ) + 1 = 0 := by norm_num
    rw [h0, mul_zero, zero_div, Real.sin_zero, mul_zero]
  · unfold pathWeightZ
    have h1 : (((2 * L + 1 : ℕ) : ℤ) : ℝ) + 1 = 2 * (L : ℝ) + 2 := by push_cast; ring
    rw [h1, mul_div_cancel_right₀ _ hden, Real.sin_pi, mul_zero]

private lemma pathWeightZ_recurrence (L : ℕ) (j : ℤ) :
    pathWeightZ L (j - 1) + pathWeightZ L (j + 1) =
      2 * pathContrast L * pathWeightZ L j := by
  unfold pathWeightZ pathContrast
  set θ : ℝ := Real.pi / (2 * (L : ℝ) + 2)
  set α : ℝ := Real.pi * ((j : ℝ) + 1) / (2 * (L : ℝ) + 2)
  have h1 : Real.pi * (((j - 1 : ℤ) : ℝ) + 1) / (2 * (L : ℝ) + 2) = α - θ := by
    push_cast; simp only [α, θ]; ring
  have h2 : Real.pi * (((j + 1 : ℤ) : ℝ) + 1) / (2 * (L : ℝ) + 2) = α + θ := by
    push_cast; simp only [α, θ]; ring
  rw [h1, h2, Real.sin_sub, Real.sin_add]
  ring

private lemma pathWeight_rev (L : ℕ) (j : Fin (2 * L + 1)) :
    pathWeight L ⟨2 * L - j.1, Nat.lt_succ_of_le (Nat.sub_le (2 * L) j.1)⟩ = pathWeight L j := by
  unfold pathWeight
  have hjle : j.1 ≤ 2 * L := Nat.lt_succ_iff.mp j.2
  have hcast : ((2 * L - j.1 : ℕ) : ℝ) = 2 * (L : ℝ) - (j.1 : ℝ) := by
    rw [Nat.cast_sub hjle]; push_cast; ring
  have hden : (2 * (L : ℝ) + 2) ≠ 0 := by positivity
  have hang :
      Real.pi * (((2 * L - j.1 : ℕ) : ℝ) + 1) / (2 * (L : ℝ) + 2) =
        Real.pi - Real.pi * ((j.1 : ℝ) + 1) / (2 * (L : ℝ) + 2) := by
    rw [hcast]; field_simp [hden]; ring
  rw [hang, Real.sin_pi_sub]

private lemma pathWeight_sq_sum (L : ℕ) (_hL : 1 ≤ L) :
    ∑ j : Fin (2 * L + 1), (pathWeight L j) ^ 2 = 1 := by
  set N : ℕ := 2 * L + 2
  set θ : ℝ := Real.pi / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hNpos
  have hθ_lt : θ < Real.pi := by
    have : (1 : ℝ) < (N : ℝ) := by
      have : (2 : ℕ) ≤ N := by omega
      exact_mod_cast (by omega : 1 < N)
    exact (div_lt_iff₀ hNpos).mpr (by nlinarith [Real.pi_pos])
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hsin_ne : 2 * Real.sin θ ≠ 0 := by linarith
  -- Telescope 2 sin θ * ∑_{k=0}^{2L} cos(2 (k + 1) θ) = -2 sin θ
  have htel :
      ∑ k ∈ Finset.range (2 * L + 1),
        (2 * Real.sin θ * Real.cos (2 * ((k : ℝ) + 1) * θ)) = -2 * Real.sin θ := by
    have hstep : ∀ k : ℕ,
        2 * Real.sin θ * Real.cos (2 * ((k : ℝ) + 1) * θ) =
          Real.sin ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) -
            Real.sin ((2 * (k : ℝ) + 1) * θ) := by
      intro k
      have hA : (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ = 2 * ((k : ℝ) + 1) * θ + θ := by
        push_cast; ring
      have hB : (2 * (k : ℝ) + 1) * θ = 2 * ((k : ℝ) + 1) * θ - θ := by ring
      rw [hA, hB, Real.sin_add, Real.sin_sub]
      ring
    simp_rw [hstep]
    rw [Finset.sum_range_sub (fun k => Real.sin ((2 * (k : ℝ) + 1) * θ)) (2 * L + 1)]
    have htop : (2 * ((2 * L + 1 : ℕ) : ℝ) + 1) * θ = 2 * Real.pi - θ := by
      have h1 : (2 * ((2 * L + 1 : ℕ) : ℝ) + 1) = 2 * (N : ℝ) - 1 := by
        simp only [N]; push_cast; ring
      rw [h1]
      simp only [θ]
      field_simp [hNne]
    have hbot : (2 * ((0 : ℕ) : ℝ) + 1) * θ = θ := by simp
    rw [htop, hbot, Real.sin_two_pi_sub]
    ring
  have hcos_sum :
      ∑ k ∈ Finset.range (2 * L + 1), Real.cos (2 * ((k : ℝ) + 1) * θ) = -1 := by
    have hmul :
        2 * Real.sin θ *
          (∑ k ∈ Finset.range (2 * L + 1), Real.cos (2 * ((k : ℝ) + 1) * θ)) =
        -2 * Real.sin θ := by
      rw [Finset.mul_sum]; exact htel
    apply mul_left_cancel₀ hsin_ne
    linarith
  have hsum_fin :
      ∑ j : Fin (2 * L + 1), (pathWeight L j) ^ 2 =
        ∑ k ∈ Finset.range (2 * L + 1),
          ((1 - Real.cos (2 * ((k : ℝ) + 1) * θ)) / (N : ℝ)) := by
    have hpw : ∀ j : Fin (2 * L + 1),
        (pathWeight L j) ^ 2 =
          (Real.sqrt (2 / (N : ℝ)) * Real.sin (Real.pi * ((j.1 : ℝ) + 1) / (N : ℝ))) ^ 2 := by
      intro j; unfold pathWeight; simp only [N]; push_cast; ring_nf
    simp_rw [hpw]
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      (Real.sqrt (2 / (N : ℝ)) * Real.sin (Real.pi * ((k : ℝ) + 1) / (N : ℝ))) ^ 2)
      (2 * L + 1)]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have harg : Real.pi * ((k : ℝ) + 1) / (N : ℝ) = ((k : ℝ) + 1) * θ := by
      simp only [θ]; ring
    rw [harg]
    have hcos2 : Real.cos (2 * ((k : ℝ) + 1) * θ) = 1 - 2 * Real.sin (((k : ℝ) + 1) * θ) ^ 2 := by
      have hmul : 2 * ((k : ℝ) + 1) * θ = 2 * (((k : ℝ) + 1) * θ) := by ring
      rw [hmul, Real.cos_two_mul]
      have hsc := Real.sin_sq_add_cos_sq (((k : ℝ) + 1) * θ)
      linarith
    rw [hcos2]
    ring
  rw [hsum_fin, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, hcos_sum]
  have hnum : ((2 * L + 1 : ℕ) : ℝ) - (-1) = (N : ℝ) := by
    simp only [N]; push_cast; ring
  rw [hnum, div_self hNne]

private lemma pathWordFromZero_unitary {d : ℕ} (A₀ A₁ : Matrix (Fin d) (Fin d) ℂ)
    (h0H : A₀ᴴ = A₀) (h02 : A₀ * A₀ = 1) (h1H : A₁ᴴ = A₁) (h12 : A₁ * A₁ = 1) :
    ∀ j : ℕ, (pathWordFromZero A₀ A₁ j)ᴴ * pathWordFromZero A₀ A₁ j = 1 ∧
      pathWordFromZero A₀ A₁ j * (pathWordFromZero A₀ A₁ j)ᴴ = 1 := by
  intro j
  induction j with
  | zero => simp [pathWordFromZero]
  | succ k ih =>
    simp only [pathWordFromZero]
    by_cases hk : k % 2 = 0
    · simp only [hk, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · rw [Matrix.conjTranspose_mul, h0H, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ A₀,
          ih.1, Matrix.one_mul, h02]
      · rw [Matrix.conjTranspose_mul, h0H, Matrix.mul_assoc,
          ← Matrix.mul_assoc A₀ A₀ _, h02, Matrix.one_mul, ih.2]
    · simp only [hk, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · rw [Matrix.conjTranspose_mul, h1H, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ A₁,
          ih.1, Matrix.one_mul, h12]
      · rw [Matrix.conjTranspose_mul, h1H, Matrix.mul_assoc,
          ← Matrix.mul_assoc A₁ A₁ _, h12, Matrix.one_mul, ih.2]

private lemma pathWordOp_unitary {d : ℕ} (L : ℕ) (A₀ A₁ : Matrix (Fin d) (Fin d) ℂ)
    (h0H : A₀ᴴ = A₀) (h02 : A₀ * A₀ = 1) (h1H : A₁ᴴ = A₁) (h12 : A₁ * A₁ = 1) (j : ℕ) :
    (pathWordOp L A₀ A₁ j)ᴴ * pathWordOp L A₀ A₁ j = 1 := by
  unfold pathWordOp
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hL := pathWordFromZero_unitary A₀ A₁ h0H h02 h1H h12 L
  have hj := pathWordFromZero_unitary A₀ A₁ h0H h02 h1H h12 j
  calc
    (pathWordFromZero A₀ A₁ j)ᴴ * pathWordFromZero A₀ A₁ L *
        ((pathWordFromZero A₀ A₁ L)ᴴ * pathWordFromZero A₀ A₁ j)
      = (pathWordFromZero A₀ A₁ j)ᴴ *
          (pathWordFromZero A₀ A₁ L * (pathWordFromZero A₀ A₁ L)ᴴ) *
          pathWordFromZero A₀ A₁ j := by simp [Matrix.mul_assoc]
    _ = 1 := by rw [hL.2, Matrix.mul_one, hj.1]

private lemma pathWordOp_adj_step {d : ℕ} (L : ℕ) (A₀ A₁ : Matrix (Fin d) (Fin d) ℂ)
    (h0H : A₀ᴴ = A₀) (h02 : A₀ * A₀ = 1) (h1H : A₁ᴴ = A₁) (h12 : A₁ * A₁ = 1) (j : ℕ) :
    (pathWordOp L A₀ A₁ j)ᴴ * pathWordOp L A₀ A₁ (j + 1) = (if j % 2 = 0 then A₀ else A₁) ∧
    (pathWordOp L A₀ A₁ (j + 1))ᴴ * pathWordOp L A₀ A₁ j = (if j % 2 = 0 then A₀ else A₁) := by
  have hL := pathWordFromZero_unitary A₀ A₁ h0H h02 h1H h12 L
  have hj := pathWordFromZero_unitary A₀ A₁ h0H h02 h1H h12 j
  have h1 : (pathWordOp L A₀ A₁ j)ᴴ * pathWordOp L A₀ A₁ (j + 1) =
      (if j % 2 = 0 then A₀ else A₁) := by
    unfold pathWordOp
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [pathWordFromZero]
    calc
      (pathWordFromZero A₀ A₁ j)ᴴ * pathWordFromZero A₀ A₁ L *
          ((pathWordFromZero A₀ A₁ L)ᴴ *
            (pathWordFromZero A₀ A₁ j * (if j % 2 = 0 then A₀ else A₁)))
        = ((pathWordFromZero A₀ A₁ j)ᴴ *
            (pathWordFromZero A₀ A₁ L * (pathWordFromZero A₀ A₁ L)ᴴ) *
            pathWordFromZero A₀ A₁ j) * (if j % 2 = 0 then A₀ else A₁) := by
            simp [Matrix.mul_assoc]
      _ = if j % 2 = 0 then A₀ else A₁ := by
            rw [hL.2, Matrix.mul_one, hj.1, Matrix.one_mul]
  refine ⟨h1, ?_⟩
  have h2 := congrArg Matrix.conjTranspose h1
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h2
  rw [h2]
  split_ifs <;> assumption

private lemma path_color_sums_eq (L : ℕ) (hL : 1 ≤ L) :
    (2 * ∑ j : Fin (2 * L),
      if j.1 % 2 = 0 then
        pathWeight L ⟨j.1, by omega⟩ * pathWeight L ⟨j.1 + 1, by omega⟩
      else 0) = pathContrast L ∧
    (2 * ∑ j : Fin (2 * L),
      if j.1 % 2 = 1 then
        pathWeight L ⟨j.1, by omega⟩ * pathWeight L ⟨j.1 + 1, by omega⟩
      else 0) = pathContrast L := by
  set S0 : ℝ := ∑ j : Fin (2 * L),
    if j.1 % 2 = 0 then
      pathWeight L ⟨j.1, by omega⟩ * pathWeight L ⟨j.1 + 1, by omega⟩
    else 0
  set S1 : ℝ := ∑ j : Fin (2 * L),
    if j.1 % 2 = 1 then
      pathWeight L ⟨j.1, by omega⟩ * pathWeight L ⟨j.1 + 1, by omega⟩
    else 0
  -- S0 = S1 via path reversal j ↦ 2L - 1 - j
  have hEq : S0 = S1 := by
    let rev : Fin (2 * L) ≃ Fin (2 * L) :=
      { toFun := fun j => ⟨2 * L - 1 - j.1, by omega⟩
        invFun := fun j => ⟨2 * L - 1 - j.1, by omega⟩
        left_inv := fun j => Fin.ext (by simp; omega)
        right_inv := fun j => Fin.ext (by simp; omega) }
    rw [show S0 = ∑ j : Fin (2 * L),
      (if (rev j).1 % 2 = 0 then
        pathWeight L ⟨(rev j).1, by omega⟩ * pathWeight L ⟨(rev j).1 + 1, by omega⟩
      else 0) from (Equiv.sum_comp rev _).symm]
    apply Finset.sum_congr rfl
    intro j _
    have hpar : (2 * L - 1 - j.1) % 2 = 0 ↔ j.1 % 2 = 1 := by omega
    simp only [rev, Equiv.coe_fn_mk, hpar]
    split_ifs
    · have h1 := pathWeight_rev L ⟨j.1 + 1, by omega⟩
      have h2 := pathWeight_rev L ⟨j.1, by omega⟩
      have hi1 : (⟨2 * L - (j.1 + 1), Nat.lt_succ_of_le (Nat.sub_le (2 * L) (j.1 + 1))⟩ :
          Fin (2 * L + 1)) = ⟨2 * L - 1 - j.1, by omega⟩ := Fin.ext (by simp; omega)
      have hi2 : (⟨2 * L - j.1, Nat.lt_succ_of_le (Nat.sub_le (2 * L) j.1)⟩ :
          Fin (2 * L + 1)) = ⟨2 * L - 1 - j.1 + 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [← hi1, ← hi2, h1, h2, mul_comm]
    · rfl
  -- 2 * (S0 + S1) = 2 * pathContrast L
  have hSum : 2 * (S0 + S1) = 2 * pathContrast L := by
    have hcomb : S0 + S1 = ∑ j : Fin (2 * L),
        pathWeight L ⟨j.1, by omega⟩ * pathWeight L ⟨j.1 + 1, by omega⟩ := by
      simp only [S0, S1, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hp : j.1 % 2 = 0
      · simp [hp]
      · have hp1 : j.1 % 2 = 1 := by omega
        simp [hp1]
    have hZ : ∑ j : Fin (2 * L + 1),
        pathWeightZ L (j.1 : ℤ) * (pathWeightZ L ((j.1 : ℤ) - 1) + pathWeightZ L ((j.1 : ℤ) + 1)) =
        2 * pathContrast L := by
      have hrec : ∀ j : Fin (2 * L + 1),
          pathWeightZ L (j.1 : ℤ) * (pathWeightZ L ((j.1 : ℤ) - 1) + pathWeightZ L ((j.1 : ℤ) + 1)) =
            2 * pathContrast L * (pathWeight L j) ^ 2 := by
        intro j
        rw [pathWeightZ_recurrence, ← pathWeight_eq_pathWeightZ]
        ring
      simp_rw [hrec, ← Finset.mul_sum, pathWeight_sq_sum L hL, mul_one]
    have hsplit : ∑ j : Fin (2 * L + 1),
        pathWeightZ L (j.1 : ℤ) * (pathWeightZ L ((j.1 : ℤ) - 1) + pathWeightZ L ((j.1 : ℤ) + 1)) =
        2 * ∑ j : Fin (2 * L),
          pathWeight L ⟨j.1, by omega⟩ * pathWeight L ⟨j.1 + 1, by omega⟩ := by
      have h1 : ∑ j : Fin (2 * L + 1),
          pathWeightZ L (j.1 : ℤ) * pathWeightZ L ((j.1 : ℤ) + 1) =
          ∑ j : Fin (2 * L),
            pathWeight L ⟨j.1, by omega⟩ * pathWeight L ⟨j.1 + 1, by omega⟩ := by
        rw [Fin.sum_univ_castSucc]
        have hlast : pathWeightZ L ((2 * L : ℕ) : ℤ) *
            pathWeightZ L (((2 * L : ℕ) : ℤ) + 1) = 0 := by
          have hb := (pathWeightZ_boundary L).2
          have : (((2 * L : ℕ) : ℤ) + 1) = ((2 * L + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [this, hb, mul_zero]
        simp only [Fin.val_last, hlast, add_zero]
        apply Finset.sum_congr rfl
        intro j _
        rw [pathWeight_eq_pathWeightZ, pathWeight_eq_pathWeightZ]
        simp only [Fin.val_castSucc]
        push_cast; rfl
      have h2 : ∑ j : Fin (2 * L + 1),
          pathWeightZ L (j.1 : ℤ) * pathWeightZ L ((j.1 : ℤ) - 1) =
          ∑ j : Fin (2 * L),
            pathWeight L ⟨j.1, by omega⟩ * pathWeight L ⟨j.1 + 1, by omega⟩ := by
        rw [Fin.sum_univ_succ]
        have hfirst : pathWeightZ L ((0 : ℕ) : ℤ) *
            pathWeightZ L (((0 : ℕ) : ℤ) - 1) = 0 := by
          have hb := (pathWeightZ_boundary L).1
          have : (((0 : ℕ) : ℤ) - 1) = -1 := by norm_num
          rw [this, hb, mul_zero]
        simp only [Fin.val_zero, hfirst, zero_add]
        apply Finset.sum_congr rfl
        intro j _
        rw [pathWeight_eq_pathWeightZ, pathWeight_eq_pathWeightZ, mul_comm]
        simp only [Fin.val_succ]
        have : (((j.1 + 1 : ℕ) : ℤ) - 1) = (j.1 : ℤ) := by push_cast; ring
        rw [this]
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, h2, h1]
      ring
    rw [hcomb, ← hsplit, hZ]
  constructor <;> linarith

private lemma compressionIsometry_isometry {d : ℕ} (L : ℕ) (A₀ A₁ : Matrix (Fin d) (Fin d) ℂ)
    (hL : 1 ≤ L) (h0H : A₀ᴴ = A₀) (h02 : A₀ * A₀ = 1) (h1H : A₁ᴴ = A₁) (h12 : A₁ * A₁ = 1) :
    (compressionIsometry L A₀ A₁)ᴴ * compressionIsometry L A₀ A₁ = 1 := by
  ext r c
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hterm : ∀ j : Fin (2 * L + 1),
      ∑ k : Fin d, (compressionIsometry L A₀ A₁)ᴴ r (j, k) *
          compressionIsometry L A₀ A₁ (j, k) c =
        ((pathWeight L j) ^ 2 : ℂ) * (1 : Matrix (Fin d) (Fin d) ℂ) r c := by
    intro j
    have hu := pathWordOp_unitary L A₀ A₁ h0H h02 h1H h12 j.1
    have hent := congrFun (congrFun hu r) c
    rw [Matrix.mul_apply] at hent
    calc
      ∑ k : Fin d, (compressionIsometry L A₀ A₁)ᴴ r (j, k) *
          compressionIsometry L A₀ A₁ (j, k) c
        = ∑ k : Fin d, ((pathWeight L j : ℂ) * (pathWeight L j : ℂ)) *
            ((pathWordOp L A₀ A₁ j.1)ᴴ r k * pathWordOp L A₀ A₁ j.1 k c) := by
            apply Finset.sum_congr rfl
            intro k _
            simp only [compressionIsometry, Matrix.conjTranspose_apply, Matrix.of_apply,
              star_mul', Complex.star_def, Complex.conj_ofReal]
            ring
      _ = ((pathWeight L j) ^ 2 : ℂ) * (1 : Matrix (Fin d) (Fin d) ℂ) r c := by
            rw [← Finset.mul_sum, hent]; ring
  simp_rw [hterm, ← Finset.sum_mul]
  have hsum : (∑ j : Fin (2 * L + 1), ((pathWeight L j) ^ 2 : ℂ)) = 1 := by
    exact_mod_cast pathWeight_sq_sum L hL
  rw [hsum, one_mul]

private lemma compressionPullback_one {d : ℕ} (L : ℕ) (A₀ A₁ : Matrix (Fin d) (Fin d) ℂ)
    (hL : 1 ≤ L) (h0H : A₀ᴴ = A₀) (h02 : A₀ * A₀ = 1) (h1H : A₁ᴴ = A₁) (h12 : A₁ * A₁ = 1) :
    compressionPullback L A₀ A₁ 1 = 1 := by
  unfold compressionPullback
  have hk : Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin (2 * L + 1)) (Fin (2 * L + 1)) ℂ)
      (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2 <;>
      simp [Matrix.kroneckerMap, Matrix.one_apply, h1, h2]
  rw [hk, Matrix.mul_one]
  exact compressionIsometry_isometry L A₀ A₁ hL h0H h02 h1H h12

private lemma compressionPullback_add_smul {d : ℕ} (L : ℕ) (A₀ A₁ : Matrix (Fin d) (Fin d) ℂ)
    (B C : Matrix (Fin (2 * L + 1)) (Fin (2 * L + 1)) ℂ) (α β : ℂ) :
    compressionPullback L A₀ A₁ (α • B + β • C) =
      α • compressionPullback L A₀ A₁ B + β • compressionPullback L A₀ A₁ C := by
  unfold compressionPullback
  have hlin : Matrix.kroneckerMap (· * ·) (α • B + β • C) (1 : Matrix (Fin d) (Fin d) ℂ) =
      α • Matrix.kroneckerMap (· * ·) B (1 : Matrix (Fin d) (Fin d) ℂ) +
      β • Matrix.kroneckerMap (· * ·) C (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    simp [Matrix.kroneckerMap, add_mul, mul_assoc]
  rw [hlin, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul]

private lemma compressionPullback_swap {d : ℕ} (L : ℕ) (A₀ A₁ : Matrix (Fin d) (Fin d) ℂ)
    (x : Bool) (hL : 1 ≤ L) (h0H : A₀ᴴ = A₀) (h02 : A₀ * A₀ = 1)
    (h1H : A₁ᴴ = A₁) (h12 : A₁ * A₁ = 1) :
    compressionPullback L A₀ A₁ (pathSwapMatrix L x) =
      (pathContrast L : ℂ) • (if x = false then A₀ else A₁) := by
  ext r c
  unfold compressionPullback
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  have hinner : ∀ i : Fin (2 * L + 1),
      ∑ k : Fin d, (compressionIsometry L A₀ A₁)ᴴ r (i, k) *
        ((Matrix.kroneckerMap (· * ·) (pathSwapMatrix L x) (1 : Matrix (Fin d) (Fin d) ℂ) *
          compressionIsometry L A₀ A₁) (i, k) c) =
      ∑ j : Fin (2 * L + 1),
        (pathSwapMatrix L x i j) * ((pathWeight L i : ℂ) * (pathWeight L j : ℂ)) *
          ((pathWordOp L A₀ A₁ i.1)ᴴ * pathWordOp L A₀ A₁ j.1) r c := by
    intro i
    have hmul : ∀ k : Fin d,
        (Matrix.kroneckerMap (· * ·) (pathSwapMatrix L x) (1 : Matrix (Fin d) (Fin d) ℂ) *
          compressionIsometry L A₀ A₁) (i, k) c =
        ∑ j : Fin (2 * L + 1), pathSwapMatrix L x i j *
          ((pathWeight L j : ℂ) * pathWordOp L A₀ A₁ j.1 k c) := by
      intro k
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single k]
      · simp [Matrix.kroneckerMap, Matrix.one_apply, compressionIsometry]
      · intro k' _ hk'
        simp [Matrix.kroneckerMap, Matrix.one_apply_ne (Ne.symm hk')]
      · intro h; exact absurd (Finset.mem_univ k) h
    simp_rw [hmul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    change star (compressionIsometry L A₀ A₁ (i, k) r) * _ = _
    simp only [compressionIsometry, Matrix.of_apply,
      star_mul', Complex.star_def, Complex.conj_ofReal]
    have hadj : (pathWordOp L A₀ A₁ i.1)ᴴ r k = (starRingEnd ℂ) (pathWordOp L A₀ A₁ i.1 k r) := rfl
    rw [hadj]
    ring
  simp_rw [hinner]
  -- Evaluate inner sum over j using edgePartner L x i
  have hpartner : ∀ i : Fin (2 * L + 1),
      ∑ j : Fin (2 * L + 1),
        pathSwapMatrix L x i j * ((pathWeight L i : ℂ) * (pathWeight L j : ℂ)) *
          ((pathWordOp L A₀ A₁ i.1)ᴴ * pathWordOp L A₀ A₁ j.1) r c =
      (if h : i.1 + 1 < 2 * L + 1 ∧ (i.1 % 2 == 1) = x then
        ((pathWeight L i : ℂ) * (pathWeight L ⟨i.1 + 1, h.1⟩ : ℂ)) *
          (if x = false then A₀ else A₁) r c
       else 0) +
      (if h : 0 < i.1 ∧ ((i.1 - 1) % 2 == 1) = x then
        ((pathWeight L ⟨i.1 - 1, by omega⟩ : ℂ) * (pathWeight L i : ℂ)) *
          (if x = false then A₀ else A₁) r c
       else 0) := by
    intro i
    simp_rw [pathSwapMatrix_eq_partner]
    cases hp : edgePartner L x i with
    | none =>
      have hno1 : ¬(i.1 + 1 < 2 * L + 1 ∧ (i.1 % 2 == 1) = x) := by
        rintro ⟨hlt, hx⟩
        unfold edgePartner at hp
        simp only [hx, ↓reduceIte, hlt, ↓reduceDIte] at hp
        cases hp
      have hno2 : ¬(0 < i.1 ∧ ((i.1 - 1) % 2 == 1) = x) := by
        rintro ⟨hpos, hx⟩
        unfold edgePartner at hp
        have hne : ¬((i.1 % 2 == 1) = x) := by cases x <;> simp_all <;> omega
        simp only [hne, ↓reduceIte, hpos, ↓reduceDIte] at hp
        cases hp
      simp only [hno1, hno2, ↓reduceDIte, add_zero]
      simp
    | some j =>
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, one_mul]
        unfold edgePartner at hp
        by_cases hx : (i.1 % 2 == 1) = x
        · simp only [hx, ↓reduceIte] at hp
          split_ifs at hp with hlt
          have hj : j = ⟨i.1 + 1, hlt⟩ := (Option.some.inj hp).symm
          subst hj
          have hno2 : ¬(0 < i.1 ∧ ((i.1 - 1) % 2 == 1) = x) := by
            rintro ⟨hpos, hx2⟩; cases x <;> simp_all <;> omega
          have hcond1 : i.1 + 1 < 2 * L + 1 ∧ (i.1 % 2 == 1) = x := ⟨hlt, hx⟩
          simp only [hcond1, hno2, ↓reduceDIte, add_zero]
          have hstep := (pathWordOp_adj_step L A₀ A₁ h0H h02 h1H h12 i.1).1
          rw [hstep]
          have hcond : (i.1 % 2 = 0) ↔ (x = false) := by cases x <;> simp_all
          simp [hcond]
        · simp only [hx, ↓reduceIte] at hp
          split_ifs at hp with hpos
          have hj : j = ⟨i.1 - 1, by omega⟩ := (Option.some.inj hp).symm
          subst hj
          have hx2 : ((i.1 - 1) % 2 == 1) = x := by cases x <;> simp_all <;> omega
          have hno1 : ¬(i.1 + 1 < 2 * L + 1 ∧ (i.1 % 2 == 1) = x) := by tauto
          have hcond2 : 0 < i.1 ∧ ((i.1 - 1) % 2 == 1) = x := ⟨hpos, hx2⟩
          simp only [hno1, ↓reduceDIte, zero_add]
          rw [dite_eq_left_of_eq_true (eq_true hcond2)]
          have hi_eq : (i.1 - 1) + 1 = i.1 := by omega
          have hstep := (pathWordOp_adj_step L A₀ A₁ h0H h02 h1H h12 (i.1 - 1)).2
          rw [hi_eq] at hstep
          rw [hstep]
          have hcond : ((i.1 - 1) % 2 = 0) ↔ (x = false) := by cases x <;> simp_all
          simp only [hcond]
          ring
      · intro b _ hbj; simp [hbj.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
  simp_rw [hpartner]
  rw [Finset.sum_add_distrib]
  -- Both sums equal ∑_{j : Fin (2L), color(j) = x} ν_j ν_{j+1} * A_x(r, c)
  have hS1 :
      ∑ i : Fin (2 * L + 1),
        (if h : i.1 + 1 < 2 * L + 1 ∧ (i.1 % 2 == 1) = x then
          ((pathWeight L i : ℂ) * (pathWeight L ⟨i.1 + 1, h.1⟩ : ℂ)) *
            (if x = false then A₀ else A₁) r c
         else 0) =
      ∑ j : Fin (2 * L),
        (if (j.1 % 2 == 1) = x then
          ((pathWeight L ⟨j.1, by omega⟩ : ℂ) * (pathWeight L ⟨j.1 + 1, by omega⟩ : ℂ)) *
            (if x = false then A₀ else A₁) r c
         else 0) := by
    rw [Fin.sum_univ_castSucc]
    have hlast : ¬((2 * L : ℕ) + 1 < 2 * L + 1 ∧ ((2 * L : ℕ) % 2 == 1) = x) := by omega
    simp only [Fin.val_last, hlast, ↓reduceDIte, add_zero]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Fin.val_castSucc]
    have hjlt : j.1 + 1 < 2 * L + 1 := by omega
    by_cases hx : (j.1 % 2 == 1) = x
    · have hc : j.1 + 1 < 2 * L + 1 ∧ (j.1 % 2 == 1) = x := ⟨hjlt, hx⟩
      rw [dite_eq_left_of_eq_true (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hx)]
      rfl
    · have hc : ¬(j.1 + 1 < 2 * L + 1 ∧ (j.1 % 2 == 1) = x) := by tauto
      rw [dite_eq_right_of_eq_false (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hx)]
  have hS2 :
      ∑ i : Fin (2 * L + 1),
        (if h : 0 < i.1 ∧ ((i.1 - 1) % 2 == 1) = x then
          ((pathWeight L ⟨i.1 - 1, by omega⟩ : ℂ) * (pathWeight L i : ℂ)) *
            (if x = false then A₀ else A₁) r c
         else 0) =
      ∑ j : Fin (2 * L),
        (if (j.1 % 2 == 1) = x then
          ((pathWeight L ⟨j.1, by omega⟩ : ℂ) * (pathWeight L ⟨j.1 + 1, by omega⟩ : ℂ)) *
            (if x = false then A₀ else A₁) r c
         else 0) := by
    rw [Fin.sum_univ_succ]
    have hfirst : ¬(0 < (0 : ℕ) ∧ ((0 - 1 : ℕ) % 2 == 1) = x) := by omega
    simp only [Fin.val_zero, hfirst, ↓reduceDIte, zero_add]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Fin.val_succ, Nat.add_sub_cancel]
    have hjpos : 0 < j.1 + 1 := Nat.succ_pos j.1
    by_cases hx : (j.1 % 2 == 1) = x
    · have hc : 0 < j.1 + 1 ∧ (j.1 % 2 == 1) = x := ⟨hjpos, hx⟩
      rw [dite_eq_left_of_eq_true (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hx)]
      rfl
    · have hc : ¬(0 < j.1 + 1 ∧ (j.1 % 2 == 1) = x) := by tauto
      rw [dite_eq_right_of_eq_false (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hx)]
  rw [hS1, hS2, ← two_mul]
  have hcs := path_color_sums_eq L hL
  have hsum_val :
      (2 : ℂ) * (∑ j : Fin (2 * L),
        if (j.1 % 2 == 1) = x then
          ((pathWeight L ⟨j.1, by omega⟩ : ℂ) * (pathWeight L ⟨j.1 + 1, by omega⟩ : ℂ)) *
            (if x = false then A₀ else A₁) r c
        else 0) =
      (pathContrast L : ℂ) * (if x = false then A₀ else A₁) r c := by
    have hfac :
        (∑ j : Fin (2 * L),
          if (j.1 % 2 == 1) = x then
            ((pathWeight L ⟨j.1, by omega⟩ : ℂ) * (pathWeight L ⟨j.1 + 1, by omega⟩ : ℂ)) *
              (if x = false then A₀ else A₁) r c
          else 0) =
        (∑ j : Fin (2 * L),
          if (j.1 % 2 == 1) = x then
            ((pathWeight L ⟨j.1, by omega⟩ * pathWeight L ⟨j.1 + 1, by omega⟩ : ℝ) : ℂ)
          else 0) * (if x = false then A₀ else A₁) r c := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp
    rw [hfac, ← mul_assoc]
    congr 1
    cases x
    · have h0 :
          (2 : ℂ) * (∑ j : Fin (2 * L),
            if (j.1 % 2 == 1) = false then
              ((pathWeight L ⟨j.1, by omega⟩ * pathWeight L ⟨j.1 + 1, by omega⟩ : ℝ) : ℂ)
            else 0) =
          ((2 * ∑ j : Fin (2 * L),
            if j.1 % 2 = 0 then
              pathWeight L ⟨j.1, by omega⟩ * pathWeight L ⟨j.1 + 1, by omega⟩
            else 0 : ℝ) : ℂ) := by
        push_cast
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        have : ((j.1 % 2 == 1) = false) ↔ (j.1 % 2 = 0) := by
          simp only [beq_eq_false_iff_ne]; omega
        by_cases hp : j.1 % 2 = 0 <;> simp [this, hp]
      rw [h0, hcs.1]
    · have h1 :
          (2 : ℂ) * (∑ j : Fin (2 * L),
            if (j.1 % 2 == 1) = true then
              ((pathWeight L ⟨j.1, by omega⟩ * pathWeight L ⟨j.1 + 1, by omega⟩ : ℝ) : ℂ)
            else 0) =
          ((2 * ∑ j : Fin (2 * L),
            if j.1 % 2 = 1 then
              pathWeight L ⟨j.1, by omega⟩ * pathWeight L ⟨j.1 + 1, by omega⟩
            else 0 : ℝ) : ℂ) := by
        push_cast
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        have : ((j.1 % 2 == 1) = true) ↔ (j.1 % 2 = 1) := by
          simp only [beq_iff_eq]
        by_cases hp : j.1 % 2 = 1 <;> simp [this, hp]
      rw [h1, hcs.2]
  simpa [Matrix.smul_apply] using hsum_val

private lemma c01_part5 (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 2) :
    1 - (pathContrast (compressionL δ)) ^ 2 =
      (Real.sin (Real.pi / (2 * (compressionL δ : ℝ) + 2))) ^ 2 ∧
    1 - (pathContrast (compressionL δ)) ^ 2 ≤ δ / 16 ∧
    (pathContrast (compressionL δ)) ^ 2 * (2 + δ) ≥ 2 + 3 * δ / 4 := by
  set L := compressionL δ
  set θ : ℝ := Real.pi / (2 * (L : ℝ) + 2)
  have h1 : 1 - (pathContrast L) ^ 2 = (Real.sin θ) ^ 2 := by
    unfold pathContrast
    have hsc := Real.sin_sq_add_cos_sq θ
    linarith
  have hL_ge : 2 * Real.pi / Real.sqrt δ ≤ (L : ℝ) := Nat.le_ceil _
  have hθ_nonneg : 0 ≤ θ := by simp only [θ]; positivity
  have hsin_nonneg : 0 ≤ Real.sin θ := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi hθ_nonneg
    have : (1 : ℝ) ≤ 2 * (L : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) L]
    exact div_le_self Real.pi_pos.le this
  have hsin_le : Real.sin θ ≤ θ := Real.sin_le hθ_nonneg
  have hθ_le : θ ≤ Real.sqrt δ / 4 := by
    have hden_pos : 0 < 2 * (L : ℝ) + 2 := by positivity
    rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 4)]
    have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
    have hmul : 2 * Real.pi ≤ (L : ℝ) * Real.sqrt δ := (div_le_iff₀ hsqrt_pos).mp hL_ge
    nlinarith
  have h2 : 1 - (pathContrast L) ^ 2 ≤ δ / 16 := by
    rw [h1]
    calc
      (Real.sin θ) ^ 2 ≤ θ ^ 2 := sq_le_sq' (by linarith) hsin_le
      _ ≤ (Real.sqrt δ / 4) ^ 2 := sq_le_sq' (by linarith) hθ_le
      _ = δ / 16 := by rw [div_pow, Real.sq_sqrt hδ.le]; norm_num
  have h3 : (pathContrast L) ^ 2 * (2 + δ) ≥ 2 + 3 * δ / 4 := by
    have hc2 : (pathContrast L) ^ 2 ≥ 1 - δ / 16 := by linarith
    nlinarith
  exact ⟨h1, h2, h3⟩

theorem c01_path_compression_and_pullback :
    (∀ {d : ℕ} (A S : Matrix (Fin d) (Fin d) ℂ),
        Aᴴ = A → Sᴴ = S → S * S = 1 - A * A → A * S = S * A →
        (dilationReflection A S)ᴴ = dilationReflection A S ∧
          dilationReflection A S * dilationReflection A S = 1) ∧
    (∀ (L : ℕ) (x : Bool), 1 ≤ L →
        (pathSwapMatrix L x)ᴴ = pathSwapMatrix L x ∧
          pathSwapMatrix L x * pathSwapMatrix L x * pathSwapMatrix L x = pathSwapMatrix L x ∧
          (1 - pathSwapMatrix L x * pathSwapMatrix L x).PosSemidef) ∧
    (∀ (L : ℕ), 1 ≤ L →
        (∑ j : Fin (2 * L + 1), (pathWeight L j) ^ 2 = 1) ∧
        (∀ j : Fin (2 * L + 1),
          pathWeight L ⟨2 * L - j.1, Nat.lt_succ_of_le (Nat.sub_le (2 * L) j.1)⟩ =
            pathWeight L j) ∧
        (pathWeightZ L (-1) = 0 ∧ pathWeightZ L ((2 * L + 1 : ℕ) : ℤ) = 0) ∧
        (∀ j : ℤ,
          pathWeightZ L (j - 1) + pathWeightZ L (j + 1) =
            2 * pathContrast L * pathWeightZ L j)) ∧
    (∀ {d : ℕ} (L : ℕ) (A₀ A₁ : Matrix (Fin d) (Fin d) ℂ), 1 ≤ L →
        A₀ᴴ = A₀ → A₀ * A₀ = 1 → A₁ᴴ = A₁ → A₁ * A₁ = 1 →
        (compressionIsometry L A₀ A₁)ᴴ * compressionIsometry L A₀ A₁ = 1 ∧
        compressionPullback L A₀ A₁ (pathSwapMatrix L false) = (pathContrast L : ℂ) • A₀ ∧
        compressionPullback L A₀ A₁ (pathSwapMatrix L true) = (pathContrast L : ℂ) • A₁ ∧
        (∀ a : ℝ,
          compressionPullback L A₀ A₁ (((2 : ℂ)⁻¹) • (1 + (a : ℂ) • pathSwapMatrix L false)) =
            ((2 : ℂ)⁻¹) • (1 + ((a * pathContrast L : ℝ) : ℂ) • A₀) ∧
          compressionPullback L A₀ A₁ (((2 : ℂ)⁻¹) • (1 + (a : ℂ) • pathSwapMatrix L true)) =
            ((2 : ℂ)⁻¹) • (1 + ((a * pathContrast L : ℝ) : ℂ) • A₁))) ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ 2 →
        1 - (pathContrast (compressionL δ)) ^ 2 =
          (Real.sin (Real.pi / (2 * (compressionL δ : ℝ) + 2))) ^ 2 ∧
        1 - (pathContrast (compressionL δ)) ^ 2 ≤ δ / 16 ∧
        (pathContrast (compressionL δ)) ^ 2 * (2 + δ) ≥ 2 + 3 * δ / 4) := by
  refine ⟨fun A S hAH hSH hS2 hAS => c01_part1 A S hAH hSH hS2 hAS,
    fun L x hL => c01_part2 L x hL,
    fun L hL => ⟨pathWeight_sq_sum L hL, pathWeight_rev L, pathWeightZ_boundary L,
      pathWeightZ_recurrence L⟩,
    ?_, fun δ hδ hδ2 => c01_part5 δ hδ hδ2⟩
  intro d L A₀ A₁ hL h0H h02 h1H h12
  have hiso := compressionIsometry_isometry L A₀ A₁ hL h0H h02 h1H h12
  have hp1 := compressionPullback_one L A₀ A₁ hL h0H h02 h1H h12
  have hp0 := compressionPullback_swap L A₀ A₁ false hL h0H h02 h1H h12
  have hpT := compressionPullback_swap L A₀ A₁ true hL h0H h02 h1H h12
  simp only [↓reduceIte, Bool.true_eq_false] at hp0 hpT
  refine ⟨hiso, hp0, hpT, fun a => ⟨?_, ?_⟩⟩
  · have hlin := compressionPullback_add_smul L A₀ A₁ 1 (pathSwapMatrix L false)
      ((2 : ℂ)⁻¹) (((2 : ℂ)⁻¹) * (a : ℂ))
    have harg : ((2 : ℂ)⁻¹) • (1 + (a : ℂ) • pathSwapMatrix L false) =
        ((2 : ℂ)⁻¹) • (1 : Matrix (Fin (2 * L + 1)) (Fin (2 * L + 1)) ℂ) +
          (((2 : ℂ)⁻¹) * (a : ℂ)) • pathSwapMatrix L false := by
      rw [smul_add, smul_smul]
    rw [harg, hlin, hp1, hp0, smul_add, smul_smul, smul_smul]
    congr 1; push_cast; rw [mul_assoc]
  · have hlin := compressionPullback_add_smul L A₀ A₁ 1 (pathSwapMatrix L true)
      ((2 : ℂ)⁻¹) (((2 : ℂ)⁻¹) * (a : ℂ))
    have harg : ((2 : ℂ)⁻¹) • (1 + (a : ℂ) • pathSwapMatrix L true) =
        ((2 : ℂ)⁻¹) • (1 : Matrix (Fin (2 * L + 1)) (Fin (2 * L + 1)) ℂ) +
          (((2 : ℂ)⁻¹) * (a : ℂ)) • pathSwapMatrix L true := by
      rw [smul_add, smul_smul]
    rw [harg, hlin, hp1, hpT, smul_add, smul_smul, smul_smul]
    congr 1; push_cast; rw [mul_assoc]

end CHSHDistillation
