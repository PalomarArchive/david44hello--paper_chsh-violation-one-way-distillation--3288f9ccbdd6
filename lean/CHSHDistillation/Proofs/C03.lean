-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CHSHDistillation.Core.FlaggedBell
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

/-!
# Proof of C03: Deterministic Flagged Bell Interface and Emergent Gaussian Cone (Section 3)
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace CHSHDistillation

private lemma trace_block2x2 {d : ℕ}
    (M00 M01 M10 M11 : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace (block2x2 M00 M01 M10 M11) = Matrix.trace M00 + Matrix.trace M11 := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two, block2x2,
    Matrix.of_apply]
  rfl

private lemma block2x2_mul' {d : ℕ}
    (A00 A01 A10 A11 B00 B01 B10 B11 : Matrix (Fin d) (Fin d) ℂ) :
    block2x2 A00 A01 A10 A11 * block2x2 B00 B01 B10 B11 =
      block2x2 (A00 * B00 + A01 * B10) (A00 * B01 + A01 * B11)
        (A10 * B00 + A11 * B10) (A10 * B01 + A11 * B11) := by
  ext ⟨i, r⟩ ⟨j, c⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [block2x2, Matrix.mul_apply]

private lemma c03_part1 {d : ℕ} (σ00 σ10 σ11 Z₀ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace (halfScoreOp Z₀ * block2x2 σ00 σ10ᴴ σ10 σ11) =
      ((2 * (Matrix.trace (Z₀ * σ10)).re : ℝ) : ℂ) := by
  unfold halfScoreOp
  rw [block2x2_mul', trace_block2x2]
  simp only [Matrix.zero_mul, zero_add, add_zero]
  have hconj : Matrix.trace (Z₀ᴴ * σ10ᴴ) = star (Matrix.trace (Z₀ * σ10)) := by
    rw [← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose, Matrix.trace_mul_comm]
  rw [hconj, Complex.star_def, Complex.add_conj]

private lemma c03_part2 {d : ℕ} (B₀ B₁ : Matrix (Fin d) (Fin d) ℂ) (α β : ℝ)
    (h0H : B₀ᴴ = B₀) (h1H : B₁ᴴ = B₁)
    (h0P : (1 - B₀ * B₀).PosSemidef) (h1P : (1 - B₁ * B₁).PosSemidef)
    (hab : α ^ 2 + β ^ 2 = 1) :
    let Z₀ := (α : ℂ) • B₀ - (β : ℂ) • (Complex.I • B₁)
    Z₀ * Z₀ᴴ + Z₀ᴴ * Z₀ =
      ((2 * α ^ 2 : ℝ) : ℂ) • (B₀ * B₀) + ((2 * β ^ 2 : ℝ) : ℂ) • (B₁ * B₁) ∧
    ((2 : ℂ) • 1 - (Z₀ * Z₀ᴴ + Z₀ᴴ * Z₀)).PosSemidef := by
  intro Z₀
  have hZH : Z₀ᴴ = (α : ℂ) • B₀ + (β : ℂ) • (Complex.I • B₁) := by
    simp only [Z₀, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, h0H, h1H,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_smul, smul_neg, sub_neg_eq_add]
  have hid : Z₀ * Z₀ᴴ + Z₀ᴴ * Z₀ =
      ((2 * α ^ 2 : ℝ) : ℂ) • (B₀ * B₀) + ((2 * β ^ 2 : ℝ) : ℂ) • (B₁ * B₁) := by
    rw [hZH]
    ext r c
    simp only [Z₀, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
      smul_eq_mul]
    have hterm : ∀ k : Fin d,
        ((α : ℂ) * B₀ r k - (β : ℂ) * (Complex.I * B₁ r k)) *
          ((α : ℂ) * B₀ k c + (β : ℂ) * (Complex.I * B₁ k c)) +
        ((α : ℂ) * B₀ r k + (β : ℂ) * (Complex.I * B₁ r k)) *
          ((α : ℂ) * B₀ k c - (β : ℂ) * (Complex.I * B₁ k c)) =
        ((2 * α ^ 2 : ℝ) : ℂ) * (B₀ r k * B₀ k c) +
          ((2 * β ^ 2 : ℝ) : ℂ) * (B₁ r k * B₁ k c) := by
      intro k
      push_cast
      linear_combination -2 * (β : ℂ) ^ 2 * B₁ r k * B₁ k c * Complex.I_sq
    simp_rw [← Finset.sum_add_distrib, hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine ⟨hid, ?_⟩
  rw [hid]
  have hdecomp :
      (2 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        (((2 * α ^ 2 : ℝ) : ℂ) • (B₀ * B₀) + ((2 * β ^ 2 : ℝ) : ℂ) • (B₁ * B₁)) =
      ((2 * α ^ 2 : ℝ) : ℂ) • (1 - B₀ * B₀) + ((2 * β ^ 2 : ℝ) : ℂ) • (1 - B₁ * B₁) := by
    ext r c
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have habC : ((α : ℂ) ^ 2 + (β : ℂ) ^ 2) = 1 := by exact_mod_cast hab
    push_cast
    linear_combination 2 * (1 : Matrix (Fin d) (Fin d) ℂ) r c * habC.symm
  rw [hdecomp]
  have hα_nn : (0 : ℂ) ≤ ((2 * α ^ 2 : ℝ) : ℂ) := by
    rw [Complex.zero_le_real]; positivity
  have hβ_nn : (0 : ℂ) ≤ ((2 * β ^ 2 : ℝ) : ℂ) := by
    rw [Complex.zero_le_real]; positivity
  exact (h0P.smul hα_nn).add (h1P.smul hβ_nn)

private lemma c03_part3 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliAverage M = (((2 : ℂ)⁻¹) * Matrix.trace M) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliAverage, pauliI, pauliZ, pauliX, pauliY, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply]
  · linear_combination (-1 / 4 : ℂ) * M 1 1 * Complex.I_sq
  · linear_combination M 1 0 * Complex.I_sq
  · linear_combination M 0 1 * Complex.I_sq
  · linear_combination (-1 / 4 : ℂ) * M 0 0 * Complex.I_sq

private lemma blockDiag4_mul {d : ℕ}
    (A0 A1 A2 A3 B0 B1 B2 B3 : Matrix (Fin d) (Fin d) ℂ) :
    blockDiag4 A0 A1 A2 A3 * blockDiag4 B0 B1 B2 B3 =
      blockDiag4 (A0 * B0) (A1 * B1) (A2 * B2) (A3 * B3) := by
  ext ⟨i, r⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      fin_cases i <;> simp [blockDiag4, Matrix.mul_apply]
    · simp [blockDiag4, hij]
  · intro k _ hki
    simp [blockDiag4, Ne.symm hki]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma blockDiag4_conjTranspose {d : ℕ}
    (A0 A1 A2 A3 : Matrix (Fin d) (Fin d) ℂ) :
    (blockDiag4 A0 A1 A2 A3)ᴴ = blockDiag4 A0ᴴ A1ᴴ A2ᴴ A3ᴴ := by
  ext ⟨i, r⟩ ⟨j, c⟩
  by_cases hij : i = j
  · subst hij
    fin_cases i <;> simp [blockDiag4, Matrix.conjTranspose_apply]
  · simp [blockDiag4, Matrix.conjTranspose_apply, hij, Ne.symm hij]

private lemma trace_blockDiag4 {d : ℕ}
    (A0 A1 A2 A3 : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace (blockDiag4 A0 A1 A2 A3) =
      Matrix.trace A0 + Matrix.trace A1 + Matrix.trace A2 + Matrix.trace A3 := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_four, blockDiag4,
    Matrix.of_apply, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two]

private lemma flagParitySwap_conj_blockDiag4 {d : ℕ}
    (A0 A1 A2 A3 : Matrix (Fin d) (Fin d) ℂ) :
    flagParitySwap d * blockDiag4 A0 A1 A2 A3 * flagParitySwap d =
      blockDiag4 A1 A0 A3 A2 := by
  have hmulL : ∀ (M0 M1 M2 M3 : Matrix (Fin d) (Fin d) ℂ) (i j : Fin 4) (r c : Fin d),
      (flagParitySwap d * blockDiag4 M0 M1 M2 M3) (i, r) (j, c) =
        blockDiag4 M0 M1 M2 M3 (⟨match i.1 with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2,
          by fin_cases i <;> decide⟩, r) (j, c) := by
    intro M0 M1 M2 M3 i j r c
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    fin_cases i <;> fin_cases j <;>
      simp [flagParitySwap, blockDiag4]
  ext ⟨i, r⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [hmulL]
  fin_cases i <;> fin_cases j <;>
    simp [flagParitySwap, Fin.sum_univ_four, blockDiag4]

private lemma c03_part4 {d : ℕ} (σ00 σ10 σ11 Z₀ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace (flaggedRho0 σ00 σ11 * flaggedZ' Z₀) = 0 ∧
    Matrix.trace (flaggedZ' Z₀ * flaggedC' σ10) =
      ((2 * (Matrix.trace (Z₀ * σ10)).re : ℝ) : ℂ) ∧
    (flagParitySwap d)ᴴ = flagParitySwap d ∧
    flagParitySwap d * flagParitySwap d = 1 ∧
    flagParitySwap d * flaggedRho0 σ00 σ11 * (flagParitySwap d)ᴴ = flaggedRho0 σ00 σ11 ∧
    flagParitySwap d * flaggedC' σ10 * (flagParitySwap d)ᴴ = -(flaggedC' σ10) ∧
    (flagParitySwap d)ᴴ * flaggedZ' Z₀ * flagParitySwap d = -(flaggedZ' Z₀) := by
  have hJ_H : (flagParitySwap d)ᴴ = flagParitySwap d := by
    ext ⟨i, r⟩ ⟨j, c⟩
    fin_cases i <;> fin_cases j <;>
      simp [flagParitySwap, Matrix.conjTranspose_apply, eq_comm]
  have hJ2 : flagParitySwap d * flagParitySwap d = 1 := by
    have h1 := flagParitySwap_conj_blockDiag4 (1 : Matrix (Fin d) (Fin d) ℂ) 1 1 1
    have hbd : blockDiag4 (1 : Matrix (Fin d) (Fin d) ℂ) 1 1 1 = 1 := by
      ext ⟨i, r⟩ ⟨j, c⟩
      fin_cases i <;> fin_cases j <;> simp [blockDiag4, Matrix.one_apply]
    rw [hbd, Matrix.mul_one] at h1
    exact h1
  refine ⟨?_, ?_, hJ_H, hJ2, ?_, ?_, ?_⟩
  · unfold flaggedRho0 flaggedZ'
    rw [Matrix.smul_mul, Matrix.trace_smul, blockDiag4_mul, trace_blockDiag4]
    simp only [Matrix.mul_neg, Matrix.trace_neg]
    ring
  · unfold flaggedZ' flaggedC'
    rw [Matrix.mul_smul, Matrix.trace_smul, blockDiag4_mul, trace_blockDiag4]
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, smul_eq_mul]
    have hconj : Matrix.trace (Z₀ᴴ * σ10ᴴ) = star (Matrix.trace (Z₀ * σ10)) := by
      rw [← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose, Matrix.trace_mul_comm]
    rw [hconj, Complex.star_def]
    have hac := Complex.add_conj (Matrix.trace (Z₀ * σ10))
    push_cast at hac ⊢
    linear_combination hac
  · rw [hJ_H]
    unfold flaggedRho0
    rw [Matrix.mul_smul, Matrix.smul_mul, flagParitySwap_conj_blockDiag4]
  · rw [hJ_H]
    unfold flaggedC'
    rw [Matrix.mul_smul, Matrix.smul_mul, flagParitySwap_conj_blockDiag4]
    ext ⟨i, r⟩ ⟨j, c⟩
    fin_cases i <;> fin_cases j <;> simp [blockDiag4]
  · rw [hJ_H]
    unfold flaggedZ'
    rw [flagParitySwap_conj_blockDiag4]
    ext ⟨i, r⟩ ⟨j, c⟩
    fin_cases i <;> fin_cases j <;> simp [blockDiag4]

/-- Spectral square root factorization `A = Mᴴ * M` for any finite-dimensional PSD matrix `A`. -/
private lemma posSemidef_exists_factor {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∃ M : Matrix n n ℂ, A = Mᴴ * M := by
  let U : Matrix n n ℂ := hA.1.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal (fun i => (Real.sqrt (hA.1.eigenvalues i) : ℂ))
  refine ⟨D * Uᴴ, ?_⟩
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hDH : Dᴴ = D := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  rw [hDH]
  have hDD : D * D = Matrix.diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) := by
    ext i j
    rw [Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
      exact_mod_cast Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
    · simp [hij]
  calc
    A = (hA.1.eigenvectorUnitary : Matrix n n ℂ) *
          Matrix.diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) *
          (hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
        simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.1.spectral_theorem
    _ = U * (D * D) * Uᴴ := by rw [hDD]
    _ = U * D * (D * Uᴴ) := by simp [Matrix.mul_assoc]

private lemma frobenius_trace_re {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℂ) :
    (Matrix.trace (Xᴴ * X)).re = ∑ r : m, ∑ c : n, ‖X r c‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro c _
  have h1 : (star (X r c) * X r c) = ((‖X r c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [h1, Complex.ofReal_re]

private lemma c03_part5 {d : ℕ} (σ00 σ10 σ11 Z₀ : Matrix (Fin d) (Fin d) ℂ)
    (hPSD : (block2x2 σ00 σ10ᴴ σ10 σ11).PosSemidef)
    (hTr : Matrix.trace (block2x2 σ00 σ10ᴴ σ10 σ11) = 1) :
    let g := (Matrix.trace (flaggedZ' Z₀ * flaggedC' σ10)).re
    let a₀ := (Matrix.trace (flaggedRho0 σ00 σ11 * (flaggedZ' Z₀ * (flaggedZ' Z₀)ᴴ))).re
    let b₀ := (Matrix.trace (flaggedRho0 σ00 σ11 * ((flaggedZ' Z₀)ᴴ * flaggedZ' Z₀))).re
    0 ≤ b₀ ∧ g ^ 2 ≤ a₀ ∧
    (((2 : ℂ) • 1 - (Z₀ * Z₀ᴴ + Z₀ᴴ * Z₀)).PosSemidef → a₀ + b₀ ≤ 2) := by
  intro g a₀ b₀
  obtain ⟨M, hM⟩ := posSemidef_exists_factor hPSD
  let X0 : Matrix (Fin 2 × Fin d) (Fin d) ℂ := Matrix.of fun r c => M r (0, c)
  let X1 : Matrix (Fin 2 × Fin d) (Fin d) ℂ := Matrix.of fun r c => M r (1, c)
  have hσ00 : σ00 = X0ᴴ * X0 := by
    ext i j
    have := congrFun (congrFun hM (0, i)) (0, j)
    simpa [block2x2, Matrix.mul_apply, X0] using this
  have hσ11 : σ11 = X1ᴴ * X1 := by
    ext i j
    have := congrFun (congrFun hM (1, i)) (1, j)
    simpa [block2x2, Matrix.mul_apply, X1] using this
  have hσ10 : σ10 = X1ᴴ * X0 := by
    ext i j
    have := congrFun (congrFun hM (1, i)) (0, j)
    simpa [block2x2, Matrix.mul_apply, X0, X1] using this
  -- Express a₀ and b₀ as Frobenius norms
  have ha0_eq :
      a₀ = (Matrix.trace ((X0 * Z₀)ᴴ * (X0 * Z₀))).re +
           (Matrix.trace ((X1 * Z₀ᴴ)ᴴ * (X1 * Z₀ᴴ))).re := by
    have htr : Matrix.trace (flaggedRho0 σ00 σ11 * (flaggedZ' Z₀ * (flaggedZ' Z₀)ᴴ)) =
        Matrix.trace (σ00 * (Z₀ * Z₀ᴴ)) + Matrix.trace (σ11 * (Z₀ᴴ * Z₀)) := by
      unfold flaggedRho0 flaggedZ'
      rw [blockDiag4_conjTranspose, blockDiag4_mul, Matrix.smul_mul, Matrix.trace_smul,
        blockDiag4_mul, trace_blockDiag4]
      simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose,
        Matrix.neg_mul, Matrix.mul_neg, neg_neg, smul_eq_mul]
      ring
    have ht0 : Matrix.trace (σ00 * (Z₀ * Z₀ᴴ)) = Matrix.trace ((X0 * Z₀)ᴴ * (X0 * Z₀)) := by
      rw [hσ00, Matrix.conjTranspose_mul]
      calc
        Matrix.trace (X0ᴴ * X0 * (Z₀ * Z₀ᴴ)) = Matrix.trace (Z₀ᴴ * (X0ᴴ * X0 * Z₀)) := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = Matrix.trace (Z₀ᴴ * X0ᴴ * (X0 * Z₀)) := by simp [Matrix.mul_assoc]
    have ht1 : Matrix.trace (σ11 * (Z₀ᴴ * Z₀)) = Matrix.trace ((X1 * Z₀ᴴ)ᴴ * (X1 * Z₀ᴴ)) := by
      rw [hσ11, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc
        Matrix.trace (X1ᴴ * X1 * (Z₀ᴴ * Z₀)) = Matrix.trace (Z₀ * (X1ᴴ * X1 * Z₀ᴴ)) := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = Matrix.trace (Z₀ * X1ᴴ * (X1 * Z₀ᴴ)) := by simp [Matrix.mul_assoc]
    simp only [a₀, htr, ht0, ht1, Complex.add_re]
  have hb0_eq :
      b₀ = (Matrix.trace ((X0 * Z₀ᴴ)ᴴ * (X0 * Z₀ᴴ))).re +
           (Matrix.trace ((X1 * Z₀)ᴴ * (X1 * Z₀))).re := by
    have htr : Matrix.trace (flaggedRho0 σ00 σ11 * ((flaggedZ' Z₀)ᴴ * flaggedZ' Z₀)) =
        Matrix.trace (σ00 * (Z₀ᴴ * Z₀)) + Matrix.trace (σ11 * (Z₀ * Z₀ᴴ)) := by
      unfold flaggedRho0 flaggedZ'
      rw [blockDiag4_conjTranspose, blockDiag4_mul, Matrix.smul_mul, Matrix.trace_smul,
        blockDiag4_mul, trace_blockDiag4]
      simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose,
        Matrix.neg_mul, Matrix.mul_neg, neg_neg, smul_eq_mul]
      ring
    have ht0 : Matrix.trace (σ00 * (Z₀ᴴ * Z₀)) = Matrix.trace ((X0 * Z₀ᴴ)ᴴ * (X0 * Z₀ᴴ)) := by
      rw [hσ00, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc
        Matrix.trace (X0ᴴ * X0 * (Z₀ᴴ * Z₀)) = Matrix.trace (Z₀ * (X0ᴴ * X0 * Z₀ᴴ)) := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = Matrix.trace (Z₀ * X0ᴴ * (X0 * Z₀ᴴ)) := by simp [Matrix.mul_assoc]
    have ht1 : Matrix.trace (σ11 * (Z₀ * Z₀ᴴ)) = Matrix.trace ((X1 * Z₀)ᴴ * (X1 * Z₀)) := by
      rw [hσ11, Matrix.conjTranspose_mul]
      calc
        Matrix.trace (X1ᴴ * X1 * (Z₀ * Z₀ᴴ)) = Matrix.trace (Z₀ᴴ * (X1ᴴ * X1 * Z₀)) := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = Matrix.trace (Z₀ᴴ * X1ᴴ * (X1 * Z₀)) := by simp [Matrix.mul_assoc]
    simp only [b₀, htr, ht0, ht1, Complex.add_re]
  have hb0_nn : 0 ≤ b₀ := by
    rw [hb0_eq, frobenius_trace_re, frobenius_trace_re]
    positivity
  -- Trace = 1 gives ∑‖X0‖² + ∑‖X1‖² = 1
  have hnormX :
      (∑ r : Fin 2 × Fin d, ∑ c : Fin d, ‖X0 r c‖ ^ 2) +
      (∑ r : Fin 2 × Fin d, ∑ c : Fin d, ‖X1 r c‖ ^ 2) = 1 := by
    rw [← frobenius_trace_re, ← frobenius_trace_re, ← hσ00, ← hσ11, ← Complex.add_re,
      ← trace_block2x2 σ00 σ10ᴴ σ10 σ11, hTr]
    simp
  -- Express g as sum of inner products and apply Cauchy-Schwarz
  have hg_sq : g ^ 2 ≤ a₀ := by
    have hg_eq : g = (Matrix.trace (X1ᴴ * (X0 * Z₀))).re + (Matrix.trace (X0ᴴ * (X1 * Z₀ᴴ))).re := by
      have h4 := (c03_part4 σ00 σ10 σ11 Z₀).2.1
      have h1 : Matrix.trace (Z₀ * σ10) = Matrix.trace (X1ᴴ * (X0 * Z₀)) := by
        rw [hσ10, Matrix.trace_mul_comm, Matrix.mul_assoc]
      have h2 : (Matrix.trace (X0ᴴ * (X1 * Z₀ᴴ))).re = (Matrix.trace (X1ᴴ * (X0 * Z₀))).re := by
        have hc : Matrix.trace (X0ᴴ * (X1 * Z₀ᴴ)) = star (Matrix.trace (X1ᴴ * (X0 * Z₀))) := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm,
            Matrix.mul_assoc X1 Z₀ᴴ X0ᴴ, Matrix.trace_mul_comm]
        rw [hc, Complex.star_def, Complex.conj_re]
      have hg0 : g = 2 * (Matrix.trace (Z₀ * σ10)).re := by
        simpa [g] using congrArg Complex.re h4
      rw [hg0, h1, h2]; ring
    have hinner_bound : ∀ (U V : Matrix (Fin 2 × Fin d) (Fin d) ℂ),
        |(Matrix.trace (Uᴴ * V)).re| ≤
          ∑ r : Fin 2 × Fin d, ∑ c : Fin d, ‖U r c‖ * ‖V r c‖ := by
      intro U V
      calc
        |(Matrix.trace (Uᴴ * V)).re| ≤ ‖Matrix.trace (Uᴴ * V)‖ := Complex.abs_re_le_norm _
        _ = ‖∑ c : Fin d, ∑ r : Fin 2 × Fin d, star (U r c) * V r c‖ := by
            simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
        _ ≤ ∑ c : Fin d, ‖∑ r : Fin 2 × Fin d, star (U r c) * V r c‖ := norm_sum_le _ _
        _ ≤ ∑ c : Fin d, ∑ r : Fin 2 × Fin d, ‖star (U r c) * V r c‖ :=
            Finset.sum_le_sum fun c _ => norm_sum_le _ _
        _ = ∑ r : Fin 2 × Fin d, ∑ c : Fin d, ‖U r c‖ * ‖V r c‖ := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro r _
            apply Finset.sum_congr rfl; intro c _
            simp
    have hg_abs : |g| ≤
        (∑ p : (Fin 2 × Fin d) × Fin d, ‖X1 p.1 p.2‖ * ‖(X0 * Z₀) p.1 p.2‖) +
        (∑ p : (Fin 2 × Fin d) × Fin d, ‖X0 p.1 p.2‖ * ‖(X1 * Z₀ᴴ) p.1 p.2‖) := by
      rw [hg_eq]
      calc
        |(Matrix.trace (X1ᴴ * (X0 * Z₀))).re + (Matrix.trace (X0ᴴ * (X1 * Z₀ᴴ))).re|
          ≤ |(Matrix.trace (X1ᴴ * (X0 * Z₀))).re| + |(Matrix.trace (X0ᴴ * (X1 * Z₀ᴴ))).re| :=
            abs_add_le _ _
        _ ≤ (∑ r, ∑ c, ‖X1 r c‖ * ‖(X0 * Z₀) r c‖) +
            (∑ r, ∑ c, ‖X0 r c‖ * ‖(X1 * Z₀ᴴ) r c‖) :=
            add_le_add (hinner_bound _ _) (hinner_bound _ _)
        _ = _ := by simp [Fintype.sum_prod_type]
    -- Combine into one Sum over Sum-type and apply Finset.sum_mul_sq_le_sq_mul_sq
    let ι := ((Fin 2 × Fin d) × Fin d) ⊕ ((Fin 2 × Fin d) × Fin d)
    let f : ι → ℝ := fun
      | Sum.inl p => ‖X1 p.1 p.2‖
      | Sum.inr p => ‖X0 p.1 p.2‖
    let hfun : ι → ℝ := fun
      | Sum.inl p => ‖(X0 * Z₀) p.1 p.2‖
      | Sum.inr p => ‖(X1 * Z₀ᴴ) p.1 p.2‖
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) f hfun
    have hsum_fh : ∑ x : ι, f x * hfun x =
        (∑ p : (Fin 2 × Fin d) × Fin d, ‖X1 p.1 p.2‖ * ‖(X0 * Z₀) p.1 p.2‖) +
        (∑ p : (Fin 2 × Fin d) × Fin d, ‖X0 p.1 p.2‖ * ‖(X1 * Z₀ᴴ) p.1 p.2‖) := by
      simp [ι, f, hfun, Fintype.sum_sum_type]
    have hsum_f2 : ∑ x : ι, f x ^ 2 = 1 := by
      rw [Fintype.sum_sum_type]
      simp only [f]
      rw [Fintype.sum_prod_type (f := fun p : (Fin 2 × Fin d) × Fin d => ‖X1 p.1 p.2‖ ^ 2),
        Fintype.sum_prod_type (f := fun p : (Fin 2 × Fin d) × Fin d => ‖X0 p.1 p.2‖ ^ 2)]
      linarith [hnormX]
    have hsum_h2 : ∑ x : ι, hfun x ^ 2 = a₀ := by
      rw [ha0_eq, frobenius_trace_re, frobenius_trace_re]
      simp [ι, hfun, Fintype.sum_sum_type, Fintype.sum_prod_type]
    rw [hsum_fh, hsum_f2, hsum_h2, one_mul] at hcs
    calc
      g ^ 2 = |g| ^ 2 := (sq_abs g).symm
      _ ≤ ((∑ p : (Fin 2 × Fin d) × Fin d, ‖X1 p.1 p.2‖ * ‖(X0 * Z₀) p.1 p.2‖) +
           (∑ p : (Fin 2 × Fin d) × Fin d, ‖X0 p.1 p.2‖ * ‖(X1 * Z₀ᴴ) p.1 p.2‖)) ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg g]) hg_abs
      _ ≤ a₀ := hcs
  refine ⟨hb0_nn, hg_sq, ?_⟩
  intro hZ2
  obtain ⟨N, hN⟩ := posSemidef_exists_factor hZ2
  have hsum_ab : a₀ + b₀ =
      (Matrix.trace ((σ00 + σ11) * (Z₀ * Z₀ᴴ + Z₀ᴴ * Z₀))).re := by
    have hta : Matrix.trace (flaggedRho0 σ00 σ11 * (flaggedZ' Z₀ * (flaggedZ' Z₀)ᴴ)) =
        Matrix.trace (σ00 * (Z₀ * Z₀ᴴ)) + Matrix.trace (σ11 * (Z₀ᴴ * Z₀)) := by
      unfold flaggedRho0 flaggedZ'
      rw [blockDiag4_conjTranspose, blockDiag4_mul, Matrix.smul_mul, Matrix.trace_smul,
        blockDiag4_mul, trace_blockDiag4]
      simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose,
        Matrix.neg_mul, Matrix.mul_neg, neg_neg, smul_eq_mul]
      ring
    have htb : Matrix.trace (flaggedRho0 σ00 σ11 * ((flaggedZ' Z₀)ᴴ * flaggedZ' Z₀)) =
        Matrix.trace (σ00 * (Z₀ᴴ * Z₀)) + Matrix.trace (σ11 * (Z₀ * Z₀ᴴ)) := by
      unfold flaggedRho0 flaggedZ'
      rw [blockDiag4_conjTranspose, blockDiag4_mul, Matrix.smul_mul, Matrix.trace_smul,
        blockDiag4_mul, trace_blockDiag4]
      simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose,
        Matrix.neg_mul, Matrix.mul_neg, neg_neg, smul_eq_mul]
      ring
    simp only [a₀, b₀, hta, htb, ← Complex.add_re]
    congr 1
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_add]
    ring
  have hdiff : 2 - (a₀ + b₀) =
      (Matrix.trace ((N * X0ᴴ)ᴴ * (N * X0ᴴ))).re +
      (Matrix.trace ((N * X1ᴴ)ᴴ * (N * X1ᴴ))).re := by
    have h2eq : (2 : ℂ) = Matrix.trace ((σ00 + σ11) * ((2 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))) := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_add,
        ← trace_block2x2 σ00 σ10ᴴ σ10 σ11, hTr]
      simp
    have hrem : Matrix.trace ((σ00 + σ11) * ((2 : ℂ) • 1 - (Z₀ * Z₀ᴴ + Z₀ᴴ * Z₀))) =
        Matrix.trace ((N * X0ᴴ)ᴴ * (N * X0ᴴ)) + Matrix.trace ((N * X1ᴴ)ᴴ * (N * X1ᴴ)) := by
      rw [hN, hσ00, hσ11, Matrix.add_mul, Matrix.trace_add]
      congr 1
      · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        calc
          Matrix.trace (X0ᴴ * X0 * (Nᴴ * N)) = Matrix.trace (X0 * (Nᴴ * N) * X0ᴴ) := by
            rw [Matrix.mul_assoc X0ᴴ X0 (Nᴴ * N), Matrix.trace_mul_comm, Matrix.mul_assoc]
          _ = Matrix.trace (X0 * Nᴴ * (N * X0ᴴ)) := by simp [Matrix.mul_assoc]
      · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        calc
          Matrix.trace (X1ᴴ * X1 * (Nᴴ * N)) = Matrix.trace (X1 * (Nᴴ * N) * X1ᴴ) := by
            rw [Matrix.mul_assoc X1ᴴ X1 (Nᴴ * N), Matrix.trace_mul_comm, Matrix.mul_assoc]
          _ = Matrix.trace (X1 * Nᴴ * (N * X1ᴴ)) := by simp [Matrix.mul_assoc]
    rw [hsum_ab, ← Complex.add_re, ← hrem, Matrix.mul_sub, Matrix.trace_sub, ← h2eq]
    simp
  have hnn : 0 ≤ 2 - (a₀ + b₀) := by
    rw [hdiff, frobenius_trace_re, frobenius_trace_re]
    positivity
  linarith

private lemma c03_part6 (γ g a₀ b₀ : ℝ) (hγ : 0 < γ) (hγ_le : γ ≤ 2 * Real.sqrt 2 - 2)
    (hg : g ≥ 1 + γ / 2) (hg2 : g ^ 2 ≤ a₀) (hb0 : 0 ≤ b₀) (hab : a₀ + b₀ ≤ 2) :
    0 < bellH γ ∧ bellH γ ≤ 1 ∧
    bellD0 a₀ b₀ ≥ 2 * g ^ 2 - 2 ∧
    bellD0 a₀ b₀ ≥ bellH γ * g ^ 2 ∧
    bellD0 a₀ b₀ ≥ bellH γ ∧
    0 < bellTau g a₀ b₀ ∧
    |1 - bellTau g a₀ b₀| ≤ bellY g a₀ b₀ ∧
    bellY g a₀ b₀ / bellTau g a₀ b₀ ≤ 1 - bellH γ := by
  have h1γ_gt : 1 < 1 + γ / 2 := by linarith
  have h1γ_pos : 0 < 1 + γ / 2 := by linarith
  have h1γ_sq_gt : 1 < (1 + γ / 2) ^ 2 := by nlinarith
  have h1γ_sq_le2 : (1 + γ / 2) ^ 2 ≤ 2 := by
    have hle : 1 + γ / 2 ≤ Real.sqrt 2 := by linarith
    have hsq := sq_le_sq' (by linarith) hle
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  have hh_pos : 0 < bellH γ := by
    unfold bellH
    have : 2 / (1 + γ / 2) ^ 2 < 2 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    linarith
  have hh_le : bellH γ ≤ 1 := by
    unfold bellH
    have : 1 ≤ 2 / (1 + γ / 2) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hg_pos : 1 < g := by linarith
  have hg2_gt : 1 < g ^ 2 := by nlinarith
  have hd0_1 : bellD0 a₀ b₀ ≥ 2 * g ^ 2 - 2 := by
    unfold bellD0; linarith
  have hd0_2 : bellD0 a₀ b₀ ≥ bellH γ * g ^ 2 := by
    have hdiv : 2 / g ^ 2 ≤ 2 / (1 + γ / 2) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have hmul : (2 - 2 / (1 + γ / 2) ^ 2) * g ^ 2 ≤ (2 - 2 / g ^ 2) * g ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hsimp : (2 - 2 / g ^ 2) * g ^ 2 = 2 * g ^ 2 - 2 := by
      field_simp [ne_of_gt (by positivity : (0 : ℝ) < g ^ 2)]
    unfold bellH; linarith
  have hd0_3 : bellD0 a₀ b₀ ≥ bellH γ := by nlinarith
  have hd0_pos : 0 < a₀ - b₀ := by unfold bellD0 at hd0_3; linarith
  have htau_pos : 0 < bellTau g a₀ b₀ := by
    unfold bellTau; exact div_pos (by positivity) hd0_pos
  have hcone : |1 - bellTau g a₀ b₀| ≤ bellY g a₀ b₀ := by
    rw [abs_le]
    unfold bellTau bellY
    have h1 : (a₀ + b₀ - g ^ 2) / (a₀ - b₀) - (1 - g ^ 2 / (a₀ - b₀)) = 2 * b₀ / (a₀ - b₀) := by
      field_simp [ne_of_gt hd0_pos]; ring
    have h2 : (a₀ + b₀ - g ^ 2) / (a₀ - b₀) - (g ^ 2 / (a₀ - b₀) - 1) =
        2 * (a₀ - g ^ 2) / (a₀ - b₀) := by
      field_simp [ne_of_gt hd0_pos]; ring
    have hp1 : 0 ≤ 2 * b₀ / (a₀ - b₀) := div_nonneg (by linarith) hd0_pos.le
    have hp2 : 0 ≤ 2 * (a₀ - g ^ 2) / (a₀ - b₀) := div_nonneg (by linarith) hd0_pos.le
    constructor <;> linarith
  have hratio : bellY g a₀ b₀ / bellTau g a₀ b₀ ≤ 1 - bellH γ := by
    unfold bellY bellTau bellH
    have hr : (a₀ + b₀ - g ^ 2) / (a₀ - b₀) / (g ^ 2 / (a₀ - b₀)) = (a₀ + b₀) / g ^ 2 - 1 := by
      field_simp [ne_of_gt hd0_pos, ne_of_gt (by positivity : (0 : ℝ) < g ^ 2)]
    rw [hr]
    have hdiv1 : (a₀ + b₀) / g ^ 2 ≤ 2 / g ^ 2 :=
      div_le_div_of_nonneg_right hab (by positivity)
    have hdiv2 : 2 / g ^ 2 ≤ 2 / (1 + γ / 2) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    linarith
  exact ⟨hh_pos, hh_le, hd0_1, hd0_2, hd0_3, htau_pos, hcone, hratio⟩

theorem c03_flagged_bell_interface_and_gaussian_cone :
    (∀ {d : ℕ} (σ00 σ10 σ11 Z₀ : Matrix (Fin d) (Fin d) ℂ),
        Matrix.trace (halfScoreOp Z₀ * block2x2 σ00 σ10ᴴ σ10 σ11) =
          ((2 * (Matrix.trace (Z₀ * σ10)).re : ℝ) : ℂ)) ∧
    (∀ {d : ℕ} (B₀ B₁ : Matrix (Fin d) (Fin d) ℂ) (α β : ℝ),
        B₀ᴴ = B₀ → B₁ᴴ = B₁ →
        (1 - B₀ * B₀).PosSemidef → (1 - B₁ * B₁).PosSemidef → α ^ 2 + β ^ 2 = 1 →
        let Z₀ := (α : ℂ) • B₀ - (β : ℂ) • (Complex.I • B₁)
        Z₀ * Z₀ᴴ + Z₀ᴴ * Z₀ =
          ((2 * α ^ 2 : ℝ) : ℂ) • (B₀ * B₀) + ((2 * β ^ 2 : ℝ) : ℂ) • (B₁ * B₁) ∧
        ((2 : ℂ) • 1 - (Z₀ * Z₀ᴴ + Z₀ᴴ * Z₀)).PosSemidef) ∧
    (∀ M : Matrix (Fin 2) (Fin 2) ℂ,
        pauliAverage M = (((2 : ℂ)⁻¹) * Matrix.trace M) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (∀ {d : ℕ} (σ00 σ10 σ11 Z₀ : Matrix (Fin d) (Fin d) ℂ),
        Matrix.trace (flaggedRho0 σ00 σ11 * flaggedZ' Z₀) = 0 ∧
        Matrix.trace (flaggedZ' Z₀ * flaggedC' σ10) =
          ((2 * (Matrix.trace (Z₀ * σ10)).re : ℝ) : ℂ) ∧
        (flagParitySwap d)ᴴ = flagParitySwap d ∧
        flagParitySwap d * flagParitySwap d = 1 ∧
        flagParitySwap d * flaggedRho0 σ00 σ11 * (flagParitySwap d)ᴴ = flaggedRho0 σ00 σ11 ∧
        flagParitySwap d * flaggedC' σ10 * (flagParitySwap d)ᴴ = -(flaggedC' σ10) ∧
        (flagParitySwap d)ᴴ * flaggedZ' Z₀ * flagParitySwap d = -(flaggedZ' Z₀)) ∧
    (∀ {d : ℕ} (σ00 σ10 σ11 Z₀ : Matrix (Fin d) (Fin d) ℂ),
        (block2x2 σ00 σ10ᴴ σ10 σ11).PosSemidef →
        Matrix.trace (block2x2 σ00 σ10ᴴ σ10 σ11) = 1 →
        let g := (Matrix.trace (flaggedZ' Z₀ * flaggedC' σ10)).re
        let a₀ := (Matrix.trace (flaggedRho0 σ00 σ11 * (flaggedZ' Z₀ * (flaggedZ' Z₀)ᴴ))).re
        let b₀ := (Matrix.trace (flaggedRho0 σ00 σ11 * ((flaggedZ' Z₀)ᴴ * flaggedZ' Z₀))).re
        0 ≤ b₀ ∧ g ^ 2 ≤ a₀ ∧
        (((2 : ℂ) • 1 - (Z₀ * Z₀ᴴ + Z₀ᴴ * Z₀)).PosSemidef → a₀ + b₀ ≤ 2)) ∧
    (∀ γ g a₀ b₀ : ℝ, 0 < γ → γ ≤ 2 * Real.sqrt 2 - 2 →
        g ≥ 1 + γ / 2 → g ^ 2 ≤ a₀ → 0 ≤ b₀ → a₀ + b₀ ≤ 2 →
        0 < bellH γ ∧ bellH γ ≤ 1 ∧
        bellD0 a₀ b₀ ≥ 2 * g ^ 2 - 2 ∧
        bellD0 a₀ b₀ ≥ bellH γ * g ^ 2 ∧
        bellD0 a₀ b₀ ≥ bellH γ ∧
        0 < bellTau g a₀ b₀ ∧
        |1 - bellTau g a₀ b₀| ≤ bellY g a₀ b₀ ∧
        bellY g a₀ b₀ / bellTau g a₀ b₀ ≤ 1 - bellH γ) :=
  ⟨fun σ00 σ10 σ11 Z₀ => c03_part1 σ00 σ10 σ11 Z₀,
   fun B₀ B₁ α β h0H h1H h0P h1P hab => c03_part2 B₀ B₁ α β h0H h1H h0P h1P hab,
   c03_part3,
   fun σ00 σ10 σ11 Z₀ => c03_part4 σ00 σ10 σ11 Z₀,
   fun σ00 σ10 σ11 Z₀ hPSD hTr => c03_part5 σ00 σ10 σ11 Z₀ hPSD hTr,
   c03_part6⟩

end CHSHDistillation
