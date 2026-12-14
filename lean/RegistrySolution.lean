/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Basic.Complex.Basic

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

/-! # Dimension bounds for a universal two-observable register

The register-dimension part of Theorem 1.3. A fixed pair of Hermitian
contractions must reproduce both input reflections through the same
channel, which may depend on the pair. The converse needs only qubit
inputs. Query complexity and distillation protocols are separate.
-/

@[expose] public section
noncomputable section
namespace ReflectionRegister
open scoped Matrix ComplexOrder

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {d D m : ℕ}

def reflection (A : Square d) : Prop := Aᴴ = A ∧ A * A = 1

def contraction (B : Square D) : Prop := Bᴴ = B ∧ (1 - B * B).PosSemidef

/-- Heisenberg pullback for a register of size D and an environment of size m. -/
def pull (V : Matrix (Fin D × Fin m) (Fin d) ℂ) (B : Square D) : Square d :=
  Vᴴ * Matrix.kroneckerMap (· * ·) B (1 : Square m) * V

/-- One isometry for both observables. Discarding its environment
gives a trace-preserving channel with the indicated contrast. -/
def realizes (B₀ B₁ : Square D) (A₀ A₁ : Square d) (c : ℝ) : Prop :=
  ∃ (m : ℕ) (V : Matrix (Fin D × Fin m) (Fin d) ℂ),
    Vᴴ * V = 1 ∧ pull V B₀ = (c : ℂ) • A₀ ∧ pull V B₁ = (c : ℂ) • A₁

end ReflectionRegister
end
end

noncomputable section
namespace ReflectionRegister
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator Kronecker MatrixOrder
open MeasureTheory
variable {d D m : ℕ}

/-! ## The converse

Test a whole circle of equatorial qubit reflections. An off-diagonal
entry detects the norm of a complex combination of the register pair.
-/

private lemma norm_sandwich {ι κ : Type} [Fintype ι] [Fintype κ] [Nonempty κ] [DecidableEq ι]
    [DecidableEq κ] (V : Matrix ι κ ℂ) (hV : Vᴴ * V = 1) (A : Matrix ι ι ℂ) :
    ‖Vᴴ * A * V‖ ≤ ‖A‖ := by
  have h : ‖V‖ ≤ 1 := by
    have he := Matrix.l2_opNorm_conjTranspose_mul_self V
    rw [hV] at he
    rw [norm_one] at he
    nlinarith
  have ht : ‖Vᴴ * A‖ ≤ ‖A‖ :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
      ((Matrix.l2_opNorm_conjTranspose V).trans_le h))
  exact (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) h).trans ht)

private lemma norm_corner {ι κ : Type} [Fintype ι] [Fintype κ] [Nonempty κ] [DecidableEq ι]
    [DecidableEq κ] (A : Matrix ι ι ℂ) (f : κ → ι) (hf : Function.Injective f) :
    ‖A.submatrix f f‖ ≤ ‖A‖ := by
  let J : Matrix ι κ ℂ := (1 : Matrix ι ι ℂ).submatrix id f
  have eq (B : Matrix ι ι ℂ) : Jᴴ * B = B.submatrix f id := by
    unfold J
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
    conv_lhs => rhs; rw [← Matrix.submatrix_id_id B]
    rw [← Matrix.submatrix_mul _ _ f id id Function.bijective_id, Matrix.one_mul]
  have he : Jᴴ * A * J = A.submatrix f f := by
    rw [eq]
    unfold J
    rw [← Matrix.submatrix_mul _ _ f id f Function.bijective_id, Matrix.mul_one]
  have hj : Jᴴ * J = 1 := by
    unfold J
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one,
      ← Matrix.submatrix_mul _ _ f id f Function.bijective_id, Matrix.one_mul,
      Matrix.submatrix_one _ hf]
  exact he ▸ norm_sandwich J hj A

private abbrev Double (D : ℕ) := Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) ℂ

private lemma dilate (B : Square D) (h : contraction B) :
    ∃ T : Double D, T ∈ unitary (Double D) ∧ T.submatrix Sum.inl Sum.inl = B := by
  have hpos : 0 ≤ (1 - B * B) := Matrix.nonneg_iff_posSemidef.mpr h.2
  let S := CFC.sqrt (1 - B * B)
  have hs : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hs2 : S * S = 1 - B * B := CFC.sqrt_mul_sqrt_self _ hpos
  have hc : Commute (1 - B * B) B :=
    (Commute.one_left B).sub_left ((Commute.refl B).mul_left (Commute.refl B))
  have hc' : S * B = B * S := by
    unfold S
    rw [CFC.sqrt_eq_cfc]
    exact (hc.cfc_nnreal _).eq
  let T := Matrix.fromBlocks B S S (-B)
  have ht : Tᴴ = T := by simp only [T, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_neg, h.1, hs]
  have ht2 : T * T = 1 := by
    unfold T
    rw [Matrix.fromBlocks_multiply, hs2, Matrix.mul_neg, Matrix.neg_mul, neg_mul_neg, hc',
      add_neg_cancel, add_sub_cancel, sub_add_cancel, Matrix.fromBlocks_one]
  refine ⟨T, ?_, rfl⟩
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, ht]
  exact ⟨ht2, ht2⟩

private def amplify (D m : ℕ) :
    Square D →⋆ₐ[ℂ] Matrix (Fin D × Fin m) (Fin D × Fin m) ℂ where
  toFun B := B ⊗ₖ (1 : Square m)
  map_one' := Matrix.one_kronecker_one
  map_zero' := Matrix.zero_kronecker _
  map_add' A B := Matrix.add_kronecker A B _
  map_mul' A B := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_kronecker, Matrix.one_kronecker_one]
  map_star' B := by
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one]

private lemma pull_le (V : Matrix (Fin D × Fin m) (Fin 2) ℂ)
    (hV : Vᴴ * V = 1) (B : Square D) : ‖pull V B‖ ≤ ‖B‖ :=
  (norm_sandwich V hV (amplify D m B)).trans (NonUnitalStarAlgHom.norm_apply_le _ _)

private def flip (z : ℂ) : Square 2 := !![0,z; star z,0]

private lemma refl_flip (z : ℂ) (hz : ‖z‖ = 1) : reflection (flip z) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [flip]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [flip, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_conj, mul_comm ((starRingEnd ℂ) z) z,
        Complex.normSq_eq_norm_sq, hz]

private lemma entry_le (M : Square 2) : ‖M 0 1‖ ≤ ‖M‖ := by
  let e := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.single]
  have h := Matrix.l2_opNorm_mulVec M e
  rw [he, mul_one] at h
  refine le_trans ?_ h
  have hl := PiLp.norm_apply_le (WithLp.toLp 2 (M *ᵥ e.ofLp) : EuclideanSpace ℂ (Fin 2)) 0
  simpa [e, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hl

private lemma combo_le {B₀ B₁ : Square D} {c : ℝ} {z : ℂ} (hz : ‖z‖ = 1)
    (h : realizes B₀ B₁ (flip 1) (flip (star z)) c) :
    2 * c ≤ ‖B₀ + z • B₁‖ := by
  obtain ⟨m,V,hV,h₀,h₁⟩ := h
  have he : pull V (B₀ + z • B₁) 0 1 = 2 * (c : ℂ) := by
    have hp : pull V (B₀ + z • B₁) = pull V B₀ + z • pull V B₁ := by
      unfold pull
      rw [Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    have hzz : z * star z = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
      simp
    rw [hp, h₀, h₁]
    change (c : ℂ) * 1 + z * ((c : ℂ) * star z) = _
    rw [mul_one, mul_left_comm z, hzz, mul_one, two_mul]
  have hl := (entry_le _).trans (pull_le V hV (B₀ + z • B₁))
  rw [he, norm_mul] at hl
  norm_num at hl
  linarith [le_abs_self c]

private lemma spectral {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (U : Matrix ι ι ℂ) (hu : U ∈ unitary (Matrix ι ι ℂ)) (z : ℂ) :
    ∃ w ∈ spectrum ℂ U, ‖1 + z • U‖ = ‖1 + z * w‖ := by
  have hU : IsStarNormal U := ⟨hu.1.trans hu.2.symm⟩
  have hz : IsStarNormal (z • U) := IsStarNormal.smul _ _
  have hn : IsStarNormal (1 + z • U) := IsStarNormal.one_add
  obtain ⟨v,hv,he⟩ := spectrum.exists_nnnorm_eq_spectralRadius_of_nonempty
    (spectrum.nonempty (1 + z • U))
  rw [IsStarNormal.spectralRadius_eq_nnnorm, ENNReal.coe_inj] at he
  have h := spectrum.singleton_add_eq (z • U) (1 : ℂ)
  rw [map_one] at h
  rw [← h, spectrum.smul_eq_smul z _ (spectrum.nonempty U)] at hv
  obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp hv
  obtain ⟨w, hw, rfl⟩ := Set.mem_smul_set.mp hb
  rw [Set.mem_singleton_iff] at ha
  subst a
  exact ⟨w,hw, congrArg (fun r : NNReal => (r : ℝ)) he.symm⟩

private lemma detect [NeZero D] (B₀ B₁ : Square D) (h₀ : contraction B₀) (h₁ : contraction B₁) :
    ∃ U : Double D, U ∈ unitary (Double D) ∧
      ∀ z : ℂ, ∃ w ∈ spectrum ℂ U, ‖B₀ + z • B₁‖ ≤ ‖1 + z * w‖ := by
  obtain ⟨T,hT,ht⟩ := dilate B₀ h₀
  obtain ⟨S,hS,hs⟩ := dilate B₁ h₁
  let U := star T * S
  have hu : U ∈ unitary (Double D) := (unitary (Double D)).mul_mem
    (by rw [Unitary.mem_iff, star_star]; exact ⟨hT.2,hT.1⟩) hS
  refine ⟨U,hu,fun z => ?_⟩
  obtain ⟨w,hw,he⟩ := spectral U hu z
  refine ⟨w,hw,?_⟩
  have h : T * (1 + z • U) = T + z • S := by
    unfold U
    rw [mul_add, mul_one, mul_smul_comm, ← mul_assoc, hT.2, one_mul]
  calc
    _ = ‖(T + z • S).submatrix Sum.inl Sum.inl‖ := by rw [← ht, ← hs]; rfl
    _ ≤ ‖T + z • S‖ := norm_corner _ _ Sum.inl_injective
    _ = ‖T * (1 + z • U)‖ := by rw [h]
    _ ≤ ‖T‖ * ‖1 + z • U‖ := norm_mul_le _ _
    _ = _ := by rw [CStarRing.norm_of_mem_unitary hT, one_mul, he]

open Real

private def phase (t : ℝ) := Complex.exp ((t : ℂ) * Complex.I)

private lemma phase_norm (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private lemma phase_sq (t : ℝ) : ‖1 + phase t‖ ^ 2 = 4 * (cos (|t|/2)) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_one,
    Complex.normSq_eq_norm_sq, phase_norm, one_mul, Complex.conj_re]
  have hc : (phase t).re = cos t := by
    unfold phase
    rw [Complex.exp_ofReal_mul_I_re]
  have he := cos_two_mul (|t|/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), cos_abs] at he
  rw [hc]
  linarith

private def arc (ε t : ℝ) : ℝ := if 2 * (1-ε) ≤ ‖1 + phase t‖ then 1 else 0

private lemma arc_periodic (ε : ℝ) : Function.Periodic (arc ε) (2 * π) := by
  intro x
  have h : phase (x + 2 * π) = phase x := by
    unfold phase
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [arc, h]

private lemma arc_int (ε a b t : ℝ) :
    IntervalIntegrable (fun x => arc ε (x + t)) volume a b := by
  have hm : Measurable (fun x => arc ε (x+t)) := by
    apply Measurable.ite _ measurable_const measurable_const
    exact measurableSet_le measurable_const (by unfold phase; fun_prop)
  apply (intervalIntegrable_const (c := (1:ℝ))).mono_fun hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by dsimp only [arc]; split <;> simp

private lemma arc_length {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1/64) (t : ℝ) :
    (∫ x in (0:ℝ)..2*π, arc ε (x + t)) ≤ 4 * arccos (1-ε) := by
  let r := 2 * arccos (1-ε)
  have hr : 0 < r := mul_pos (by norm_num) (arccos_pos.mpr (by linarith))
  have he : (∫ x in (0:ℝ)..2*π, arc ε (x + t)) = ∫ x in -π..π, arc ε x := by
    rw [intervalIntegral.integral_comp_add_right]
    simpa only [zero_add, add_comm (2*π) t, show -π + 2*π = π by ring] using
      (arc_periodic ε).intervalIntegral_add_eq t (-π)
  rw [he, intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]
  let I := Set.Icc (-r) r
  have hi : Integrable (I.indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by
      simp [Real.volume_Icc]))
  have ha : IntegrableOn (arc ε) (Set.Ioc (-π) π) volume := by
    simpa using (arc_int ε (-π) π 0).1
  calc
    _ ≤ ∫ x in Set.Ioc (-π) π, I.indicator (fun _ => (1:ℝ)) x := by
      apply setIntegral_mono_on ha hi.integrableOn measurableSet_Ioc
      intro x hx
      unfold arc
      split
      next h =>
        have hpi : |x| ≤ π := abs_le.mpr ⟨hx.1.le,hx.2⟩
        have hx₁ : |x|/2 ∈ Set.Icc (0:ℝ) π :=
          ⟨by positivity, by linarith [pi_pos]⟩
        have hc := cos_nonneg_of_mem_Icc (x := |x|/2)
          ⟨by linarith [abs_nonneg x, pi_pos], by linarith⟩
        have hle : 1-ε ≤ cos (|x|/2) := by nlinarith [phase_sq x, norm_nonneg (1+phase x)]
        have hin : x ∈ I := by
          have hθ : |x|/2 ≤ arccos (1-ε) := by
            by_contra! hn
            have hlt := strictAntiOn_cos ⟨arccos_nonneg _, arccos_le_pi _⟩ hx₁ hn
            rw [cos_arccos (by linarith) (by linarith)] at hlt
            linarith
          exact abs_le.mp (show |x| ≤ r by unfold r; linarith)
        exact le_of_eq (Set.indicator_of_mem hin (fun _ => (1:ℝ))).symm
      next => exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    _ ≤ ∫ x, I.indicator (fun _ => (1:ℝ)) x :=
      setIntegral_le_integral hi (Filter.Eventually.of_forall
        (Set.indicator_nonneg (fun _ _ => zero_le_one)))
    _ = _ := by
      unfold I
      rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc, smul_eq_mul,
        max_eq_left (by linarith)]
      unfold r
      ring

private lemma circle_cover {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1/64) (s : Finset ℂ)
    (hn : s.card ≤ D + D)
    (hc : ∀ x : ℝ, ∃ w ∈ s, 2 * (1-ε) ≤ ‖1 + phase x * w‖ ∧ ‖w‖ = 1) :
    π / (4 * arccos (1 - ε)) ≤ (D : ℝ) := by
  let f := fun (w : ℂ) (x : ℝ) => arc ε (x + w.arg)
  have h (x : ℝ) : 1 ≤ ∑ w ∈ s, f w x := by
    obtain ⟨w,hw,he,huw⟩ := hc x
    have ew := Complex.norm_mul_exp_arg_mul_I w
    rw [huw, Complex.ofReal_one, one_mul] at ew
    have ef : phase (x + w.arg) = phase x * w := by
      unfold phase
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, ew]
    have hhit : f w x = 1 := by unfold f arc; rw [ef, ite_eq_left he]
    rw [← hhit]
    exact Finset.single_le_sum (f := fun w => f w x)
      (fun _ _ => by unfold f arc; split <;> norm_num) hw
  have hi (w) (_ : w ∈ s) : IntervalIntegrable (f w) volume 0 (2*π) := arc_int _ _ _ _
  have hs : IntervalIntegrable (fun x => ∑ w ∈ s, f w x) volume 0 (2*π) := by
    rw [show (fun x => ∑ w ∈ s, f w x) = ∑ w ∈ s, f w by
      ext x; rw [Finset.sum_apply]]
    exact IntervalIntegrable.sum s hi
  have ht : 2*π ≤ ∑ w ∈ s, (∫ x in (0:ℝ)..2*π, f w x) := by
    rw [← intervalIntegral.integral_finsetSum hi]
    simpa using intervalIntegral.integral_mono_on (by positivity : (0:ℝ) ≤ 2*π)
      (intervalIntegrable_const (c := (1:ℝ))) hs (fun x _ => h x)
  have ha : 0 < arccos (1 - ε) := arccos_pos.mpr (by linarith)
  have hlen := ht.trans (Finset.sum_le_sum fun w _ => arc_length h0 h1 w.arg)
  rw [Finset.sum_const, nsmul_eq_mul] at hlen
  have hn' : (s.card : ℝ) ≤ D + (D:ℝ) := by exact_mod_cast hn
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith

private lemma necessary (D : ℕ) (B₀ B₁ : Square D) (h₀ : contraction B₀)
    (h₁ : contraction B₁) (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1/64)
    (hyp : ∀ A₀ A₁ : Square 2, reflection A₀ → reflection A₁ →
      ∃ c : ℝ, 1 - ε ≤ c ∧ realizes B₀ B₁ A₀ A₁ c) :
    π / (4 * arccos (1 - ε)) ≤ (D : ℝ) := by
  have test (z : ℂ) (hz : ‖z‖ = 1) : 2 * (1-ε) ≤ ‖B₀ + z • B₁‖ := by
    obtain ⟨c,hc,h⟩ := hyp (flip 1) (flip (star z)) (refl_flip _ norm_one)
      (refl_flip _ (by rw [norm_star,hz]))
    exact (mul_le_mul_of_nonneg_left hc (by norm_num)).trans (combo_le hz h)
  have hd : NeZero D := by
    constructor
    intro h
    subst D
    have hh := test 1 norm_one
    rw [show B₀ + (1:ℂ) • B₁ = 0 from Subsingleton.elim _ _, norm_zero] at hh
    linarith
  obtain ⟨U,hu,hl⟩ := detect B₀ B₁ h₀ h₁
  classical
  refine circle_cover he he' U.charpoly.roots.toFinset ?_ ?_
  · simpa only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_sum, Fintype.card_fin] using
      U.charpoly.roots.toFinset_card_le.trans U.charpoly.card_roots'
  intro x
  obtain ⟨w,hw,hw'⟩ := hl (phase x)
  refine ⟨w, Multiset.mem_toFinset.mpr ?_, (test _ (phase_norm x)).trans hw',
    spectrum.norm_eq_one_of_unitary hu hw⟩
  exact (Polynomial.mem_roots U.charpoly_monic.ne_zero).mpr
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hw)

end ReflectionRegister
end

noncomputable section
namespace ReflectionRegister
open scoped Matrix ComplexOrder

/-! ## The upper construction

The following private path construction adapts the proofs in
`CHSHDistillation/Core/PathCompression.lean` and `CHSHDistillation/Proofs/C01.lean`
from this distribution. The compared module imports Mathlib alone.
-/

/-- Exact path-compression contrast `c_D = cos(π / (2L + 2))`. -/
private def pathContrast (L : ℕ) : ℝ :=
  Real.cos (Real.pi / (2 * (L : ℝ) + 2))

/-- Sine weight `ν_j = √(2 / (2L + 2)) sin(π (j + 1) / (2L + 2))` on vertex `j ∈ Fin (2L + 1)`. -/
private def pathWeight (L : ℕ) (j : Fin (2 * L + 1)) : ℝ :=
  Real.sqrt (2 / (2 * (L : ℝ) + 2)) *
    Real.sin (Real.pi * ((j.1 : ℝ) + 1) / (2 * (L : ℝ) + 2))

/-- Boundary-extended sine weight on `ℤ`, vanishing at `-1` and `2L + 1`. -/
private def pathWeightZ (L : ℕ) (j : ℤ) : ℝ :=
  Real.sqrt (2 / (2 * (L : ℝ) + 2)) *
    Real.sin (Real.pi * ((j : ℝ) + 1) / (2 * (L : ℝ) + 2))

/-- Fixed alternating-color edge-swap contraction `B_x` on `ℂ^(2L + 1)`:
`x = false` swaps `(2k, 2k + 1)` and vanishes on `2L`;
`x = true` swaps `(2k + 1, 2k + 2)` and vanishes on `0`. -/
private def pathSwapMatrix (L : ℕ) (x : Bool) : Matrix (Fin (2 * L + 1)) (Fin (2 * L + 1)) ℂ :=
  Matrix.of fun i j =>
    if (i.1 + 1 = j.1 ∧ (i.1 % 2 == 1) = x) ∨ (j.1 + 1 = i.1 ∧ (j.1 % 2 == 1) = x) then 1 else 0

/-- Right-to-left alternating reflection product starting from vertex `0`. -/
private def pathWordFromZero {d : ℕ} (A₀ A₁ : Matrix (Fin d) (Fin d) ℂ) :
    ℕ → Matrix (Fin d) (Fin d) ℂ
  | 0 => 1
  | j + 1 => pathWordFromZero A₀ A₁ j * (if j % 2 = 0 then A₀ else A₁)

/-- Centered alternating reflection word `U_{w_j}` with `U_{w_L} = I` and `U_{w_j}† U_{w_{j+1}} = A_{color(j)}`. -/
private def pathWordOp {d : ℕ} (L : ℕ) (A₀ A₁ : Matrix (Fin d) (Fin d) ℂ) (j : ℕ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (pathWordFromZero A₀ A₁ L)ᴴ * pathWordFromZero A₀ A₁ j

/-- Compression isometry `V : ℂ^d → ℂ^(2L + 1) ⊗ ℂ^d` sending `|ψ⟩ ↦ ∑_j ν_j |j⟩ ⊗ U_{w_j}|ψ⟩`. -/
private def compressionIsometry {d : ℕ} (L : ℕ) (A₀ A₁ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (2 * L + 1) × Fin d) (Fin d) ℂ :=
  Matrix.of fun p c => (pathWeight L p.1 : ℂ) * pathWordOp L A₀ A₁ p.1.1 p.2 c

/-- Heisenberg pullback channel `ℰ^*(B) = V† (B ⊗ I_d) V` associated to `compressionIsometry`. -/
private def compressionPullback {d : ℕ} (L : ℕ) (A₀ A₁ : Matrix (Fin d) (Fin d) ℂ)
    (B : Matrix (Fin (2 * L + 1)) (Fin (2 * L + 1)) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  (compressionIsometry L A₀ A₁)ᴴ *
    Matrix.kroneckerMap (· * ·) B (1 : Matrix (Fin d) (Fin d) ℂ) *
    compressionIsometry L A₀ A₁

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

private lemma swap_contraction (L : ℕ) (x : Bool) (_hL : 1 ≤ L) :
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

end ReflectionRegister
end

@[expose] public section
noncomputable section
namespace ReflectionRegister
open scoped Matrix ComplexOrder

/-- For each L ≥ 1 there is a fixed register pair in dimension 2L+1
with contrast cos(π/(2L+2)) for every finite input dimension.
Conversely, even if contrast and channel may depend on the qubit pair,
achieving contrast at least 1−ε on every pair requires dimension
at least π/(4 arccos(1−ε)) for 0 < ε ≤ 1/64. -/
theorem universal_dimension :
    (∀ L : ℕ, 1 ≤ L → ∃ B₀ B₁ : Square (2*L+1),
      contraction B₀ ∧ contraction B₁ ∧
      ∀ {d : ℕ} (A₀ A₁ : Square d), reflection A₀ → reflection A₁ →
        realizes B₀ B₁ A₀ A₁ (Real.cos (Real.pi / (2 * (L : ℝ) + 2)))) ∧
    (∀ (D : ℕ) (B₀ B₁ : Square D), contraction B₀ → contraction B₁ →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1/64 →
      (∀ A₀ A₁ : Square 2, reflection A₀ → reflection A₁ →
        ∃ c : ℝ, 1 - ε ≤ c ∧ realizes B₀ B₁ A₀ A₁ c) →
      Real.pi / (4 * Real.arccos (1 - ε)) ≤ (D : ℝ)) := by
  refine ⟨?_, necessary⟩
  intro L hL
  have valid (x) : contraction (pathSwapMatrix L x) := by
    obtain ⟨ha,_,hb⟩ := swap_contraction L x hL
    exact ⟨ha,hb⟩
  refine ⟨_,_,valid false, valid true, ?_⟩
  intro d A₀ A₁ h₀ h₁
  have hswap (x) := compressionPullback_swap L A₀ A₁ x hL h₀.1 h₀.2 h₁.1 h₁.2
  exact ⟨d, compressionIsometry L A₀ A₁,
    compressionIsometry_isometry L A₀ A₁ hL h₀.1 h₀.2 h₁.1 h₁.2, hswap false, hswap true⟩

end ReflectionRegister
