import RequestProject.Vasiu.ModularCurveCMRestrictionOfScalars
import RequestProject.Vasiu.ModularCurveCMReflexNormSplitCalculation
import Mathlib.RingTheory.Flat.Basic

/-!
# The rational standard CM reflex norm

Vasiu section 2.7 defines the reflex norm by restricting the descended
cocharacter from its field of definition, then taking the torus norm.
For the actual standard Q(i) CM type, the norm over a complex algebra is
the product of the two conjugate evaluations of that cocharacter.

The source functor is represented by the fixed rational CM torus through
CMRestrictionOfScalars.restrictionOfScalarsPointsEquiv. We prove that its
rational point map has exactly the cocharacter-product formula. We then
prove existence and uniqueness of the rational Hopf morphism with this
formula. Under the proved source identification its representative is the
identity, but the norm characterization is derived from the cocharacter,
not stipulated by defining a norm predicate to mean identity. Uniqueness
is proved on the universal point after the injective extension Q -> C.

This is the standard CM specialization, not a construction for all special
tori. It does not assert Artin reciprocity or a CM Galois-action theorem.
-/

namespace VasiuICM.CMReflexNorm
open CMCocharacterDescent CMRestrictionOfScalars
open scoped TensorProduct QuadraticAlgebra Matrix
noncomputable section
variable (A : Type*) [CommRing A] [Algebra ℂ A] [Algebra ℚ A]

def fieldEmbedding : K →ₐ[ℚ] ℂ :=
  DeligneComplexSplitting.specialCocharacterField.val

/-- Evaluation using the actual inclusion of the cocharacter field in C. -/
def tensorEvaluation : K ⊗[ℚ] A →ₐ[ℚ] A :=
  Algebra.TensorProduct.lift
    ((algebraMap ℂ A).toRatAlgHom.comp fieldEmbedding) (AlgHom.id ℚ A)
    (fun _ _ => Commute.all _ _)

/-- Evaluation using the conjugate of the actual inclusion. -/
def tensorEvaluationConjugate : K ⊗[ℚ] A →ₐ[ℚ] A :=
  Algebra.TensorProduct.lift
    (((algebraMap ℂ A).comp (starRingEnd ℂ)).toRatAlgHom.comp fieldEmbedding)
    (AlgHom.id ℚ A) (fun _ _ => Commute.all _ _)

theorem fieldEmbedding_coordinates (k : K) :
    fieldEmbedding k = ((quadraticFieldEquiv.symm k).re : ℂ) +
      ((quadraticFieldEquiv.symm k).im : ℂ) * Complex.I := by
  have h := toCMField_complex (quadraticFieldEquiv.symm k)
  change fieldEmbedding (quadraticFieldEquiv (quadraticFieldEquiv.symm k)) = _ at h
  rw [AlgEquiv.apply_symm_apply, toComplex_apply] at h
  exact h

theorem tensorEvaluation_coordinates (x : K ⊗[ℚ] A) :
    tensorEvaluation A x = (cmTensorEquiv A x).re +
      algebraMap ℂ A Complex.I * (cmTensorEquiv A x).im := by
  have hr (q : ℚ) : algebraMap ℂ A (q : ℂ) = algebraMap ℚ A q :=
    (algebraMap ℂ A).toRatAlgHom.commutes q
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul k a =>
    change algebraMap ℂ A (fieldEmbedding k) * a = _
    rw [fieldEmbedding_coordinates, cmTensorEquiv_tmul]
    simp only [map_add, map_mul, hr]
    ring
  | add x y hx hy => simp [hx, hy]; ring

theorem tensorEvaluationConjugate_coordinates (x : K ⊗[ℚ] A) :
    tensorEvaluationConjugate A x = (cmTensorEquiv A x).re -
      algebraMap ℂ A Complex.I * (cmTensorEquiv A x).im := by
  have hr (q : ℚ) : algebraMap ℂ A (q : ℂ) = algebraMap ℚ A q :=
    (algebraMap ℂ A).toRatAlgHom.commutes q
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul k a =>
    change algebraMap ℂ A (starRingEnd ℂ (fieldEmbedding k)) * a = _
    rw [fieldEmbedding_coordinates, cmTensorEquiv_tmul]
    simp [map_add, map_mul, hr]
    ring
  | add x y hx hy => simp [hx, hy]; ring

/-- The rational CM map is the norm of the actual descended cocharacter. -/
theorem rational_map_eq_cocharacter_product (w : (K ⊗[ℚ] A)ˣ) :
    torusMatrix A (restrictionOfScalarsPointsEquiv A w) =
      firstFactor (Units.map (tensorEvaluation A).toMonoidHom w) *
      conjugateFactor (Units.map (tensorEvaluationConjugate A).toMonoidHom w) := by
  apply Units.ext
  rw [restrictionOfScalarsPointsEquiv_matrix, cocharacter_product_matrix]
  change quadraticMatrix A (cmTensorEquiv A (w : K ⊗[ℚ] A)) =
    !![algebraMap ℂ A (1/2) * (tensorEvaluation A (w : K ⊗[ℚ] A) +
          tensorEvaluationConjugate A (w : K ⊗[ℚ] A)),
        algebraMap ℂ A (Complex.I/2) * (tensorEvaluation A (w : K ⊗[ℚ] A) -
          tensorEvaluationConjugate A (w : K ⊗[ℚ] A));
       -(algebraMap ℂ A (Complex.I/2)) * (tensorEvaluation A (w : K ⊗[ℚ] A) -
          tensorEvaluationConjugate A (w : K ⊗[ℚ] A)),
        algebraMap ℂ A (1/2) * (tensorEvaluation A (w : K ⊗[ℚ] A) +
          tensorEvaluationConjugate A (w : K ⊗[ℚ] A))]
  rw [tensorEvaluation_coordinates, tensorEvaluationConjugate_coordinates]
  have hh : 2 * algebraMap ℂ A (1/2) = 1 := by
    rw [show (2 : A) = algebraMap ℂ A (2 : ℂ) from (map_ofNat _ 2).symm, ← map_mul]
    norm_num
  have hi : 2 * algebraMap ℂ A (Complex.I/2) * algebraMap ℂ A Complex.I = -1 := by
    rw [show (2 : A) = algebraMap ℂ A (2 : ℂ) from (map_ofNat _ 2).symm,
      ← map_mul, ← map_mul]
    have h : (2 : ℂ) * (Complex.I/2) * Complex.I = -1 := by
      calc
        _ = Complex.I * Complex.I := by ring
        _ = -1 := Complex.I_mul_I
    rw [h, map_neg, map_one]
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp [quadraticMatrix]
  · linear_combination -(cmTensorEquiv A (w : K ⊗[ℚ] A)).re * hh
  · linear_combination -(cmTensorEquiv A (w : K ⊗[ℚ] A)).im * hi
  · linear_combination (cmTensorEquiv A (w : K ⊗[ℚ] A)).im * hi
  · linear_combination -(cmTensorEquiv A (w : K ⊗[ℚ] A)).re * hh

/-- The cocharacter formula determines a unique rational represented morphism,
with the restriction-of-scalars source identified by the proved equivalence. -/
theorem existsUnique_represented_reflexNorm :
    ∃! φ : AffineGroupHopf.Hom ModularCurveCMSpecialPair.rationalTorus
        ModularCurveCMSpecialPair.rationalTorus,
      ∀ (B : Type) [CommRing B] [Algebra ℂ B] [Algebra ℚ B]
        (w : (K ⊗[ℚ] B)ˣ),
        torusMatrix B (AffineGroupHopf.Hom.pointsMap φ
          (restrictionOfScalarsPointsEquiv B w)) =
        firstFactor (Units.map (tensorEvaluation B).toMonoidHom w) *
          conjugateFactor (Units.map (tensorEvaluationConjugate B).toMonoidHom w) := by
  refine ⟨AffineGroupHopf.Hom.id ModularCurveCMSpecialPair.rationalTorus, ?_, ?_⟩
  · intro B _ _ _ w
    exact rational_map_eq_cocharacter_product B w
  · intro φ hφ
    -- Test the rational coordinate map on the scalar-extended universal point.
    let B := ℂ ⊗[ℚ] ModularCurveCMSpecialPair.rationalTorus.Coord
    let p : ModularCurveCMSpecialPair.rationalTorus.Points B :=
      AffineGroupHopf.Points.ofAlgHom Algebra.TensorProduct.includeRight
    let w := (restrictionOfScalarsPointsEquiv B).symm p
    have h := (hφ B w).trans (rational_map_eq_cocharacter_product B w).symm
    have ht := torusMatrix_injective B h
    have hw : restrictionOfScalarsPointsEquiv B w = p :=
      (restrictionOfScalarsPointsEquiv B).apply_symm_apply p
    rw [hw] at ht
    have hinj : Function.Injective
        (Algebra.TensorProduct.includeRight :
          ModularCurveCMSpecialPair.rationalTorus.Coord →ₐ[ℚ] B) :=
      Algebra.TensorProduct.includeRight_injective (algebraMap ℚ ℂ).injective
    refine AffineGroupHopf.Hom.ext fun r => ?_
    apply hinj
    exact congrArg (fun t : ModularCurveCMSpecialPair.rationalTorus.Points B => t r) ht


end
end VasiuICM.CMReflexNorm
