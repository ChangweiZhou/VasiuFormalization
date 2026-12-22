import RequestProject.Vasiu.WeierstrassCubicCoefficientSectionEquiv
import RequestProject.Vasiu.WeierstrassCubicProjectiveCoefficientAddition
import RequestProject.Vasiu.WeierstrassCubicCommGroupScheme
import RequestProject.Crystalline.IntrinsicDrinfeldBasis

/-! # Actual coefficient sections preserve the group law on every test scheme

The section equivalence is postcomposition by the original projective
coefficient morphism. Its compatibility with the origin and addition gives
the literal natural-number multiples and ordered basis tuple.
-/

set_option autoImplicit false

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian

universe u

@[reassoc] private theorem coefficientOverLift_fst
    {R : Type u} [CommRing R] (U : WeierstrassCurve R) [U.IsElliptic]
    {X : Scheme.{u}} (l r : X ⟶ (projectiveCommGroupScheme U).carrier)
    (h : l ≫ (projectiveCommGroupScheme U).hom =
      r ≫ (projectiveCommGroupScheme U).hom) :
    pullback.lift l r h ≫ pullback.fst (structureMorphism U) (structureMorphism U) = l :=
  pullback.lift_fst _ _ _

@[reassoc] private theorem coefficientOverLift_snd
    {R : Type u} [CommRing R] (U : WeierstrassCurve R) [U.IsElliptic]
    {X : Scheme.{u}} (l r : X ⟶ (projectiveCommGroupScheme U).carrier)
    (h : l ≫ (projectiveCommGroupScheme U).hom =
      r ≫ (projectiveCommGroupScheme U).hom) :
    pullback.lift l r h ≫ pullback.snd (structureMorphism U) (structureMorphism U) = r :=
  pullback.lift_snd _ _ _

variable {A B : Type u} [CommRing A] [CommRing B]
variable (W : WeierstrassCurve A) [W.IsElliptic] (f : A →+* B)
variable {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of B))

theorem coefficientSectionOver_one :
    coefficientSectionOver W f t
      ((projectiveCommGroupScheme (W.map f)).toAnthropicRelativeGroupLaw.one t) =
    (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.one
      (t ≫ Spec.map (CommRingCat.ofHom f)) := by
  apply Subtype.ext
  change (t ≫ yOriginSection (W.map f)) ≫ projectiveCoefficientMap W f =
    (t ≫ Spec.map (CommRingCat.ofHom f)) ≫ yOriginSection W
  simp only [Category.assoc, yOriginSection_projectiveCoefficientMap]

private theorem coefficientSectionOver_pair
    (P Q : SchemeHomOver t (projectiveCommGroupScheme (W.map f)).hom) :
    pullback.lift P.1 Q.1 (P.2.trans Q.2.symm) ≫ projectiveSquareCoefficientMap W f =
    pullback.lift (coefficientSectionOver W f t P).1 (coefficientSectionOver W f t Q).1
      ((coefficientSectionOver W f t P).2.trans
        (coefficientSectionOver W f t Q).2.symm) := by
  apply pullback.hom_ext
  · change (pullback.lift P.1 Q.1 (P.2.trans Q.2.symm) ≫
        projectiveSquareCoefficientMap W f) ≫
        pullback.fst (structureMorphism W) (structureMorphism W) = _
    simp only [Category.assoc, projectiveSquareCoefficientMap_fst,
      coefficientOverLift_fst_assoc, coefficientSectionOver_val, pullback.lift_fst]
  · change (pullback.lift P.1 Q.1 (P.2.trans Q.2.symm) ≫
        projectiveSquareCoefficientMap W f) ≫
        pullback.snd (structureMorphism W) (structureMorphism W) = _
    simp only [Category.assoc, projectiveSquareCoefficientMap_snd,
      coefficientOverLift_snd_assoc, coefficientSectionOver_val, pullback.lift_snd]

theorem coefficientSectionOver_mul
    (P Q : SchemeHomOver t (projectiveCommGroupScheme (W.map f)).hom) :
    coefficientSectionOver W f t
      ((projectiveCommGroupScheme (W.map f)).toAnthropicRelativeGroupLaw.mul t P Q) =
    (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.mul
      (t ≫ Spec.map (CommRingCat.ofHom f))
      (coefficientSectionOver W f t P) (coefficientSectionOver W f t Q) := by
  apply Subtype.ext
  change (pullback.lift P.1 Q.1 (P.2.trans Q.2.symm) ≫
      projectiveAddition (W.map f)) ≫ projectiveCoefficientMap W f =
    pullback.lift (coefficientSectionOver W f t P).1 (coefficientSectionOver W f t Q).1
      ((coefficientSectionOver W f t P).2.trans
        (coefficientSectionOver W f t Q).2.symm) ≫ projectiveAddition W
  rw [Category.assoc, projectiveAddition_coefficient, ← Category.assoc,
    coefficientSectionOver_pair]

theorem coefficientSectionOver_nsmul (n : ℕ)
    (P : SchemeHomOver t (projectiveCommGroupScheme (W.map f)).hom) :
    coefficientSectionOver W f t
      ((projectiveCommGroupScheme (W.map f)).toAnthropicRelativeGroupLaw.nsmul t n P) =
    (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul
      (t ≫ Spec.map (CommRingCat.ofHom f)) n (coefficientSectionOver W f t P) := by
  induction n with
  | zero =>
    simpa only [RelativeGroupLaw.nsmul_zero] using! coefficientSectionOver_one W f t
  | succ n ih =>
    rw [RelativeGroupLaw.nsmul_succ, RelativeGroupLaw.nsmul_succ,
      coefficientSectionOver_mul, ih]

theorem coefficientSectionOver_linComb
    (P Q : SchemeHomOver t (projectiveCommGroupScheme (W.map f)).hom) (a b : ℕ) :
    coefficientSectionOver W f t
      ((projectiveCommGroupScheme (W.map f)).toAnthropicRelativeGroupLaw.linCombOver
        t P Q a b) =
    (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.linCombOver
      (t ≫ Spec.map (CommRingCat.ofHom f))
      (coefficientSectionOver W f t P) (coefficientSectionOver W f t Q) a b := by
  simp only [RelativeGroupLaw.linCombOver, coefficientSectionOver_mul,
    coefficientSectionOver_nsmul]

/-- Each literal indexed combination is transported on the original carriers. -/
@[reassoc] theorem basisTupleOver_coefficient (n : ℕ)
    (P Q : SchemeHomOver t (projectiveCommGroupScheme (W.map f)).hom)
    (i : Fin (n * n)) :
    (projectiveCommGroupScheme (W.map f)).toAnthropicRelativeGroupLaw.basisTupleOver
      n t P Q i ≫ projectiveCoefficientMap W f =
    (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.basisTupleOver n
      (t ≫ Spec.map (CommRingCat.ofHom f))
      (coefficientSectionOver W f t P) (coefficientSectionOver W f t Q) i :=
  congrArg (fun Z : SchemeHomOver (t ≫ Spec.map (CommRingCat.ofHom f))
    (projectiveCommGroupScheme W).hom => Z.1)
    (coefficientSectionOver_linComb W f t P Q (i.val / n) (i.val % n))

end VasiuICM.WeierstrassCubic
