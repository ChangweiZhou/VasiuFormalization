import RequestProject.Vasiu.IntegralTorsionCoproductIso
import RequestProject.Vasiu.IntegralThreeTorsionBasisLabels

/-! The produced nine-component isomorphism has exactly the row-major
Drinfeld basisTuple as its ambient sections. No basis hypothesis is used. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionComponents
open WeierstrassCubic IntegralTorsionSections
variable (R : Type) [CommRing R]
local notation "S" => Spec (CommRingCat.of (CoordinateRing R))
local instance : (universalCurve R).IsElliptic := universalCurve_isElliptic R

@[reassoc] theorem intrinsicTorsionCoproductIso_label (j : TorsionComponentIndex) :
    Sigma.ι (fun _ : TorsionComponentIndex => S) j ≫
      (intrinsicTorsionCoproductIso R).hom ≫
      projectiveTorsionInclusion (universalCurve R) 3 =
    (labeledRepresentedSection R j).left := by
  cases j with
  | inl u =>
    cases u
    rw [intrinsicTorsionCoproductIso_origin]
    change zeroSection (universalCurve R) = yOriginSection (universalCurve R)
    exact (yOriginSection_eq_zeroSection (universalCurve R)).symm
  | inr i =>
    rw [intrinsicTorsionCoproductIso_affine,affineTorsionLabel_eq_coordinateAlgHom]
    rfl

def intrinsicTorsionNineCoproductIso :
    (∐ fun _ : Fin 9 => S) ≅ (projectiveTorsionScheme (universalCurve R) 3).carrier :=
  Sigma.reindex nineSectionIndexEquiv (fun _ : TorsionComponentIndex => S) ≪≫
    intrinsicTorsionCoproductIso R

@[reassoc] theorem intrinsicTorsionNineCoproductIso_label (i : Fin 9) :
    Sigma.ι (fun _ : Fin 9 => S) i ≫
      (intrinsicTorsionNineCoproductIso R).hom ≫
      projectiveTorsionInclusion (universalCurve R) 3 =
    (labeledRepresentedSection R (nineSectionIndex i)).left := by
  have h : Sigma.ι (fun _ : Fin 9 => S) i ≫
      (Sigma.reindex nineSectionIndexEquiv
        (fun _ : TorsionComponentIndex => S)).hom =
      Sigma.ι (fun _ : TorsionComponentIndex => S) (nineSectionIndex i) :=
    Sigma.ι_reindex_hom nineSectionIndexEquiv
      (fun _ : TorsionComponentIndex => S) i
  have hw := congrArg (fun f => f ≫ (intrinsicTorsionCoproductIso R).hom ≫
    projectiveTorsionInclusion (universalCurve R) 3) h
  simpa only [intrinsicTorsionNineCoproductIso, Iso.trans_hom, Category.assoc] using!
    hw.trans (intrinsicTorsionCoproductIso_label R (nineSectionIndex i))

@[reassoc] theorem intrinsicTorsionNineCoproductIso_basisTuple (i : Fin (3*3)) :
    Sigma.ι (fun _ : Fin (3*3) => S) i ≫
      (intrinsicTorsionNineCoproductIso R).hom ≫
      projectiveTorsionInclusion (universalCurve R) 3 =
    (projectiveCommGroupScheme (universalCurve R)).toAnthropicRelativeGroupLaw.basisTupleOver
      3 (𝟙 S) (overHomToSchemeHomOver (representedSection R 0 false))
      (overHomToSchemeHomOver (representedSection R 1 false)) i := by
  rw [intrinsicTorsionNineCoproductIso_label,labeledRepresentedSection_basisTuple]

end VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionComponents
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionComponents.intrinsicTorsionNineCoproductIso
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionComponents.intrinsicTorsionNineCoproductIso_basisTuple
