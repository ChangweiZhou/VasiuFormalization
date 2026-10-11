import RequestProject.Vasiu.GroupDifferentialComponentSquare
import RequestProject.Vasiu.GroupIdentityDifferentialRefinement

/-! Scalar refinement followed by equality of the resulting actual points. -/

set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian.RelativeGroupLaw
open Scheme.Modules

variable {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
  [Algebra R B] [Algebra B C] [Algebra R C] [IsScalarTower R B C]
  {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of R)}
  (LG : RelativeGroupLaw R g) [SmoothOfRelativeDimension 1 g]

theorem identityPullbackComparisonIso_congr
    {a b : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R B))) g}
    (h : a = b) :
    (pullbackCongr (congrArg Subtype.val h)).hom.app g.kaehler ≫
        (LG.identityPullbackComparisonIso b).hom =
      (LG.identityPullbackComparisonIso a).hom ≫
        (pullbackCongr (congrArg Subtype.val h)).hom.app
          ((pullback g).obj LG.identityDifferentials) := by
  subst b
  simp [pullbackCongr]

theorem identityPullbackComparisonIso_refinement_presented
    (a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R B))) g)
    (b : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R C))) g)
    (hp : refinedTranslationPoint (C := C) a = b)
    (hab : Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ a.1 = b.1)
    (S : (pullback (Spec.map (CommRingCat.ofHom (algebraMap B C)))).obj
        ((pullback a.1).obj g.kaehler) ≅ (pullback b.1).obj g.kaehler)
    (T : (pullback (Spec.map (CommRingCat.ofHom (algebraMap B C)))).obj
        ((pullback a.1).obj ((pullback g).obj LG.identityDifferentials)) ≅
      (pullback b.1).obj ((pullback g).obj LG.identityDifferentials))
    (eA : (pullback a.1).obj g.kaehler ≅
      (pullback a.1).obj ((pullback g).obj LG.identityDifferentials))
    (eB : (pullback b.1).obj g.kaehler ≅
      (pullback b.1).obj ((pullback g).obj LG.identityDifferentials))
    (hS : S = (pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap B C))) a.1).app
        g.kaehler ≪≫ (pullbackCongr hab).app g.kaehler)
    (hT : T = (pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap B C))) a.1).app
        ((pullback g).obj LG.identityDifferentials) ≪≫
      (pullbackCongr hab).app ((pullback g).obj LG.identityDifferentials))
    (heA : eA = LG.identityPullbackComparisonIso a)
    (heB : eB = LG.identityPullbackComparisonIso b) :
    S.hom ≫ eB.hom =
      (pullback (Spec.map (CommRingCat.ofHom (algebraMap B C)))).map eA.hom ≫ T.hom := by
  subst eA eB
  exact VasiuICM.CategoricalRefinement.component_squares_presented
    (pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap B C))) a.1)
    (pullbackCongr hab) g.kaehler ((pullback g).obj LG.identityDifferentials)
    ((pullback (Spec.map (CommRingCat.ofHom (algebraMap B C)))).map
      (LG.identityPullbackComparisonIso a).hom)
    (LG.identityPullbackComparisonIso (refinedTranslationPoint (C := C) a)).hom
    (LG.identityPullbackComparisonIso b).hom S T hS hT
    (LG.identityPullbackComparisonIso_refinement (C := C) a)
    (LG.identityPullbackComparisonIso_congr hp)

end GoodReductionJacobian.RelativeGroupLaw

#print axioms GoodReductionJacobian.RelativeGroupLaw.identityPullbackComparisonIso_congr
#print axioms GoodReductionJacobian.RelativeGroupLaw.identityPullbackComparisonIso_refinement_presented
