import RequestProject.Reuse.AffineChartNormalStalkTransfer
import RequestProject.Reuse.LiteralFlatGenericFibreDensity
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! Uniqueness on arbitrary actual flat schemes with domain stalks. This is
the overlap agreement needed to glue affine-local extension maps; neither
Noetherian affine neighborhoods nor target finite presentation is required. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM

theorem flatDomainStalk_hom_eq_of_generic_eq
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {Y Z : Scheme.{0}} (fY : Y ⟶ Spec (CommRingCat.of O)) [Flat fY]
    (hdom : ∀ y : Y, IsDomain (Y.presheaf.stalk y)) [Z.IsSeparated]
    (g h : Y ⟶ Z)
    (heq : pullback.fst fY
        (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))) ≫ g =
      pullback.fst fY
        (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))) ≫ h) :
    g = h := by
  letI : IsReduced Y := scheme_reduced_of_domain_stalks hdom
  letI : IsDominant (pullback.fst fY
      (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))))) :=
    ⟨denseRange_literalGenericFibreProj_of_flat fY⟩
  exact AlgebraicGeometry.ext_of_isDominant _ heq

end VasiuICM
#print axioms VasiuICM.flatDomainStalk_hom_eq_of_generic_eq
