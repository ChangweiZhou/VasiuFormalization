import Mathlib.AlgebraicGeometry.Limits
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Adjunction.Limits

/-! Canonical comparison of two ACTUAL limit cones after base change. No
limit-existence axiom is added: concrete callers supply their already proved
cone universal properties and the produced diagram isomorphism. -/
noncomputable section
universe u v w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {J : Type v} [Category.{w} J]
  {A B : Scheme.{u}} (f : B ⟶ A)
  {F : J ⥤ Over A} {G : J ⥤ Over B}
  (cF : Cone F) (cG : Cone G)
  (hF : IsLimit cF) (hG : IsLimit cG)
  (α : G ≅ F ⋙ Over.pullback f)

/-- Pullback preserves this actual limit because it is a right adjoint. -/
def overLimitBaseChange_isLimit :
    IsLimit ((Over.pullback f).mapCone cF) :=
  isLimitOfPreserves (Over.pullback f) hF

/-- The rational/changed-base cone transported to the pulled-back diagram. -/
def overLimitBaseChange_comparisonCone : Cone (F ⋙ Over.pullback f) :=
  (Cones.postcompose α.hom).obj cG

def overLimitBaseChange_comparisonCone_isLimit :
    IsLimit (overLimitBaseChange_comparisonCone f cG α) :=
  (IsLimit.postcomposeHomEquiv α cG).symm hG

/-- Direction agrees with actual stage cartesian comparison isomorphisms:
independently constructed changed-base object → pullback of original object. -/
def overLimitBaseChangeIso : cG.pt ≅ (Over.pullback f).obj cF.pt :=
  (overLimitBaseChange_comparisonCone_isLimit f cG hG α).conePointUniqueUpToIso
    (overLimitBaseChange_isLimit f cF hF)

@[reassoc] theorem overLimitBaseChangeIso_projection (j : J) :
    (overLimitBaseChangeIso f cF cG hF hG α).hom ≫
      ((Over.pullback f).mapCone cF).π.app j =
      cG.π.app j ≫ α.hom.app j :=
  IsLimit.conePointUniqueUpToIso_hom_comp
    (overLimitBaseChange_comparisonCone_isLimit f cG hG α)
    (overLimitBaseChange_isLimit f cF hF) j

def overLimitBaseChangeCarrierIso :
    cG.pt.left ≅ pullback cF.pt.hom f :=
  (Over.forget B).mapIso (overLimitBaseChangeIso f cF cG hF hG α)

@[reassoc] theorem overLimitBaseChangeCarrierIso_snd :
    (overLimitBaseChangeCarrierIso f cF cG hF hG α).hom ≫
      pullback.snd cF.pt.hom f = cG.pt.hom :=
  Over.w (overLimitBaseChangeIso f cF cG hF hG α).hom

@[reassoc] theorem overLimitBaseChangeCarrierIso_projection (j : J) :
    (overLimitBaseChangeCarrierIso f cF cG hF hG α).hom ≫
      (((Over.pullback f).mapCone cF).π.app j).left =
      (cG.π.app j).left ≫ (α.hom.app j).left :=
  congrArg (fun k => k.left)
    (overLimitBaseChangeIso_projection f cF cG hF hG α j)

/-- Literal original-coordinate projection readback, useful for subsequent
arithmetic generic-fibre reassociation and action equivariance. -/
@[reassoc] theorem overLimitBaseChangeCarrierIso_fst_projection (j : J) :
    (overLimitBaseChangeCarrierIso f cF cG hF hG α).hom ≫
      pullback.fst cF.pt.hom f ≫ (cF.π.app j).left =
      (cG.π.app j).left ≫ (α.hom.app j).left ≫
        pullback.fst (F.obj j).hom f := by
  have h := congrArg (fun k => k ≫ pullback.fst (F.obj j).hom f)
    (overLimitBaseChangeCarrierIso_projection f cF cG hF hG α j)
  simpa only [Functor.mapCone_π_app,Over.pullback_map_left,
    Category.assoc,pullback.lift_fst] using h

end VasiuICM
#print axioms VasiuICM.overLimitBaseChange_isLimit
#print axioms VasiuICM.overLimitBaseChangeCarrierIso
#print axioms VasiuICM.overLimitBaseChangeCarrierIso_snd
#print axioms VasiuICM.overLimitBaseChangeCarrierIso_fst_projection
