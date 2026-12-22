import RequestProject.Vasiu.MarkedPeriodOriginalFamilyRealization
import RequestProject.Vasiu.OriginalPointedGroupObjectIso

/-! Upgrade the produced period-family comparison using rigidity from the
actual abelian inverse object. Both group laws remain their native, independent
ones. The literal one-third-period section witnesses are retained. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularPeriodWeierstrass StandardModularEllipticLattice
open StandardModularLatticeDiscriminant WeierstrassCubic WeierstrassCurve
open StandardModularIntegralLevelThree

local instance periodModelElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  periodPair_model_isElliptic (periodPair J)

 theorem exists_markedPeriod_originalGroupIso (J : HodgeDomain) :
    ∃ E : Grp.mk (projectiveCommGroupScheme (model J)).overObj ≅
        Grp.mk (universalMarkedPullbackObject ℚ (markedPeriodClassifyingMap J)).toCommGroupSchemeOver.overObj,
      E.hom.hom.hom.left ≫ (universalMarkedPullbackObject ℚ (markedPeriodClassifyingMap J)).hom =
        structureMorphism (model J) ∧
      yOriginSection (model J) ≫ E.hom.hom.hom.left =
        (universalMarkedPullbackObject ℚ (markedPeriodClassifyingMap J)).one ∧
      (∀ n : ℕ, (projectiveCommGroupScheme (model J)).mulByN n ≫ E.hom.hom.hom.left =
        E.hom.hom.hom.left ≫
          (universalMarkedPullbackObject ℚ (markedPeriodClassifyingMap J)).toCommGroupSchemeOver.mulByN n) ∧
      ∃ x0 y0 x1 y1 : ℂ,
      ∃ hP : (model J).toAffine.Nonsingular x0 y0,
      ∃ hQ : (model J).toAffine.Nonsingular x1 y1,
        Affine.Point.some _ _ hP = thirdPeriodPoint J 1 0 ∧
        Affine.Point.some _ _ hQ = thirdPeriodPoint J 0 1 ∧
        affineAlgSection (model J) (affineEquationAlgHom (model J) hP.1) ≫ E.hom.hom.hom.left =
          (universalMarkedPullbackFirst ℚ (markedPeriodClassifyingMap J)).val ∧
        affineAlgSection (model J) (affineEquationAlgHom (model J) hQ.1) ≫ E.hom.hom.hom.left =
          (universalMarkedPullbackSecond ℚ (markedPeriodClassifyingMap J)).val := by
  obtain ⟨e,he,h0,x0,y0,x1,y1,hP,hQ,hp,hq,hPe,hQe⟩ :=
    exists_markedPeriod_originalFamilyIso J
  let A := universalMarkedPullbackObject ℚ (markedPeriodClassifyingMap J)
  let H := projectiveCommGroupScheme (model J)
  have he' : e.inv ≫ H.hom = A.hom := by
    change e.inv ≫ structureMorphism (model J) = _
    rw [←he,Iso.inv_hom_id_assoc]
  have h0' : A.one ≫ e.inv = H.one := by
    change A.one ≫ e.inv = yOriginSection (model J)
    rw [←h0,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  letI : IsSeparated H.hom := by
    change IsSeparated (structureMorphism (model J))
    rw [←he]
    infer_instance
  let E := (A.pointedGroupObjectIso H e.symm he' h0').symm
  have hE : E.hom.hom.hom.left = e.hom :=
    A.pointedGroupObjectIso_inv_left H e.symm he' h0'
  refine ⟨E,?_,?_,?_,x0,y0,x1,y1,hP,hQ,hp,hq,?_,?_⟩
  · simpa only [hE] using! he
  · simpa only [hE] using! h0
  · intro n
    rw [hE]
    have h := A.pointedMorphism_mulByN H e.inv he' h0' n
    have hh := congrArg (fun f => e.hom ≫ f ≫ e.hom) h
    simpa only [Category.assoc,Iso.inv_hom_id_assoc,Iso.inv_hom_id,
      Iso.hom_inv_id_assoc,Iso.hom_inv_id,Category.comp_id,Category.id_comp] using hh.symm
  · simpa only [hE] using! hPe
  · simpa only [hE] using! hQe

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.exists_markedPeriod_originalGroupIso
