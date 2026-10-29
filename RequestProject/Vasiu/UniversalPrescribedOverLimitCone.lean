import RequestProject.Vasiu.UniversalPrescribedFiniteEtaleTower
import RequestProject.Vasiu.UniversalPrescribedAffineLimit
import RequestProject.Conditional.VasiuProEtaleCover

/-! The literal constructed affine limit, now as a limit over the coefficient
base. The apex is the same Spec of the same ring colimit. No flatness premise
or pro-cover realization is introduced here. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

def prescribedThreePowerOverLimitCone : Cone (prescribedFiniteEtaleTower R).overDiagram where
  pt := Over.mk (prescribedThreePowerLimitBase R)
  π :=
    { app := fun j => Over.homMk (prescribedThreePowerLimitProjection R j.unop)
        (prescribedThreePowerLimitProjection_over R j.unop)
      naturality := by
        intro i j f
        apply Over.OverMorphism.ext
        change (𝟙 (prescribedThreePowerLimitScheme R)) ≫
          prescribedThreePowerLimitProjection R j.unop =
          prescribedThreePowerLimitProjection R i.unop ≫
            prescribedThreePowerTransitionLE R (leOfHom f.unop)
        rw [Category.id_comp]
        exact (prescribedThreePowerLimitProjection_compat R (leOfHom f.unop)).symm }

def prescribedThreePowerOverLimitCone_isLimit :
    IsLimit (prescribedThreePowerOverLimitCone R) := by
  apply isLimitOfReflects (Over.forget (Spec (CommRingCat.of (CoordinateRing R))))
  let c := (Cones.postcompose (prescribedFiniteEtaleTowerDiagramIso R).inv).obj
    (prescribedThreePowerLimitCone R)
  have hc : IsLimit c :=
    (IsLimit.postcomposeInvEquiv (prescribedFiniteEtaleTowerDiagramIso R)
      (prescribedThreePowerLimitCone R)).symm (prescribedThreePowerLimitCone_isLimit R)
  apply hc.ofIsoLimit
  refine Cones.ext (Iso.refl _) ?_
  intro j
  change (prescribedThreePowerLimitCone R).π.app j ≫ 𝟙 _ =
    (𝟙 (prescribedThreePowerLimitScheme R)) ≫ prescribedThreePowerLimitProjection R j.unop
  rw [prescribedThreePowerLimitCone_projection]
  simp only [Category.comp_id,Category.id_comp]

@[simp] theorem prescribedThreePowerOverLimitCone_base :
    (prescribedThreePowerOverLimitCone R).pt.hom = prescribedThreePowerLimitBase R := rfl

@[simp] theorem prescribedThreePowerOverLimitCone_projection (r : ℕ) :
    ((prescribedThreePowerOverLimitCone R).π.app (op r)).left =
      prescribedThreePowerLimitProjection R r := rfl

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerOverLimitCone_isLimit
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerOverLimitCone_projection
