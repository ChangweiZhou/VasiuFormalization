import RequestProject.Vasiu.OriginalActualStageTensorComparison
import RequestProject.Vasiu.OriginalActualStageProjectionFpqc
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Literal tensor-to-full maps are injective, from the proved original fpqc
projection. The tensor map is identified with faithfully flat base change via
the canonical cancellation equivalence; no transition injectivity is assumed. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM

private theorem faithful_scalarTensorMap_injective
    (D E F B : Type) [CommRing D] [CommRing E] [CommRing F] [CommRing B]
    [Algebra D E] [Algebra D F] [Algebra E F] [IsScalarTower D E F]
    [Algebra D B] [Module.FaithfullyFlat E F]
    (a : E →ₐ[D] F) (ha : ∀ e, a e = algebraMap E F e) :
    Function.Injective (Algebra.TensorProduct.map a (AlgHom.id D B)) := by
  let e := Algebra.TensorProduct.cancelBaseChange D E F F B
  have he (x : E ⊗[D] B) : e ((1:F) ⊗ₜ[E] x) =
      Algebra.TensorProduct.map a (AlgHom.id D B) x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul r b => simp [e,ha,Algebra.smul_def]
    | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
  intro x y hxy
  apply Module.FaithfullyFlat.tensorProduct_mk_injective
    (A := E) (B := F) (E ⊗[D] B)
  apply e.injective
  exact (he x).trans (hxy.trans (he y).symm)

namespace StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
local instance tensorInjectiveFullAlgebra : Algebra (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) :=
  actualStageFullAlgebra R i
local instance tensorInjectiveTailAlgebra (j : Under i) : Algebra (actualStageRing R i) (actualStageRing R j.right) :=
  actualStageTailAlgebra R i j

/-- Injectivity for exactly the map used in actual-stage scalar descent. -/
theorem actualStageTensorToFull_injective
    (B : Type) [CommRing B] [Algebra (actualStageRing R i) B] (j : Under i) :
    Function.Injective (actualStageTensorToFull R i B j) := by
  letI : Algebra (actualStageRing R j.right) (originalPrescribedDrinfeldLimitRing R) :=
    actualStageFullAlgebra R j.right
  letI : IsScalarTower (actualStageRing R i) (actualStageRing R j.right)
      (originalPrescribedDrinfeldLimitRing R) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      exact (congrArg (fun f : actualStageRing R i ⟶
          originalPrescribedDrinfeldLimitRing R => f x)
        (colimit.w (originalPrescribedDrinfeldRingDiagram R) j.hom)).symm
  have hp := originalPrescribedLimitProjection_fpqc R j.right
  have hf : (originalPrescribedLevelToLimitRing R j.right).FaithfullyFlat := by
    apply (flat_and_surjective_SpecMap_iff
      (colimit.ι (originalPrescribedDrinfeldRingDiagram R) j.right)).mp
    exact ⟨hp.1,hp.2.1⟩
  letI : Module.FaithfullyFlat (actualStageRing R j.right)
      (originalPrescribedDrinfeldLimitRing R) := by
    apply RingHom.faithfullyFlat_algebraMap_iff.mp
    exact hf
  exact faithful_scalarTensorMap_injective (actualStageRing R i)
    (actualStageRing R j.right) (originalPrescribedDrinfeldLimitRing R) B
    (actualStageToFullAlgHom R i j) (fun _ => rfl)

/-- Equality of literal full readbacks reflects at the SAME stage, without
a second eventual-equality enlargement. -/
theorem actualStage_scalarMaps_eq_of_full_eq
    (A B : Type) [CommRing A] [CommRing B]
    [Algebra (actualStageRing R i) A] [Algebra (actualStageRing R i) B]
    (j : Under i)
    (f g : actualStageRing R j.right ⊗[actualStageRing R i] A →ₐ[
      actualStageRing R j.right] actualStageRing R j.right ⊗[actualStageRing R i] B)
    (h : (actualStageTensorToFull R i B j).comp (f.restrictScalars (actualStageRing R i)) =
      (actualStageTensorToFull R i B j).comp (g.restrictScalars (actualStageRing R i))) :
    f = g := by
  apply AlgHom.ext
  intro x
  exact actualStageTensorToFull_injective R i B j (DFunLike.congr_fun h x)

end StandardModularUniversalProjectiveCurve
end VasiuICM
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualStageTensorToFull_injective
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualStage_scalarMaps_eq_of_full_eq
