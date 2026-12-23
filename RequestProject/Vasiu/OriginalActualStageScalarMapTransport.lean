import RequestProject.Vasiu.OriginalActualStageTensorComparison

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Transport scalar-linear maps along literal arrows of the actual stage tail.
No injectivity, chosen re-presentation, or assumed coherence is used. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
local instance scalarMapTransportFullAlgebra : Algebra (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) :=
  actualStageFullAlgebra R i
local instance scalarMapTransportTailAlgebra (j : Under i) : Algebra (actualStageRing R i) (actualStageRing R j.right) :=
  actualStageTailAlgebra R i j

def actualStageTailAlgHom {j k : Under i} (h : j ⟶ k) :
    actualStageRing R j.right →ₐ[actualStageRing R i] actualStageRing R k.right where
  __ := ((originalPrescribedDrinfeldRingDiagram R).map h.right).hom
  commutes' x := by
    have hw := congrArg (fun a => (originalPrescribedDrinfeldRingDiagram R).map a) (Under.w h)
    try dsimp only at hw
    rw [Functor.map_comp] at hw
    exact congrArg (fun a : actualStageRing R i ⟶ actualStageRing R k.right => a x) hw

variable (B : Type) [CommRing B] [Algebra (actualStageRing R i) B]
def actualStageTensorTransition {j k : Under i} (h : j ⟶ k) :
    actualStageRing R j.right ⊗[actualStageRing R i] B →ₐ[actualStageRing R i]
      actualStageRing R k.right ⊗[actualStageRing R i] B :=
  Algebra.TensorProduct.map (actualStageTailAlgHom R i h) (AlgHom.id _ B)

theorem actualStageTensorTransition_full {j k : Under i} (h : j ⟶ k) :
    (actualStageTensorToFull R i B k).comp (actualStageTensorTransition R i B h) =
      actualStageTensorToFull R i B j := by
  apply Algebra.TensorProduct.ext'
  intro r b
  change (actualStageToFullAlgHom R i k (actualStageTailAlgHom R i h r)) ⊗ₜ[actualStageRing R i] b =
    (actualStageToFullAlgHom R i j r) ⊗ₜ[actualStageRing R i] b
  have hw := congrArg (fun a : actualStageRing R j.right ⟶
      originalPrescribedDrinfeldLimitRing R => a r)
    (colimit.w (originalPrescribedDrinfeldRingDiagram R) h.right)
  exact congrArg (fun x => x ⊗ₜ[actualStageRing R i] b) hw

variable (A : Type) [CommRing A] [Algebra (actualStageRing R i) A]
variable {j k : Under i} (h : j ⟶ k)
variable (f : actualStageRing R j.right ⊗[actualStageRing R i] A →ₐ[
  actualStageRing R j.right] actualStageRing R j.right ⊗[actualStageRing R i] B)

/-- The target at k is exactly D_k tensor the original model, not an iterated substitute. -/
def actualStageScalarMapTransport :
    actualStageRing R k.right ⊗[actualStageRing R i] A →ₐ[actualStageRing R k.right]
      actualStageRing R k.right ⊗[actualStageRing R i] B :=
  Algebra.TensorProduct.lift
    (Algebra.ofId (actualStageRing R k.right)
      (actualStageRing R k.right ⊗[actualStageRing R i] B))
    ((actualStageTensorTransition R i B h).comp
      ((f.restrictScalars (actualStageRing R i)).comp Algebra.TensorProduct.includeRight))
    (fun _ _ => Commute.all _ _)

@[simp] theorem actualStageScalarMapTransport_tmul (r : actualStageRing R k.right) (a : A) :
    actualStageScalarMapTransport R i B A h f (r ⊗ₜ[actualStageRing R i] a) =
      (r ⊗ₜ[actualStageRing R i] (1:B)) *
        actualStageTensorTransition R i B h (f ((1:actualStageRing R j.right) ⊗ₜ[actualStageRing R i] a)) := rfl

private theorem scalarMap_tmul (r : actualStageRing R j.right) (a : A) :
    f (r ⊗ₜ[actualStageRing R i] a) =
      (r ⊗ₜ[actualStageRing R i] (1:B)) * f ((1:actualStageRing R j.right) ⊗ₜ[actualStageRing R i] a) := by
  have he : r ⊗ₜ[actualStageRing R i] a =
      (algebraMap (actualStageRing R j.right)
        (actualStageRing R j.right ⊗[actualStageRing R i] A) r) *
        ((1:actualStageRing R j.right) ⊗ₜ[actualStageRing R i] a) := by
    simp [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]
  rw [he,map_mul,f.commutes]
  rfl

/-- Exact natural square for the SAME two original stage objects. -/
theorem actualStageScalarMapTransport_square :
    (actualStageTensorTransition R i B h).comp (f.restrictScalars (actualStageRing R i)) =
      ((actualStageScalarMapTransport R i B A h f).restrictScalars (actualStageRing R i)).comp
        (actualStageTensorTransition R i A h) := by
  apply Algebra.TensorProduct.ext'
  intro r a
  change actualStageTensorTransition R i B h (f (r ⊗ₜ[actualStageRing R i] a)) =
    actualStageScalarMapTransport R i B A h f
      ((actualStageTailAlgHom R i h r) ⊗ₜ[actualStageRing R i] a)
  rw [scalarMap_tmul,map_mul,actualStageScalarMapTransport_tmul]
  rfl

/-- Enlarging the actual index preserves the supplied full scalar-linear readback. -/
theorem actualStageScalarMapTransport_full
    (g : originalPrescribedDrinfeldLimitRing R ⊗[actualStageRing R i] A →ₐ[
      originalPrescribedDrinfeldLimitRing R]
      originalPrescribedDrinfeldLimitRing R ⊗[actualStageRing R i] B)
    (hf : (actualStageTensorToFull R i B j).comp (f.restrictScalars (actualStageRing R i)) =
      (g.restrictScalars (actualStageRing R i)).comp (actualStageTensorToFull R i A j)) :
    (actualStageTensorToFull R i B k).comp
        ((actualStageScalarMapTransport R i B A h f).restrictScalars (actualStageRing R i)) =
      (g.restrictScalars (actualStageRing R i)).comp (actualStageTensorToFull R i A k) := by
  have ha (a : A) : actualStageTensorToFull R i B j
      (f ((1:actualStageRing R j.right) ⊗ₜ[actualStageRing R i] a)) =
      g ((1:originalPrescribedDrinfeldLimitRing R) ⊗ₜ[actualStageRing R i] a) := by
    have hh := DFunLike.congr_fun hf ((1:actualStageRing R j.right) ⊗ₜ[actualStageRing R i] a)
    simpa [actualStageTensorToFull] using! hh
  apply Algebra.TensorProduct.ext'
  intro r a
  change actualStageTensorToFull R i B k
      (actualStageScalarMapTransport R i B A h f (r ⊗ₜ[actualStageRing R i] a)) =
    g ((actualStageToFullAlgHom R i k r) ⊗ₜ[actualStageRing R i] a)
  rw [actualStageScalarMapTransport_tmul,map_mul]
  have ht := DFunLike.congr_fun (actualStageTensorTransition_full R i B h)
    (f ((1:actualStageRing R j.right) ⊗ₜ[actualStageRing R i] a))
  change actualStageTensorToFull R i B k
    (actualStageTensorTransition R i B h (f (1 ⊗ₜ[actualStageRing R i] a))) = _ at ht
  rw [ht,ha]
  have he : (actualStageToFullAlgHom R i k r) ⊗ₜ[actualStageRing R i] a =
      (algebraMap (originalPrescribedDrinfeldLimitRing R)
        (originalPrescribedDrinfeldLimitRing R ⊗[actualStageRing R i] A)
        (actualStageToFullAlgHom R i k r)) *
        ((1:originalPrescribedDrinfeldLimitRing R) ⊗ₜ[actualStageRing R i] a) := by
    simp [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]
  rw [he,map_mul,g.commutes]
  rfl

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualStageTensorTransition_full
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualStageScalarMapTransport_square
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualStageScalarMapTransport_full
