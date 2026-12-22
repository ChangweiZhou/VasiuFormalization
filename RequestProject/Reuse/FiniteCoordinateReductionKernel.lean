import RequestProject.Reuse.FrameKernelSubmoduleCertificate
import Mathlib.LinearAlgebra.Basis.Prod

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (f : A →+* B) (l t : Type*)

def finiteCoordinateReduction : ((l → A) × (t → A)) →ₛₗ[f] ((l → B) × (t → B)) where
  toFun v := (fun i => f (v.1 i),fun j => f (v.2 j))
  map_add' v w := by apply Prod.ext <;> funext i <;> exact map_add f _ _
  map_smul' a v := by apply Prod.ext <;> funext i <;> exact map_mul f _ _

theorem finiteCoordinateReduction_kernel [Fintype l] [Fintype t] :
    LinearMap.ker (finiteCoordinateReduction A B f l t) =
      idealModuleProduct A ((l → A) × (t → A)) (RingHom.ker f) := by
  classical
  apply le_antisymm
  · intro v hv
    have hzero : finiteCoordinateReduction A B f l t v = 0 := hv
    let b := (Pi.basisFun A l).prod (Pi.basisFun A t)
    rw [← b.sum_repr v]
    apply Submodule.sum_mem
    intro i hi
    apply Submodule.smul_mem_smul
    · change f (b.repr v i) = 0
      cases i with
      | inl i =>
          have h := congrArg (fun z : (l → B) × (t → B) => z.1 i) hzero
          simpa [b,finiteCoordinateReduction] using! h
      | inr i =>
          have h := congrArg (fun z : (l → B) × (t → B) => z.2 i) hzero
          simpa [b,finiteCoordinateReduction] using! h
    · trivial
  · change RingHom.ker f • (⊤ : Submodule A ((l → A) × (t → A))) ≤ _
    apply Submodule.smul_le.mpr
    intro a ha v hv
    change finiteCoordinateReduction A B f l t (a • v) = 0
    rw [LinearMap.map_smulₛₗ,show f a = 0 from ha,zero_smul]

end VasiuICM
