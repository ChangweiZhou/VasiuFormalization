import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Ideal.Maps
noncomputable section
namespace VasiuICM
universe uR uS
variable (R : Type uR) [CommRing R] (S : Type uS) [CommRing S]
  (i : R →+* S) (ε : S →+* R) (h : ε.comp i = RingHom.id R)

/-- The actual augmentation is linear for the scalar action through its section. -/
def splitRingReductionLinear :
    letI := Module.compHom S i;
    S →ₗ[R] R := by
  letI := Module.compHom S i
  exact { ε.toAddMonoidHom with
    map_smul' := by
      intro r s
      change ε (i r * s) = r * ε s
      rw [map_mul, show ε (i r) = r from DFunLike.congr_fun h r] }

/-- The actual ring section is linear for its induced scalar action. -/
def splitRingSectionLinear :
    letI := Module.compHom S i;
    R →ₗ[R] S := by
  letI := Module.compHom S i
  exact { i.toAddMonoidHom with
    map_smul' := by
      intro r s
      exact map_mul i r s }

theorem splitRingReduction_section :
    letI := Module.compHom S i;
    (splitRingReductionLinear R S i ε h).comp (splitRingSectionLinear R S i) = LinearMap.id := by
  letI := Module.compHom S i
  apply LinearMap.ext
  intro r
  exact DFunLike.congr_fun h r

/-- The native ideal kernel agrees linearly with the actual reduction kernel. -/
def splitRingReductionKernelEquiv :
    letI := Module.compHom S i;
    letI := Module.compHom (RingHom.ker ε) i;
    RingHom.ker ε ≃ₗ[R] LinearMap.ker (splitRingReductionLinear R S i ε h) := by
  letI := Module.compHom S i
  letI := Module.compHom (RingHom.ker ε) i
  exact {
    toFun := fun z => ⟨z, z.property⟩
    invFun := fun z => ⟨z, z.property⟩
    left_inv := fun z => rfl
    right_inv := fun z => rfl
    map_add' := fun x y => rfl
    map_smul' := fun r z => rfl }

end VasiuICM
