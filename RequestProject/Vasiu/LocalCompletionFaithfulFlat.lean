import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! The actual maximal-ideal completion is faithfully flat over the original
noetherian local ring. No locality or noetherianity of the completion is assumed. -/
noncomputable section
universe u
namespace VasiuICM
variable (R : Type u) [CommRing R] [IsLocalRing R]

 theorem localCompletion_maximal_smul_ne_top :
    IsLocalRing.maximalIdeal R •
      (⊤ : Submodule R (AdicCompletion (IsLocalRing.maximalIdeal R) R)) ≠ ⊤ := by
  let m := IsLocalRing.maximalIdeal R
  let e := (AdicCompletion.evalOneₐ m).toLinearMap
  have hle : m • (⊤ : Submodule R (AdicCompletion m R)) ≤ LinearMap.ker e := by
    apply Submodule.smul_le.mpr
    intro r hr x hx
    change e (r • x) = 0
    rw [map_smul]
    change (Ideal.Quotient.mk m r) * e x = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_mul]
  intro htop
  have hone : (1 : AdicCompletion m R) ∈ m • (⊤ : Submodule R (AdicCompletion m R)) := by
    rw [htop]
    trivial
  have hz := hle hone
  change (AdicCompletion.evalOneₐ m) 1 = 0 at hz
  simpa using! hz

 theorem localCompletion_faithfullyFlat [IsNoetherianRing R] :
    Module.FaithfullyFlat R (AdicCompletion (IsLocalRing.maximalIdeal R) R) := by
  refine ⟨fun m hm => ?_⟩
  rw [IsLocalRing.eq_maximalIdeal hm]
  exact localCompletion_maximal_smul_ne_top R

 theorem localCompletion_specComap_surjective [IsNoetherianRing R] :
    Function.Surjective (PrimeSpectrum.comap
      (algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R))) := by
  letI := localCompletion_faithfullyFlat R
  exact PrimeSpectrum.comap_surjective_of_faithfullyFlat
end VasiuICM

#print axioms VasiuICM.localCompletion_faithfullyFlat
#print axioms VasiuICM.localCompletion_specComap_surjective
