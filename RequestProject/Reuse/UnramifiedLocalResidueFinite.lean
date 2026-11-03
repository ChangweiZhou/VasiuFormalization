import Mathlib.RingTheory.Unramified.LocalRing

noncomputable section
namespace VasiuICM
variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
variable [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)]
variable [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S]

/-- Opaque use of the existing residue-finiteness theorem for actual local unramified maps. -/
theorem unramifiedLocal_residue_moduleFinite :
    Module.Finite (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField S) := inferInstance

theorem unramifiedLocal_residue_finite [Finite (IsLocalRing.ResidueField R)] :
    Finite (IsLocalRing.ResidueField S) := by
  letI := unramifiedLocal_residue_moduleFinite R S
  exact Module.finite_of_finite (IsLocalRing.ResidueField R)
end VasiuICM
#print axioms VasiuICM.unramifiedLocal_residue_moduleFinite
#print axioms VasiuICM.unramifiedLocal_residue_finite
