import RequestProject.Vasiu.SurjectiveInvariantTorsorProjective
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! CONDITIONAL canonical-surjectivity ⇒ faithful flatness over the actual
invariant ring. Flatness comes from the trace retract, surjectivity on spectra
from actual orbit-polynomial integrality and the injective invariant inclusion. -/
noncomputable section
namespace VasiuICM.FiniteGroupQuotient
variable (O A Γ : Type*) [CommRing O] [CommRing A] [Algebra O A]
  [Group Γ] [Fintype Γ] [MulSemiringAction Γ A] [SMulCommClass Γ O A]

theorem faithfullyFlat_of_surjective_invariant_torsorMap
    (hs : Function.Surjective (torsorMap (invariantSubalgebra O A Γ) A Γ)) :
    Module.FaithfullyFlat (invariantSubalgebra O A Γ) A := by
  letI := projective_of_surjective_invariant_torsorMap O A Γ hs
  have hi : (algebraMap (invariantSubalgebra O A Γ) A).IsIntegral :=
    algebraMap_isIntegral_iff.mpr inferInstance
  exact Module.FaithfullyFlat.of_comap_surjective
    (hi.comap_surjective (algebraMap_invariantSubalgebra_injective O A Γ))

end VasiuICM.FiniteGroupQuotient
#print axioms VasiuICM.FiniteGroupQuotient.faithfullyFlat_of_surjective_invariant_torsorMap
