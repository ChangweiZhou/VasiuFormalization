import RequestProject.Vasiu.FiniteStandardEtaleProductLift
import RequestProject.Vasiu.SquareZeroFaithfullyFlatReflection
import Mathlib.RingTheory.Smooth.Flat

/-! A genuine faithfully flat étale cover over the thickening is produced from
an actual faithfully flat étale algebra over its square-zero reduction. -/
noncomputable section
open TensorProduct
namespace VasiuICM.EtaleDeformation
universe u
variable (C : Type u) [CommRing C] (I : Ideal C) (hI : I ^ 2 = ⊥)
variable (A : Type u) [CommRing A] [Algebra (C ⧸ I) A]
variable [Algebra.Etale (C ⧸ I) A] [Module.FaithfullyFlat (C ⧸ I) A]

include hI in
theorem exists_lifted_etale_faithful_cover :
    ∃ s : Finset A, ∃ Q : s → StandardEtalePair C,
      ∃ e : (C ⧸ I) ⊗[C] (∀ x : s, (Q x).Ring) ≃ₐ[C ⧸ I]
        (∀ x : s, Localization.Away (x : A)),
      Algebra.Etale C (∀ x : s, (Q x).Ring) ∧
        Module.FaithfullyFlat C (∀ x : s, (Q x).Ring) := by
  classical
  obtain ⟨s,Q,e,het,hff⟩ := exists_lifted_standardEtale_product C I A
  letI := het
  letI := hff
  letI : Module.FaithfullyFlat (C ⧸ I) ((C ⧸ I) ⊗[C] (∀ x : s, (Q x).Ring)) :=
    Module.FaithfullyFlat.of_linearEquiv (R := C ⧸ I)
      (M := ∀ x : s, Localization.Away (x : A)) e.toLinearEquiv
  exact ⟨s,Q,e,het,faithfullyFlat_of_squareZero_tensor_reduction C I hI
    (∀ x : s, (Q x).Ring)⟩

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.exists_lifted_etale_faithful_cover
