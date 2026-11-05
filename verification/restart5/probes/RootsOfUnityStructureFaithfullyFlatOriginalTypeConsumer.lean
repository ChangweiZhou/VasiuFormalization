import RequestProject.Reuse.RootsOfUnityStructureFaithfullyFlat
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry VasiuICM
namespace OriginalStructureFaithfulConsumer
variable (R : Type u) [CommRing R] (n : ℕ) [NeZero n]
theorem consume_rootsUnityAlgebra_faithfullyFlat :
    Module.FaithfullyFlat R (rootsUnityAlgebra R n) := by
  exact VasiuICM.rootsUnityAlgebra_faithfullyFlat R n
theorem consume_rootsUnityStructure_flat_surjective :
    Flat (rootsUnityStructure R n) ∧ Surjective (rootsUnityStructure R n) := by
  exact VasiuICM.rootsUnityStructure_flat_surjective R n
theorem consume_rootsUnityStructure_finite_flat_surjective_lfp :
    IsFinite (rootsUnityStructure R n) ∧ Flat (rootsUnityStructure R n) ∧
      Surjective (rootsUnityStructure R n) ∧ LocallyOfFinitePresentation (rootsUnityStructure R n) := by
  exact VasiuICM.rootsUnityStructure_finite_flat_surjective_lfp R n
end OriginalStructureFaithfulConsumer
