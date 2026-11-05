import RequestProject.Reuse.RootsOfUnityPowerMapFaithfullyFlat
noncomputable section
universe uConsumer
open CategoryTheory AlgebraicGeometry VasiuICM
variable (R : Type uConsumer) [CommRing R] (m n : ℕ)
example (hm : m ≠ 0) : Module.FaithfullyFlat (rootsUnityAlgebra R n) (rootsUnityPowerRootCover R m n) :=
  rootsUnityPowerRootCover_faithfullyFlat R m n hm
example (hm : m ≠ 0) :
    letI := rootsUnityPowerAlgebra R m n
    Module.FaithfullyFlat (rootsUnityAlgebra R n) (rootsUnityAlgebra R (m*n)) :=
  rootsUnityPowerAlgebra_faithfullyFlat R m n hm
example (hm : m ≠ 0) : (rootsUnityPowerAlgHom R m n).toRingHom.FaithfullyFlat :=
  rootsUnityPowerAlgHom_faithfullyFlat R m n hm
example : Spec (CommRingCat.of (rootsUnityAlgebra R (m*n))) ⟶
    Spec (CommRingCat.of (rootsUnityAlgebra R n)) := rootsUnityPowerMap R m n
example (hm : m ≠ 0) : IsFinite (rootsUnityPowerMap R m n) ∧
    Flat (rootsUnityPowerMap R m n) ∧ Surjective (rootsUnityPowerMap R m n) ∧
    LocallyOfFinitePresentation (rootsUnityPowerMap R m n) :=
  rootsUnityPowerMap_finite_flat_surjective_lfp R m n hm
