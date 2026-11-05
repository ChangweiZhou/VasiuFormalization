import RequestProject.Reuse.RootsOfUnityPowerLocallySurjective
noncomputable section
universe uConsumer
open CategoryTheory AlgebraicGeometry VasiuICM
example : Pretopology Scheme.{uConsumer} := rootsUnityFlatLfpPretopology
example : GrothendieckTopology Scheme.{uConsumer} := rootsUnityFlatLfpTopology
variable (R : Type uConsumer) [CommRing R] (m n : ℕ) [NeZero m] [NeZero n]
example : GrothendieckTopology (Over (Spec (CommRingCat.of R))) := rootsUnityFlatLfpOverTopology R
example : rootsUnityFlatLfpOverTopology R =
    (Scheme.grothendieckTopology (@Flat ⊓ @LocallyOfFinitePresentation)).over
      (Spec (CommRingCat.of R)) := rfl
example : yoneda.obj (rootsUnityCommGroupScheme R (m*n)).overObj ⟶
    yoneda.obj (rootsUnityCommGroupScheme R n).overObj := rootsUnityPowerRepresentableMap R m n
example : rootsUnityPowerRepresentableMap R m n = yoneda.map (rootsUnityPowerMapOver R m n) := rfl
example : Presheaf.IsLocallySurjective (rootsUnityFlatLfpOverTopology R)
    (rootsUnityPowerRepresentableMap R m n) := rootsUnityPowerRepresentableMap_isLocallySurjective R m n
example (Y : Over (Spec (CommRingCat.of R)))
    (a : Y ⟶ (rootsUnityCommGroupScheme R n).overObj) :
    Presheaf.imageSieve (rootsUnityPowerRepresentableMap R m n) a ∈
      (rootsUnityFlatLfpOverTopology R) Y := by
  letI := rootsUnityPowerRepresentableMap_isLocallySurjective R m n
  exact Presheaf.imageSieve_mem (rootsUnityFlatLfpOverTopology R)
    (rootsUnityPowerRepresentableMap R m n) a
