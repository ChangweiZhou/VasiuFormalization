import RequestProject.Reuse.RootsOfUnityPowerSheafificationEpi
noncomputable section
universe uConsumer
open CategoryTheory AlgebraicGeometry Opposite VasiuICM
variable (R : Type uConsumer) [CommRing R] (m n : ℕ) [NeZero m] [NeZero n]
example : (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ Type (uConsumer+1) := rootsUnityLargeRepresentable R n
example : rootsUnityLargeRepresentable R (m*n) ⟶ rootsUnityLargeRepresentable R n := rootsUnityLargePowerMap R m n
example (Y : Over (Spec (CommRingCat.of R)))
    (a : Y ⟶ (rootsUnityCommGroupScheme R (m*n)).overObj) :
    ((rootsUnityLargePowerMap R m n).app (op Y) (ULift.up a)).down =
      a ≫ rootsUnityPowerMapOver R m n := rootsUnityLargePowerMap_down R m n Y a
example : Presheaf.IsLocallySurjective (rootsUnityFlatLfpOverTopology R)
    (rootsUnityLargePowerMap R m n) := rootsUnityLargePowerMap_isLocallySurjective R m n
example :
    (presheafToSheaf (rootsUnityFlatLfpOverTopology R) (Type (uConsumer+1))).obj
      (rootsUnityLargeRepresentable R (m*n)) ⟶
    (presheafToSheaf (rootsUnityFlatLfpOverTopology R) (Type (uConsumer+1))).obj
      (rootsUnityLargeRepresentable R n) := rootsUnityPowerSheafificationMap R m n
example : Epi (rootsUnityPowerSheafificationMap R m n) := rootsUnityPowerSheafificationMap_epi R m n
example : rootsUnityPowerSheafificationMap R m n =
    (presheafToSheaf (rootsUnityFlatLfpOverTopology R) (Type (uConsumer+1))).map
      (Functor.whiskerRight (rootsUnityPowerRepresentableMap R m n) uliftFunctor.{uConsumer+1,uConsumer}) := rfl
