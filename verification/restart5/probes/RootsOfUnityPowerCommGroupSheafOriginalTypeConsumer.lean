import RequestProject.Reuse.RootsOfUnityPowerCommGroupSheaf
noncomputable section
universe uConsumer
open CategoryTheory AlgebraicGeometry Limits VasiuICM
variable (R : Type uConsumer) [CommRing R]
example : Over (Spec (CommRingCat.of R)) ⥤ₗ
    Sheaf (rootsUnityFlatLfpOverTopology R) (Type (uConsumer+1)) := rootsUnityLeftExactSheafification R
example : CommGrp (Over (Spec (CommRingCat.of R))) ⥤
    CommGrp (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (uConsumer+1))) := rootsUnityCommGroupSheafFunctor R
example (n : ℕ) [NeZero n] : CommGrp (Over (Spec (CommRingCat.of R))) := rootsUnityOriginalCommGrp R n
example (n : ℕ) [NeZero n] : CommGrp (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (uConsumer+1))) :=
  rootsUnityCommGroupSheaf R n
example (n : ℕ) [NeZero n] : (rootsUnityCommGroupSheaf R n).X =
    (presheafToSheaf (rootsUnityFlatLfpOverTopology R) (Type (uConsumer+1))).obj
      (rootsUnityLargeRepresentable R n) := rootsUnityCommGroupSheaf_underlying R n
example (n : ℕ) [NeZero n] : GrpObj (rootsUnityCommGroupSheaf R n).X := inferInstance
example (n : ℕ) [NeZero n] : IsCommMonObj (rootsUnityCommGroupSheaf R n).X := inferInstance
variable (m n : ℕ) [NeZero m] [NeZero n]
example : rootsUnityOriginalCommGrp R (m*n) ⟶ rootsUnityOriginalCommGrp R n := rootsUnityOriginalCommGrpPower R m n
example : rootsUnityCommGroupSheaf R (m*n) ⟶ rootsUnityCommGroupSheaf R n := rootsUnityCommGroupSheafPower R m n
example : (CommGrp.forget (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (uConsumer+1)))).map
    (rootsUnityCommGroupSheafPower R m n) = rootsUnityPowerSheafificationMap R m n := rootsUnityCommGroupSheafPower_underlying R m n
example : Epi ((CommGrp.forget (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (uConsumer+1)))).map
    (rootsUnityCommGroupSheafPower R m n)) := rootsUnityCommGroupSheafPower_underlying_epi R m n
example : Epi (rootsUnityCommGroupSheafPower R m n) := rootsUnityCommGroupSheafPower_epi R m n
