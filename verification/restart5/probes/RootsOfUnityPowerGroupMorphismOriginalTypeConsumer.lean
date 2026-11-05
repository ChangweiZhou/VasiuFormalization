import RequestProject.Reuse.RootsOfUnityPowerGroupMorphism
noncomputable section
universe uConsumer
open CategoryTheory AlgebraicGeometry VasiuICM
open scoped CategoryTheory.MonObj
variable (R : Type uConsumer) [CommRing R] (m n : ℕ)
example : rootsUnityPowerMap R m n ≫ rootsUnityStructure R n = rootsUnityStructure R (m*n) :=
  rootsUnityPowerMap_over R m n
variable [NeZero m] [NeZero n]
example : (rootsUnityCommGroupScheme R (m*n)).overObj ⟶ (rootsUnityCommGroupScheme R n).overObj :=
  rootsUnityPowerMapOver R m n
example (Y : Over (Spec (CommRingCat.of R)))
    (a : Y ⟶ (rootsUnityCommGroupScheme R (m*n)).overObj) :
    (rootsUnitySchemePointEquiv R n Y (a ≫ rootsUnityPowerMapOver R m n)).val.val =
      (rootsUnitySchemePointEquiv R (m*n) Y a).val.val ^ m := rootsUnityPowerMap_point_value R m n Y a
example : IsMonHom (rootsUnityPowerMapOver R m n) := rootsUnityPowerMapOver_isMonHom R m n
example : rootsUnityPowerMapOver R m n ≫ rootsUnityInclusionOver R (Nat.dvd_mul_left n m) =
    (rootsUnityCommGroupScheme R (m*n)).mulByNOver m := rootsUnityPowerMapOver_comp_inclusion R m n
example : rootsUnityInclusionOver R (Nat.dvd_mul_left n m) ≫ rootsUnityPowerMapOver R m n =
    (rootsUnityCommGroupScheme R n).mulByNOver m := rootsUnityInclusion_comp_powerMapOver R m n
example : rootsUnityPowerMap R m n ≫ rootsUnityInclusion R (Nat.dvd_mul_left n m) =
    (rootsUnityCommGroupScheme R (m*n)).mulByN m :=
  congrArg (fun q => q.left) (rootsUnityPowerMapOver_comp_inclusion R m n)
example : rootsUnityInclusion R (Nat.dvd_mul_left n m) ≫ rootsUnityPowerMap R m n =
    (rootsUnityCommGroupScheme R n).mulByN m :=
  congrArg (fun q => q.left) (rootsUnityInclusion_comp_powerMapOver R m n)
