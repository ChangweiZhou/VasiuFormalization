import RequestProject.Reuse.RootsOfUnityPowerLocallySurjective
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.LocallyBijective

/-! An explicit universe-lifted Type-sheafification epimorphism on the same over-base site. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM
variable (R : Type u) [CommRing R]

/-- Raise the value universe to the size supported by sheafification on this large site. -/
def rootsUnityLargeRepresentable (n : ℕ) [NeZero n] :
    (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ Type (u + 1) :=
  yoneda.obj (rootsUnityCommGroupScheme R n).overObj ⋙ uliftFunctor.{u+1, u}

variable (m n : ℕ) [NeZero m] [NeZero n]

/-- Only the value universe changes; the site and underlying power map are unchanged. -/
def rootsUnityLargePowerMap :
    rootsUnityLargeRepresentable R (m * n) ⟶ rootsUnityLargeRepresentable R n :=
  Functor.whiskerRight (rootsUnityPowerRepresentableMap R m n) uliftFunctor.{u+1, u}

@[simp] theorem rootsUnityLargePowerMap_down
    (Y : Over (Spec (CommRingCat.of R)))
    (a : Y ⟶ (rootsUnityCommGroupScheme R (m * n)).overObj) :
    ((rootsUnityLargePowerMap R m n).app (op Y) (ULift.up a)).down =
      a ≫ rootsUnityPowerMapOver R m n := rfl

/-- The value-universe lift preserves the original image sieves. -/
theorem rootsUnityLargePowerMap_isLocallySurjective :
    Presheaf.IsLocallySurjective (rootsUnityFlatLfpOverTopology R)
      (rootsUnityLargePowerMap R m n) := by
  letI := rootsUnityPowerRepresentableMap_isLocallySurjective R m n
  constructor
  intro Y s
  have he : Presheaf.imageSieve (rootsUnityLargePowerMap R m n) s =
      Presheaf.imageSieve (rootsUnityPowerRepresentableMap R m n) s.down := by
    ext Z g
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t.down, congrArg ULift.down ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨ULift.up t, congrArg ULift.up ht⟩
  rw [he]
  exact Presheaf.imageSieve_mem (rootsUnityFlatLfpOverTopology R)
    (rootsUnityPowerRepresentableMap R m n) s.down

/-- Ordinary Type-valued sheafification of the exact lifted representable morphism. -/
def rootsUnityPowerSheafificationMap :
    (presheafToSheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))).obj
        (rootsUnityLargeRepresentable R (m * n)) ⟶
      (presheafToSheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))).obj
        (rootsUnityLargeRepresentable R n) :=
  (presheafToSheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))).map
    (rootsUnityLargePowerMap R m n)

/-- Local surjectivity and unit naturality give an epimorphism after Type-sheafification. -/
theorem rootsUnityPowerSheafificationMap_epi : Epi (rootsUnityPowerSheafificationMap R m n) := by
  let J := rootsUnityFlatLfpOverTopology R
  let f := rootsUnityLargePowerMap R m n
  letI : Presheaf.IsLocallySurjective J f := rootsUnityLargePowerMap_isLocallySurjective R m n
  haveI : Presheaf.IsLocallySurjective J
      (f ≫ CategoryTheory.toSheafify J (rootsUnityLargeRepresentable R n)) := inferInstance
  haveI : Sheaf.IsLocallySurjective (rootsUnityPowerSheafificationMap R m n) :=
    Presheaf.isLocallySurjective_of_isLocallySurjective_fac J
      (CategoryTheory.toSheafify_naturality J f).symm
  infer_instance
end VasiuICM
