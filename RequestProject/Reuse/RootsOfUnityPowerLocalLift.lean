import RequestProject.Reuse.RootsOfUnityPowerGroupMorphism
import Mathlib.AlgebraicGeometry.Sites.Pretopology

/-! Literal pullback covers and local lifting for the roots-of-unity power map. -/
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry
namespace VasiuICM
variable (R : Type u) [CommRing R] (m n : ℕ) [NeZero m] [NeZero n]
variable (Y : Over (Spec (CommRingCat.of R)))
variable (a : Y ⟶ (rootsUnityCommGroupScheme R n).overObj)

/-- The actual pullback which adjoins a local preimage of the given point. -/
def rootsUnityPowerLiftCarrier : Scheme.{u} := pullback (rootsUnityPowerMap R m n) a.left

def rootsUnityPowerLiftCover : rootsUnityPowerLiftCarrier R m n Y a ⟶ Y.left :=
  pullback.snd _ _

/-- The pullback with its original structural map to Spec R. -/
def rootsUnityPowerLiftOver : Over (Spec (CommRingCat.of R)) :=
  Over.mk (rootsUnityPowerLiftCover R m n Y a ≫ Y.hom)

def rootsUnityPowerLiftProjection : rootsUnityPowerLiftOver R m n Y a ⟶ Y :=
  Over.homMk (rootsUnityPowerLiftCover R m n Y a) rfl

/-- The first pullback projection is an actual point of the larger roots-of-unity group. -/
def rootsUnityPowerLiftPoint : rootsUnityPowerLiftOver R m n Y a ⟶
    (rootsUnityCommGroupScheme R (m * n)).overObj :=
  Over.homMk (pullback.fst (rootsUnityPowerMap R m n) a.left) (by
    change pullback.fst (rootsUnityPowerMap R m n) a.left ≫ rootsUnityStructure R (m * n) =
      pullback.snd (rootsUnityPowerMap R m n) a.left ≫ Y.hom
    rw [← rootsUnityPowerMap_over R m n, ← Category.assoc, pullback.condition, Category.assoc]
    exact congrArg (fun q => pullback.snd (rootsUnityPowerMap R m n) a.left ≫ q) (Over.w a))

/-- The lifted point maps to the original point after the literal cover projection. -/
theorem rootsUnityPowerLiftPoint_square :
    rootsUnityPowerLiftPoint R m n Y a ≫ rootsUnityPowerMapOver R m n =
      rootsUnityPowerLiftProjection R m n Y a ≫ a := by
  apply Over.OverMorphism.ext
  exact pullback.condition

/-- Every such test-scheme pullback is a finite flat surjective locally finitely presented cover. -/
theorem rootsUnityPowerLiftCover_geometry :
    IsFinite (rootsUnityPowerLiftCover R m n Y a) ∧
    Flat (rootsUnityPowerLiftCover R m n Y a) ∧
    Surjective (rootsUnityPowerLiftCover R m n Y a) ∧
    LocallyOfFinitePresentation (rootsUnityPowerLiftCover R m n Y a) := by
  obtain ⟨hfin, hflat, hsurj, hlfp⟩ :=
    rootsUnityPowerMap_finite_flat_surjective_lfp R m n (NeZero.ne m)
  letI := hfin
  letI := hflat
  letI := hsurj
  letI := hlfp
  change IsFinite (pullback.snd (rootsUnityPowerMap R m n) a.left) ∧
    Flat (pullback.snd (rootsUnityPowerMap R m n) a.left) ∧
    Surjective (pullback.snd (rootsUnityPowerMap R m n) a.left) ∧
    LocallyOfFinitePresentation (pullback.snd (rootsUnityPowerMap R m n) a.left)
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- This literal singleton belongs to the flat locally-finitely-presented precoverage. -/
theorem rootsUnityPowerLiftCover_mem_precoverage :
    Presieve.singleton (rootsUnityPowerLiftCover R m n Y a) ∈
      Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation) Y.left := by
  have h := rootsUnityPowerLiftCover_geometry R m n Y a
  apply (Scheme.singleton_mem_precoverage_iff _ _).mpr
  exact ⟨h.2.2.1.surj, h.2.1, h.2.2.2⟩
end VasiuICM
