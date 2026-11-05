import RequestProject.Crystalline.PDivisibleGroup
import RequestProject.Reuse.RootsOfUnityIntrinsicTorsionIso

/-! The concrete prime-power roots-of-unity tower with its actual group-compatible comparisons.
The finite-stage record used here does not assert rank or fppf sheaf divisibility. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Polynomial
open scoped CategoryTheory.MonObj
namespace VasiuICM
variable (R : Type u) [CommRing R] (p : ℕ) [NeZero p]

/-- Choose one over-base intrinsic-torsion comparison at each stage. -/
def rootsUnityPrimePowerComparison (n : ℕ) :
    (rootsUnityCommGroupScheme R (p ^ n)).overObj ≅
      ((rootsUnityCommGroupScheme R (p ^ (n + 1))).torsion (p ^ n)).overObj :=
  Classical.choose (rootsUnity_exists_intrinsicTorsionIso R (Nat.pow_dvd_pow p n.le_succ))

/-- All certificates refer to the very same chosen comparison. -/
theorem rootsUnityPrimePowerComparison_spec (n : ℕ) :
    (rootsUnityPrimePowerComparison R p n).hom ≫
        (rootsUnityCommGroupScheme R (p ^ (n + 1))).torsionInclOver (p ^ n) =
      rootsUnityInclusionOver R (Nat.pow_dvd_pow p n.le_succ) ∧
    (rootsUnityPrimePowerComparison R p n).inv ≫
        rootsUnityInclusionOver R (Nat.pow_dvd_pow p n.le_succ) =
      (rootsUnityCommGroupScheme R (p ^ (n + 1))).torsionInclOver (p ^ n) ∧
    IsMonHom (rootsUnityPrimePowerComparison R p n).hom ∧
    IsMonHom (rootsUnityPrimePowerComparison R p n).inv :=
  Classical.choose_spec (rootsUnity_exists_intrinsicTorsionIso R (Nat.pow_dvd_pow p n.le_succ))

/-- Finite flat stages with literal coordinate inclusions and intrinsic torsion comparisons.
This constructs the project's finite-stage record, without extra sheaf or rank assertions. -/
def rootsUnityPrimePowerTower : PDivisibleGroup (Spec (CommRingCat.of R)) p where
  stage n := rootsUnityCommGroupScheme R (p ^ n)
  finiteLocallyFree n := rootsUnityCommGroupScheme_finite_flat_lfp R (p ^ n)
  transition n := rootsUnityInclusion R (Nat.pow_dvd_pow p n.le_succ)
  transition_hom n := rootsUnityInclusion_over R (Nat.pow_dvd_pow p n.le_succ)
  transition_isClosedImmersion n := rootsUnityInclusion_isClosedImmersion R (Nat.pow_dvd_pow p n.le_succ)
  killed_by n := rootsUnity_mulByN_self R (p ^ n)
  torsionIso n := (Over.forget (Spec (CommRingCat.of R))).mapIso (rootsUnityPrimePowerComparison R p n)
  torsionIso_comp_incl n := congrArg (fun q => q.left) (rootsUnityPrimePowerComparison_spec R p n).1

@[simp] theorem rootsUnityPrimePowerTower_stage (n : ℕ) :
    (rootsUnityPrimePowerTower R p).stage n = rootsUnityCommGroupScheme R (p ^ n) := rfl

@[simp] theorem rootsUnityPrimePowerTower_transition (n : ℕ) :
    (rootsUnityPrimePowerTower R p).transition n =
      Spec.map (CommRingCat.ofHom
        (rootsUnityInclusionAlgHom R (Nat.pow_dvd_pow p n.le_succ)).toRingHom) := rfl

/-- The stage transition sends the later coordinate to the unchanged earlier coordinate. -/
theorem rootsUnityPrimePowerTower_coordinate (n : ℕ) :
    rootsUnityInclusionAlgHom R (Nat.pow_dvd_pow p n.le_succ)
      (AdjoinRoot.root ((X : R[X]) ^ (p ^ (n + 1)) - 1)) =
      AdjoinRoot.root ((X : R[X]) ^ (p ^ n) - 1) :=
  rootsUnityInclusionAlgHom_root R (Nat.pow_dvd_pow p n.le_succ)

/-- The actual record transition, with its actual over-base equation. -/
def rootsUnityPrimePowerTower_transitionOver (n : ℕ) :
    ((rootsUnityPrimePowerTower R p).stage n).overObj ⟶
      ((rootsUnityPrimePowerTower R p).stage (n + 1)).overObj :=
  Over.homMk ((rootsUnityPrimePowerTower R p).transition n)
    ((rootsUnityPrimePowerTower R p).transition_hom n)

/-- Group compatibility is proved separately because it is not a field of the record. -/
theorem rootsUnityPrimePowerTower_transition_isMonHom (n : ℕ) :
    IsMonHom (rootsUnityPrimePowerTower_transitionOver R p n) :=
  rootsUnityInclusionOver_isMonHom R (Nat.pow_dvd_pow p n.le_succ)

/-- The stored scheme isomorphism is precisely the underlying chosen group comparison. -/
theorem rootsUnityPrimePowerTower_torsionIso (n : ℕ) :
    (rootsUnityPrimePowerTower R p).torsionIso n =
      (Over.forget (Spec (CommRingCat.of R))).mapIso (rootsUnityPrimePowerComparison R p n) := rfl

/-- The same comparisons retain both group structures and both inclusion readbacks. -/
theorem rootsUnityPrimePowerTower_comparison (n : ℕ) :
    (rootsUnityPrimePowerComparison R p n).hom ≫
        ((rootsUnityPrimePowerTower R p).stage (n + 1)).torsionInclOver (p ^ n) =
      rootsUnityPrimePowerTower_transitionOver R p n ∧
    (rootsUnityPrimePowerComparison R p n).inv ≫
        rootsUnityPrimePowerTower_transitionOver R p n =
      ((rootsUnityPrimePowerTower R p).stage (n + 1)).torsionInclOver (p ^ n) ∧
    IsMonHom (rootsUnityPrimePowerComparison R p n).hom ∧
    IsMonHom (rootsUnityPrimePowerComparison R p n).inv :=
  rootsUnityPrimePowerComparison_spec R p n
end VasiuICM
