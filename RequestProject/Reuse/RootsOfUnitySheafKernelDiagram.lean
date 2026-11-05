import RequestProject.Reuse.RootsOfUnityPowerKernelIso
import RequestProject.Reuse.RootsOfUnityPowerCommGroupSheaf
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-! Preservation of the literal roots-of-unity kernel diagram by the same left-exact functor. -/
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped CategoryTheory.MonObj
namespace VasiuICM
variable (R : Type u) [CommRing R] (m n : ℕ) [NeZero m] [NeZero n]

/-- The actual inclusion and power map form a pullback against the original identity section. -/
theorem rootsUnityPowerKernel_isPullback :
    IsPullback (rootsUnityInclusionOver R (Nat.dvd_mul_right m n))
      (toUnit (rootsUnityCommGroupScheme R m).overObj)
      (rootsUnityPowerMapOver R m n)
      (MonObj.one (X := (rootsUnityCommGroupScheme R n).overObj)) := by
  let M := (rootsUnityCommGroupScheme R m).overObj
  let H := (rootsUnityCommGroupScheme R n).overObj
  let j := rootsUnityInclusionOver R (Nat.dvd_mul_right m n)
  let f := rootsUnityPowerMapOver R m n
  have hw : j ≫ f = toUnit M ≫ MonObj.one (X := H) :=
    rootsUnityKernelInclusion_comp_power R m n
  let t := PullbackCone.mk j (toUnit M) hw
  apply IsPullback.of_isLimit (c := t)
  apply PullbackCone.isLimitAux'
  intro s
  have hs : s.fst ≫ f = 1 := by
    calc
      s.fst ≫ f = s.snd ≫ MonObj.one (X := H) := s.condition
      _ = toUnit s.pt ≫ MonObj.one (X := H) := by
        rw [toUnit_unique s.snd (toUnit s.pt)]
      _ = 1 := rfl
  have hex := rootsUnityPowerKernel_existsUnique_lift R m n s.pt s.fst hs
  let l := Classical.choose hex
  have hl := (Classical.choose_spec hex).1
  have hu := (Classical.choose_spec hex).2
  refine ⟨l, hl, toUnit_unique _ _, ?_⟩
  intro k hk _
  exact hu k hk

/-- Bundle the literal kernel inclusion as an original commutative-group morphism. -/
def rootsUnityOriginalCommGrpKernelInclusion : rootsUnityOriginalCommGrp R m ⟶
    rootsUnityOriginalCommGrp R (m * n) := by
  letI := rootsUnityInclusionOver_isMonHom R (Nat.dvd_mul_right m n)
  exact InducedCategory.homMk (Grp.homMk (rootsUnityInclusionOver R (Nat.dvd_mul_right m n)))

/-- The same inclusion transported into internal commutative groups in sheaves. -/
def rootsUnityCommGroupSheafKernelInclusion : rootsUnityCommGroupSheaf R m ⟶
    rootsUnityCommGroupSheaf R (m * n) :=
  (rootsUnityCommGroupSheafFunctor R).map (rootsUnityOriginalCommGrpKernelInclusion R m n)

theorem rootsUnityCommGroupSheafKernelInclusion_underlying :
    (CommGrp.forget (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)))).map
      (rootsUnityCommGroupSheafKernelInclusion R m n) =
    (rootsUnityLeftExactSheafification R).1.map
      (rootsUnityInclusionOver R (Nat.dvd_mul_right m n)) := rfl

/-- Preserve the actual kernel square, its terminal corner, and the same epimorphism. -/
theorem rootsUnitySheafKernel_diagram :
    let F := (rootsUnityLeftExactSheafification R).1
    Nonempty (IsTerminal (F.obj (𝟙_ (Over (Spec (CommRingCat.of R)))))) ∧
    IsPullback (F.map (rootsUnityInclusionOver R (Nat.dvd_mul_right m n)))
      (F.map (toUnit (rootsUnityCommGroupScheme R m).overObj))
      (F.map (rootsUnityPowerMapOver R m n))
      (F.map (MonObj.one (X := (rootsUnityCommGroupScheme R n).overObj))) ∧
    Epi (F.map (rootsUnityPowerMapOver R m n)) := by
  dsimp only
  let F := (rootsUnityLeftExactSheafification R).1
  letI : PreservesFiniteLimits F := (rootsUnityLeftExactSheafification R).2
  refine ⟨?_, F.map_isPullback (rootsUnityPowerKernel_isPullback R m n), ?_⟩
  · exact ⟨IsTerminal.isTerminalObj F _ isTerminalTensorUnit⟩
  · exact rootsUnityPowerSheafificationMap_epi R m n

/-- The transported diagram gives the full unique lifting property in the sheaf category. -/
theorem rootsUnitySheafKernel_existsUnique_lift :
    let F := (rootsUnityLeftExactSheafification R).1
    ∀ (T : Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)))
      (a : T ⟶ F.obj (rootsUnityCommGroupScheme R (m * n)).overObj)
      (b : T ⟶ F.obj (𝟙_ (Over (Spec (CommRingCat.of R)))))
      (_ : a ≫ F.map (rootsUnityPowerMapOver R m n) =
        b ≫ F.map (MonObj.one (X := (rootsUnityCommGroupScheme R n).overObj))),
      ∃! l : T ⟶ F.obj (rootsUnityCommGroupScheme R m).overObj,
        l ≫ F.map (rootsUnityInclusionOver R (Nat.dvd_mul_right m n)) = a ∧
        l ≫ F.map (toUnit (rootsUnityCommGroupScheme R m).overObj) = b := by
  dsimp only
  intro T a b h
  have hp := (rootsUnitySheafKernel_diagram R m n).2.1
  refine ⟨hp.lift a b h, ⟨hp.lift_fst a b h, hp.lift_snd a b h⟩, ?_⟩
  intro l hl
  apply hp.hom_ext
  · exact hl.1.trans (hp.lift_fst a b h).symm
  · exact hl.2.trans (hp.lift_snd a b h).symm
end VasiuICM
