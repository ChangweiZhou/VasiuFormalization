import RequestProject.Reuse.RootsOfUnityCommGroupKernel
import RequestProject.Reuse.RootsOfUnityPrimePowerSheafDiagram
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-! The literal finite roots-of-unity inclusion is the kernel of native power multiplication. -/
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped MonObj
namespace VasiuICM
variable (R : Type u) [CommRing R]

/-- Original divisibility inclusions remain monomorphisms under the actual left-exact transport. -/
theorem rootsUnityNativeSheafInclusion_mono {a b : ℕ} [NeZero a] [NeZero b] (h : a ∣ b) :
    Mono ((rootsUnityLeftExactSheafification R).1.map (rootsUnityInclusionOver R h)) := by
  haveI : IsClosedImmersion (rootsUnityInclusion R h) := rootsUnityInclusion_isClosedImmersion R h
  haveI : Mono (rootsUnityInclusionOver R h).left := by
    change Mono (rootsUnityInclusion R h)
    infer_instance
  haveI : Mono (rootsUnityInclusionOver R h) := Over.mono_of_mono_left _
  let F := (rootsUnityLeftExactSheafification R).1
  letI : PreservesFiniteLimits F := (rootsUnityLeftExactSheafification R).2
  change Mono (F.map (rootsUnityInclusionOver R h))
  infer_instance

/-- Power followed by the literal target inclusion is exactly native multiplication. -/
theorem rootsUnityNativeSheafPower_comp_inclusion (m n : ℕ) [NeZero m] [NeZero n] :
    (rootsUnityLeftExactSheafification R).1.map (rootsUnityPowerMapOver R m n) ≫
        (rootsUnityLeftExactSheafification R).1.map
          (rootsUnityInclusionOver R (Nat.dvd_mul_left n m)) =
      (𝟙 (rootsUnityCommGroupSheaf R (m * n)).X) ^ m := by
  let F := (rootsUnityLeftExactSheafification R).1
  letI : PreservesFiniteLimits F := (rootsUnityLeftExactSheafification R).2
  letI : F.Braided := Functor.Braided.ofChosenFiniteProducts F
  let G := rootsUnityOriginalCommGrp R (m * n)
  letI : GrpObj (F.obj G.X) := (rootsUnityCommGroupSheaf R (m * n)).grp
  change F.map (rootsUnityPowerMapOver R m n) ≫
    F.map (rootsUnityInclusionOver R (Nat.dvd_mul_left n m)) = (𝟙 _) ^ m
  rw [← F.map_comp, rootsUnityPowerMapOver_comp_inclusion]
  change F.map ((𝟙 G.X) ^ m) = (𝟙 _) ^ m
  have hp : F.map ((𝟙 G.X) ^ m) = (F.map (𝟙 G.X)) ^ m :=
    map_pow (F.homMonoidHom (X := G.X) (M := G.X)) (𝟙 G.X) m
  have hi : F.map (𝟙 G.X) = 𝟙 (F.obj G.X) := F.map_id G.X
  exact hp.trans (congrArg (fun z : F.obj G.X ⟶ F.obj G.X => z ^ m) hi)

-- Mathlib v4.34: this declaration takes longer to elaborate.
set_option maxHeartbeats 1600000 in
/-- The actual finite inclusion is a pullback of native power against the native identity section. -/
theorem rootsUnityNativePowerKernel_isPullback (m n : ℕ) [NeZero m] [NeZero n] :
    IsPullback
      ((rootsUnityLeftExactSheafification R).1.map
        (rootsUnityInclusionOver R (Nat.dvd_mul_right m n)))
      (toUnit (rootsUnityCommGroupSheaf R m).X)
      ((𝟙 (rootsUnityCommGroupSheaf R (m * n)).X) ^ m)
      η[(rootsUnityCommGroupSheaf R (m * n)).X] := by
  let F := (rootsUnityLeftExactSheafification R).1
  let j : (rootsUnityCommGroupSheaf R m).X ⟶ (rootsUnityCommGroupSheaf R (m * n)).X :=
    F.map (rootsUnityInclusionOver R (Nat.dvd_mul_right m n))
  let q : (rootsUnityCommGroupSheaf R (m * n)).X ⟶ (rootsUnityCommGroupSheaf R n).X :=
    F.map (rootsUnityPowerMapOver R m n)
  let i : (rootsUnityCommGroupSheaf R n).X ⟶ (rootsUnityCommGroupSheaf R (m * n)).X :=
    F.map (rootsUnityInclusionOver R (Nat.dvd_mul_left n m))
  haveI : Mono i := rootsUnityNativeSheafInclusion_mono R (Nat.dvd_mul_left n m)
  haveI : IsMonHom i :=
    ((rootsUnityCommGroupSheafFunctor R).map
      (rootsUnityOriginalGroupInclusion R (Nat.dvd_mul_left n m))).hom.hom.isMonHom_hom
  have hpower : q ≫ i = (𝟙 (rootsUnityCommGroupSheaf R (m * n)).X) ^ m :=
    rootsUnityNativeSheafPower_comp_inclusion R m n
  let ht := Classical.choice (rootsUnitySheafKernel_diagram R m n).1
  have hjq : j ≫ q = 1 := by
    have h := (rootsUnitySheafKernel_diagram R m n).2.1.w
    exact h.trans (rootsUnitySheafKernel_unit_alignment R n _ _)
  have hw : j ≫ ((𝟙 (rootsUnityCommGroupSheaf R (m * n)).X) ^ m) =
      toUnit (rootsUnityCommGroupSheaf R m).X ≫ η[(rootsUnityCommGroupSheaf R (m * n)).X] := by
    rw [← hpower, ← Category.assoc, hjq, MonObj.one_comp]
    rfl
  apply IsPullback.of_isLimit (c := PullbackCone.mk j (toUnit _) hw)
  apply PullbackCone.isLimitAux'
  intro s
  have hk : s.fst ≫ ((𝟙 (rootsUnityCommGroupSheaf R (m * n)).X) ^ m) = 1 := by
    rw [s.condition, toUnit_unique s.snd (toUnit s.pt)]
    rfl
  let b := ht.from s.pt
  have hq : s.fst ≫ q = b ≫ F.map (MonObj.one (X := (rootsUnityCommGroupScheme R n).overObj)) := by
    apply (cancel_mono i).1
    rw [Category.assoc, hpower, rootsUnitySheafKernel_unit_alignment, MonObj.one_comp]
    exact hk
  have hex := rootsUnitySheafKernel_existsUnique_lift R m n s.pt s.fst b hq
  let l := Classical.choose hex
  have hl := (Classical.choose_spec hex).1
  have hu := (Classical.choose_spec hex).2
  refine ⟨l, hl.1, toUnit_unique _ _, ?_⟩
  intro l' hl' _
  exact hu l' ⟨hl', ht.hom_ext _ _⟩
end VasiuICM
