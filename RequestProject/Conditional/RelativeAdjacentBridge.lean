import RequestProject.Conditional.RawCompletedStageSystem
import RequestProject.Conditional.CompletedInvariantBaseChange

/-!
# The relative adjacent algebra

This module constructs the relative adjacent algebra
`Sᵢ ⊗[Dᵢ] Dᵢ₁` required in the completed local `(2)`-group argument.  The
section-selected factor of this tensor algebra is compared to, rather than
identified definitionally with, the independently selected factor of `Dᵢ₁`.
-/

universe uRF

namespace VasiuICM.Conditional

open scoped TensorProduct
open VasiuICM.Verified

variable {R V : Type*} [CommRing R] [IsLocalRing R] [HenselianLocalRing R]
  [CommRing V] [Algebra R V] [IsLocalRing V]

/-- **Relative-adjacent raw system.**  This extends the raw completed semilocal
stage system by exactly the finite order-two quotient, its action on each raw
adjacent algebra, its fixed-ring identity, and module-finiteness.  These are the
completed/localized counterparts of the adjacent quotient data in the verified
global tower; no étaleness or adjacent alternative is included. -/
structure RawCompletedTwoGroupStageSystem (R V : Type*)
    [CommRing R] [IsLocalRing R] [HenselianLocalRing R]
    [CommRing V] [Algebra R V] [IsLocalRing V]
    extends RawCompletedStageSystem R V where
  /-- The actual adjacent quotient at each stage. -/
  AdjacentQuotient : ℕ → Type*
  /-- Group structures on adjacent quotients. -/
  adjacentGroup : ∀ i, Group (AdjacentQuotient i)
  /-- Finite structures on adjacent quotients. -/
  adjacentFintype : ∀ i, Fintype (AdjacentQuotient i)
  /-- Every quotient occurring in the tower has order two. -/
  adjacentCardTwo : ∀ i < length, letI := adjacentFintype i;
    Fintype.card (AdjacentQuotient i) = 2
  /-- The quotient acts on the next raw stage over the preceding raw stage. -/
  adjacentAction : ∀ i, (hi : i < length) →
    letI := stageCommRing i; letI := stageAlgebra i
    letI := stageCommRing (i + 1); letI := stageAlgebra (i + 1)
    letI : Algebra (SemilocalStage i) (SemilocalStage (i + 1)) :=
      (semilocalStageMap i).toRingHom.toAlgebra
    letI := adjacentGroup i
    AdjacentQuotient i →*
      (SemilocalStage (i + 1) ≃ₐ[SemilocalStage i] SemilocalStage (i + 1))
  /-- The image of the preceding stage is the invariant subring;
  injectivity is recorded separately by `adjacentMapInjective`. -/
  adjacentInvariant : ∀ i, (hi : i < length) →
    letI := stageCommRing i; letI := stageAlgebra i
    letI := stageCommRing (i + 1); letI := stageAlgebra (i + 1)
    letI : Algebra (SemilocalStage i) (SemilocalStage (i + 1)) :=
      (semilocalStageMap i).toRingHom.toAlgebra
    letI := adjacentGroup i
    letI : MulSemiringAction (AdjacentQuotient i) (SemilocalStage (i + 1)) :=
      MulSemiringAction.compHom _ (adjacentAction i hi)
    Algebra.IsInvariant (SemilocalStage i) (SemilocalStage (i + 1))
      (AdjacentQuotient i)
  /-- The adjacent invariant-stage map is injective: the preceding stage is
  embedded as, rather than merely mapped onto, the invariant subring. -/
  adjacentMapInjective : ∀ i, (hi : i < length) →
    letI := stageCommRing i; letI := stageAlgebra i
    letI := stageCommRing (i + 1); letI := stageAlgebra (i + 1)
    Function.Injective (semilocalStageMap i)
  /-- Every raw adjacent extension is module-finite. -/
  adjacentFinite : ∀ i, (hi : i < length) →
    letI := stageCommRing i; letI := stageAlgebra i
    letI := stageCommRing (i + 1); letI := stageAlgebra (i + 1)
    letI : Algebra (SemilocalStage i) (SemilocalStage (i + 1)) :=
      (semilocalStageMap i).toRingHom.toAlgebra
    Module.Finite (SemilocalStage i) (SemilocalStage (i + 1))

namespace RawCompletedTwoGroupStageSystem

/-- **Adjacent-stage faithfulness.** The corrected raw invariant-stage
interface makes the actual adjacent algebra map injective, hence its scalar
action is faithful. -/
theorem adjacentFaithful (T : RawCompletedTwoGroupStageSystem R V)
    (i : ℕ) (hi : i < T.length) :
    letI := T.stageCommRing i
    letI := T.stageAlgebra i
    letI := T.stageCommRing (i + 1)
    letI := T.stageAlgebra (i + 1)
    letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
      (T.semilocalStageMap i).toRingHom.toAlgebra
    FaithfulSMul (T.SemilocalStage i) (T.SemilocalStage (i + 1)) := by
  letI := T.stageCommRing i
  letI := T.stageAlgebra i
  letI := T.stageCommRing (i + 1)
  letI := T.stageAlgebra (i + 1)
  letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
    (T.semilocalStageMap i).toRingHom.toAlgebra
  rw [faithfulSMul_iff_algebraMap_injective]
  change Function.Injective (T.semilocalStageMap i)
  exact T.adjacentMapInjective i hi

/-- **Raw-stage projection to the selected factor.**  This is the relevant
factor projection `Dᵢ → Sᵢ`; it is not the selected transition `Sᵢ → Sᵢ₁`. -/
noncomputable def rawStageToSelected (T : RawCompletedTwoGroupStageSystem R V)
    (i : ℕ) :
    letI := T.stageCommRing i; letI := T.stageAlgebra i
    let P := T.stageDecomposition i
    let j := selectedFactorIndex (P := P) (T.stageSection i)
    letI := P.factor_commRing j; letI := P.factor_algebra j
    T.SemilocalStage i →ₐ[R] T.SelectedCompletedStage i := by
  letI := T.stageCommRing i
  letI := T.stageAlgebra i
  exact (T.stageDecomposition i).factorProjection _

/-
**Compatibility of the raw factor projection and selected section.**  The
selected section `Sᵢ → V`, composed with `Dᵢ → Sᵢ`, is the original raw stage
section `Dᵢ → V`.
-/
theorem selectedSection_comp_rawStageToSelected
    (T : RawCompletedTwoGroupStageSystem R V) (i : ℕ) :
    letI := T.stageCommRing i; letI := T.stageAlgebra i
    let P := T.stageDecomposition i
    let j := selectedFactorIndex (P := P) (T.stageSection i)
    letI := P.factor_commRing j; letI := P.factor_algebra j
    (selectedCompletedFactorSection (P := P) (T.stageSection i)).comp
      (T.rawStageToSelected i) = T.stageSection i := by
  unfold RawCompletedTwoGroupStageSystem.rawStageToSelected;
  grind +suggestions

/-- **Relative adjacent algebra.**  For adjacent raw stages `Dᵢ → Dᵢ₁` and the
preceding selected factor `Sᵢ`, this is the actual scalar extension
`Eᵢ = Sᵢ ⊗[Dᵢ] Dᵢ₁`. -/
abbrev RelativeAdjacentAlgebra (T : RawCompletedTwoGroupStageSystem R V)
    (i : ℕ) : Type _ :=
  letI := T.stageCommRing i; letI := T.stageAlgebra i
  let P := T.stageDecomposition i
  let j := selectedFactorIndex (P := P) (T.stageSection i)
  letI := P.factor_commRing j; letI := P.factor_algebra j
  letI := T.stageCommRing (i + 1); letI := T.stageAlgebra (i + 1)
  letI : Algebra (T.SemilocalStage i) (T.SelectedCompletedStage i) :=
    (T.rawStageToSelected i).toRingHom.toAlgebra
  letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
    (T.semilocalStageMap i).toRingHom.toAlgebra
  CompletedBaseChange (T.SemilocalStage i) (T.SelectedCompletedStage i)
    (T.SemilocalStage (i + 1))

/-
**Module-finiteness of the relative adjacent algebra.**  This is base change
of raw adjacent module-finiteness from `Dᵢ` to `Sᵢ`.
-/
theorem relativeAdjacent_moduleFinite (T : RawCompletedTwoGroupStageSystem R V)
    (i : ℕ) (hi : i < T.length) :
    letI := T.stageCommRing i; letI := T.stageAlgebra i
    let P := T.stageDecomposition i
    let j := selectedFactorIndex (P := P) (T.stageSection i)
    letI := P.factor_commRing j; letI := P.factor_algebra j
    letI := T.stageCommRing (i + 1); letI := T.stageAlgebra (i + 1)
    letI : Algebra (T.SemilocalStage i) (T.SelectedCompletedStage i) :=
      (T.rawStageToSelected i).toRingHom.toAlgebra
    letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
      (T.semilocalStageMap i).toRingHom.toAlgebra
    Module.Finite (T.SelectedCompletedStage i) (T.RelativeAdjacentAlgebra i) := by
  have := @completedBaseChange_moduleFinite;
  convert this _ _ _;
  convert T.adjacentFinite i hi

/-- **Relative quotient action.**  The actual quotient acts on the second tensor
factor of `Sᵢ ⊗[Dᵢ] Dᵢ₁`; no action is transported from a selected factor. -/
noncomputable def relativeAdjacentAction (T : RawCompletedTwoGroupStageSystem R V)
    (i : ℕ) (hi : i < T.length) :
    letI := T.stageCommRing i; letI := T.stageAlgebra i
    let P := T.stageDecomposition i
    let j := selectedFactorIndex (P := P) (T.stageSection i)
    letI := P.factor_commRing j; letI := P.factor_algebra j
    letI := T.stageCommRing (i + 1); letI := T.stageAlgebra (i + 1)
    letI : Algebra (T.SemilocalStage i) (T.SelectedCompletedStage i) :=
      (T.rawStageToSelected i).toRingHom.toAlgebra
    letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
      (T.semilocalStageMap i).toRingHom.toAlgebra
    letI := T.adjacentGroup i
    T.AdjacentQuotient i →*
      (T.RelativeAdjacentAlgebra i ≃ₐ[T.SelectedCompletedStage i]
        T.RelativeAdjacentAlgebra i) := by
  letI := T.stageCommRing i
  letI := T.stageAlgebra i
  let P := T.stageDecomposition i
  let j := selectedFactorIndex (P := P) (T.stageSection i)
  letI := P.factor_commRing j
  letI := P.factor_algebra j
  letI := T.stageCommRing (i + 1)
  letI := T.stageAlgebra (i + 1)
  letI : Algebra (T.SemilocalStage i) (T.SelectedCompletedStage i) :=
    (T.rawStageToSelected i).toRingHom.toAlgebra
  letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
    (T.semilocalStageMap i).toRingHom.toAlgebra
  letI := T.adjacentGroup i
  exact completedAdjacentAction (A := T.SemilocalStage i)
    (R := T.SelectedCompletedStage i) (T.adjacentAction i hi)

/-
**Pure-tensor formula for the relative quotient action.**
-/
@[simp] theorem relativeAdjacentAction_tmul
    (T : RawCompletedTwoGroupStageSystem R V) (i : ℕ) (hi : i < T.length)
    (q : T.AdjacentQuotient i) (s : T.SelectedCompletedStage i)
    (d : T.SemilocalStage (i + 1)) :
    letI := T.stageCommRing i; letI := T.stageAlgebra i
    let P := T.stageDecomposition i
    let j := selectedFactorIndex (P := P) (T.stageSection i)
    letI := P.factor_commRing j; letI := P.factor_algebra j
    letI := T.stageCommRing (i + 1); letI := T.stageAlgebra (i + 1)
    letI : Algebra (T.SemilocalStage i) (T.SelectedCompletedStage i) :=
      (T.rawStageToSelected i).toRingHom.toAlgebra
    letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
      (T.semilocalStageMap i).toRingHom.toAlgebra
    letI := T.adjacentGroup i
    T.relativeAdjacentAction i hi q (s ⊗ₜ[T.SemilocalStage i] d) =
      s ⊗ₜ[T.SemilocalStage i] T.adjacentAction i hi q d := by
  convert completedAdjacentAction_tmul _ q s d
  all_goals try rfl

end RawCompletedTwoGroupStageSystem
end VasiuICM.Conditional
namespace VasiuICM.Conditional.RawCompletedTwoGroupStageSystem

variable {R V : Type*} [CommRing R] [IsLocalRing R] [HenselianLocalRing R]
  [CommRing V] [Algebra R V] [IsLocalRing V]

/-
**Selected section as a raw-stage algebra map.**  After installing the
algebra structures induced by `Dᵢ → Sᵢ` and `Dᵢ → V`, the selected section is a
`Dᵢ`-algebra map.
-/
noncomputable def selectedStageSectionAsRawAlgHom
    (T : RawCompletedTwoGroupStageSystem R V) (i : ℕ) :
    letI := T.stageCommRing i; letI := T.stageAlgebra i
    let P := T.stageDecomposition i
    let j := selectedFactorIndex (P := P) (T.stageSection i)
    letI := P.factor_commRing j; letI := P.factor_algebra j
    letI : Algebra (T.SemilocalStage i) (T.SelectedCompletedStage i) :=
      (T.rawStageToSelected i).toRingHom.toAlgebra
    letI : Algebra (T.SemilocalStage i) V :=
      (T.stageSection i).toRingHom.toAlgebra
    T.SelectedCompletedStage i →ₐ[T.SemilocalStage i] V := by
  letI := T.stageCommRing i
  letI := T.stageAlgebra i
  let P := T.stageDecomposition i
  let j := selectedFactorIndex (P := P) (T.stageSection i)
  letI := P.factor_commRing j
  letI := P.factor_algebra j
  letI : Algebra (T.SemilocalStage i) (T.SelectedCompletedStage i) :=
    (T.rawStageToSelected i).toRingHom.toAlgebra
  letI : Algebra (T.SemilocalStage i) V := (T.stageSection i).toRingHom.toAlgebra
  let f := selectedCompletedFactorSection (P := P) (T.stageSection i)
  refine { f.toRingHom with commutes' := ?_ }
  intro x
  exact congrArg (fun h => h x) (T.selectedSection_comp_rawStageToSelected i)

/-
**Next raw section as a preceding-raw-stage algebra map.**  Compatibility of
raw sections makes `Dᵢ₁ → V` a `Dᵢ`-algebra map.
-/
noncomputable def nextRawStageSectionAsRawAlgHom
    (T : RawCompletedTwoGroupStageSystem R V) (i : ℕ) :
    letI := T.stageCommRing i; letI := T.stageAlgebra i
    letI := T.stageCommRing (i + 1); letI := T.stageAlgebra (i + 1)
    letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
      (T.semilocalStageMap i).toRingHom.toAlgebra
    letI : Algebra (T.SemilocalStage i) V :=
      (T.stageSection i).toRingHom.toAlgebra
    T.SemilocalStage (i + 1) →ₐ[T.SemilocalStage i] V := by
  letI := T.stageCommRing i
  letI := T.stageAlgebra i
  letI := T.stageCommRing (i + 1)
  letI := T.stageAlgebra (i + 1)
  letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
    (T.semilocalStageMap i).toRingHom.toAlgebra
  letI : Algebra (T.SemilocalStage i) V := (T.stageSection i).toRingHom.toAlgebra
  refine { (T.stageSection (i + 1)).toRingHom with commutes' := ?_ }
  intro x
  exact congrArg (fun h => h x) (T.sectionCompatible i)

/-
**Relative tensor section.**  The compatible maps `Sᵢ → V` and `Dᵢ₁ → V`
induce `Eᵢ = Sᵢ ⊗[Dᵢ] Dᵢ₁ → V`.  It is regarded as an `Sᵢ`-algebra map via the
selected section; no fraction-field extension occurs.
-/
noncomputable def relativeAdjacentSection
    (T : RawCompletedTwoGroupStageSystem R V) (i : ℕ) :
    letI := T.stageCommRing i; letI := T.stageAlgebra i
    let P := T.stageDecomposition i
    let j := selectedFactorIndex (P := P) (T.stageSection i)
    letI := P.factor_commRing j; letI := P.factor_algebra j
    letI := T.stageCommRing (i + 1); letI := T.stageAlgebra (i + 1)
    letI : Algebra (T.SemilocalStage i) (T.SelectedCompletedStage i) :=
      (T.rawStageToSelected i).toRingHom.toAlgebra
    letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
      (T.semilocalStageMap i).toRingHom.toAlgebra
    letI : Algebra (T.SemilocalStage i) V :=
      (T.stageSection i).toRingHom.toAlgebra
    letI : Algebra (T.SelectedCompletedStage i) V :=
      (selectedCompletedFactorSection (P := P) (T.stageSection i)).toRingHom.toAlgebra
    T.RelativeAdjacentAlgebra i →ₐ[T.SelectedCompletedStage i] V := by
  letI := T.stageCommRing i
  letI := T.stageAlgebra i
  let P := T.stageDecomposition i
  let j := selectedFactorIndex (P := P) (T.stageSection i)
  letI := P.factor_commRing j
  letI := P.factor_algebra j
  letI := T.stageCommRing (i + 1)
  letI := T.stageAlgebra (i + 1)
  letI : Algebra (T.SemilocalStage i) (T.SelectedCompletedStage i) :=
    (T.rawStageToSelected i).toRingHom.toAlgebra
  letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
    (T.semilocalStageMap i).toRingHom.toAlgebra
  letI : Algebra (T.SemilocalStage i) V := (T.stageSection i).toRingHom.toAlgebra
  letI : Algebra (T.SelectedCompletedStage i) V :=
    (selectedCompletedFactorSection (P := P) (T.stageSection i)).toRingHom.toAlgebra
  let f := Algebra.TensorProduct.productMap
    (T.selectedStageSectionAsRawAlgHom i) (T.nextRawStageSectionAsRawAlgHom i)
  refine { f.toRingHom with commutes' := ?_ }
  intro s
  change f (s ⊗ₜ[T.SemilocalStage i] 1) = _
  simp [f]
  rfl

/-
**Pure-tensor formula for the relative section.**
-/
@[simp] theorem relativeAdjacentSection_tmul
    (T : RawCompletedTwoGroupStageSystem R V) (i : ℕ)
    (s : T.SelectedCompletedStage i) (d : T.SemilocalStage (i + 1)) :
    letI := T.stageCommRing i; letI := T.stageAlgebra i
    let P := T.stageDecomposition i
    let j := selectedFactorIndex (P := P) (T.stageSection i)
    letI := P.factor_commRing j; letI := P.factor_algebra j
    letI := T.stageCommRing (i + 1); letI := T.stageAlgebra (i + 1)
    letI : Algebra (T.SemilocalStage i) (T.SelectedCompletedStage i) :=
      (T.rawStageToSelected i).toRingHom.toAlgebra
    letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
      (T.semilocalStageMap i).toRingHom.toAlgebra
    letI : Algebra (T.SemilocalStage i) V :=
      (T.stageSection i).toRingHom.toAlgebra
    letI : Algebra (T.SelectedCompletedStage i) V :=
      (selectedCompletedFactorSection (P := P) (T.stageSection i)).toRingHom.toAlgebra
    T.relativeAdjacentSection i (s ⊗ₜ[T.SemilocalStage i] d) =
      selectedCompletedFactorSection (P := P) (T.stageSection i) s *
        T.stageSection (i + 1) d := by
  rfl

/-
**Left inclusion formula for the relative section.**
-/
@[simp] theorem relativeAdjacentSection_includeLeft
    (T : RawCompletedTwoGroupStageSystem R V) (i : ℕ)
    (s : T.SelectedCompletedStage i) :
    letI := T.stageCommRing i; letI := T.stageAlgebra i
    let P := T.stageDecomposition i
    let j := selectedFactorIndex (P := P) (T.stageSection i)
    letI := P.factor_commRing j; letI := P.factor_algebra j
    letI := T.stageCommRing (i + 1); letI := T.stageAlgebra (i + 1)
    letI : Algebra (T.SemilocalStage i) (T.SelectedCompletedStage i) :=
      (T.rawStageToSelected i).toRingHom.toAlgebra
    letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
      (T.semilocalStageMap i).toRingHom.toAlgebra
    letI : Algebra (T.SemilocalStage i) V := (T.stageSection i).toRingHom.toAlgebra
    letI : Algebra (T.SelectedCompletedStage i) V :=
      (selectedCompletedFactorSection (P := P) (T.stageSection i)).toRingHom.toAlgebra
    T.relativeAdjacentSection i (s ⊗ₜ[T.SemilocalStage i] 1) =
      selectedCompletedFactorSection (P := P) (T.stageSection i) s := by
  unfold RawCompletedTwoGroupStageSystem.relativeAdjacentSection;
  convert T.selectedSection_comp_rawStageToSelected i;
  constructor <;> intro h <;> simp_all +decide [ funext_iff, AlgHom.ext_iff ];
  · exact fun x => congrArg ( fun f => f x ) ( T.selectedSection_comp_rawStageToSelected i );
  · convert mul_one _;
    convert T.nextRawStageSectionAsRawAlgHom i |>.map_one
    -- Mathlib v4.31: `convert` leaves coercion goals that hold by `rfl`.
    all_goals try rfl

/-
**Right inclusion formula for the relative section.**
-/
@[simp] theorem relativeAdjacentSection_includeRight
    (T : RawCompletedTwoGroupStageSystem R V) (i : ℕ)
    (d : T.SemilocalStage (i + 1)) :
    letI := T.stageCommRing i; letI := T.stageAlgebra i
    let P := T.stageDecomposition i
    let j := selectedFactorIndex (P := P) (T.stageSection i)
    letI := P.factor_commRing j; letI := P.factor_algebra j
    letI := T.stageCommRing (i + 1); letI := T.stageAlgebra (i + 1)
    letI : Algebra (T.SemilocalStage i) (T.SelectedCompletedStage i) :=
      (T.rawStageToSelected i).toRingHom.toAlgebra
    letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
      (T.semilocalStageMap i).toRingHom.toAlgebra
    letI : Algebra (T.SemilocalStage i) V := (T.stageSection i).toRingHom.toAlgebra
    letI : Algebra (T.SelectedCompletedStage i) V :=
      (selectedCompletedFactorSection (P := P) (T.stageSection i)).toRingHom.toAlgebra
    T.relativeAdjacentSection i (1 ⊗ₜ[T.SemilocalStage i] d) =
      T.stageSection (i + 1) d := by
  simp +decide [ Algebra.TensorProduct.productMap ];
  convert one_mul _;
  convert T.selectedStageSectionAsRawAlgHom i |>.map_one
  all_goals try rfl

end VasiuICM.Conditional.RawCompletedTwoGroupStageSystem
namespace VasiuICM.Conditional.RawCompletedTwoGroupStageSystem

variable {R V : Type*} [CommRing R] [IsLocalRing R] [HenselianLocalRing R]
  [CommRing V] [Algebra R V] [IsLocalRing V]

/-- **Relative invariant-ring identity.**  Reynolds base change identifies the
invariants of `Eᵢ = Sᵢ ⊗[Dᵢ] Dᵢ₁` with `Sᵢ`.  In the intended odd-residue-
characteristic application, `hTwo` is obtained on the bottom completed base and
mapped to `Sᵢ`; it is not additional adjacent action data. -/
theorem relativeAdjacent_isInvariant
    (T : RawCompletedTwoGroupStageSystem R V) (i : ℕ) (hi : i < T.length)
    (hTwo : IsUnit (2 : R)) :
    letI := T.stageCommRing i; letI := T.stageAlgebra i
    let P := T.stageDecomposition i
    let j := selectedFactorIndex (P := P) (T.stageSection i)
    letI := P.factor_commRing j; letI := P.factor_algebra j
    letI := T.stageCommRing (i + 1); letI := T.stageAlgebra (i + 1)
    letI : Algebra (T.SemilocalStage i) (T.SelectedCompletedStage i) :=
      (T.rawStageToSelected i).toRingHom.toAlgebra
    letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
      (T.semilocalStageMap i).toRingHom.toAlgebra
    letI := T.adjacentGroup i
    letI := T.adjacentFintype i
    letI : MulSemiringAction (T.AdjacentQuotient i) (T.RelativeAdjacentAlgebra i) :=
      MulSemiringAction.compHom _ (T.relativeAdjacentAction i hi)
    Algebra.IsInvariant (T.SelectedCompletedStage i) (T.RelativeAdjacentAlgebra i)
      (T.AdjacentQuotient i) := by
  letI := T.stageCommRing i
  letI := T.stageAlgebra i
  let P := T.stageDecomposition i
  let j := selectedFactorIndex (P := P) (T.stageSection i)
  letI := P.factor_commRing j
  letI := P.factor_algebra j
  letI := T.stageCommRing (i + 1)
  letI := T.stageAlgebra (i + 1)
  letI : Algebra (T.SemilocalStage i) (T.SelectedCompletedStage i) :=
    (T.rawStageToSelected i).toRingHom.toAlgebra
  letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
    (T.semilocalStageMap i).toRingHom.toAlgebra
  letI := T.adjacentGroup i
  letI := T.adjacentFintype i
  have hTwoSelected : IsUnit (2 : T.SelectedCompletedStage i) := by
    rw [← map_ofNat (algebraMap R (T.SelectedCompletedStage i)) 2]
    exact hTwo.map (algebraMap R (T.SelectedCompletedStage i))
  exact isInvariant_baseChange_orderTwo (T.adjacentAction i hi)
    (T.adjacentInvariant i hi) (T.adjacentCardTwo i hi) hTwoSelected

/-- **Standard decomposition input for the relative algebra.**  This narrow
package contains only standard henselian finite-algebra decomposition data,
functoriality, normality of local factors, and faithfulness.  The field
`selectedBaseHenselian` records the standard fact that a finite local algebra
over a henselian local ring is henselian.  It contains no transitivity, factor
count, swap action, adjacent alternative, quadratic data, or étaleness. -/
structure RelativeAdjacentStandardData
    (T : RawCompletedTwoGroupStageSystem R V) (i : ℕ) where
  /-- Standard henselianity of the finite selected local base. -/
  selectedBaseHenselian :
    letI := T.stageCommRing i; letI := T.stageAlgebra i
    let P := T.stageDecomposition i
    let j := selectedFactorIndex (P := P) (T.stageSection i)
    letI := P.factor_commRing j
    HenselianLocalRing (T.SelectedCompletedStage i)
  /-- Standard finite henselian decomposition of the relative tensor algebra. -/
  decomposition :
    letI := T.stageCommRing i; letI := T.stageAlgebra i
    let P := T.stageDecomposition i
    let j := selectedFactorIndex (P := P) (T.stageSection i)
    letI := P.factor_commRing j; letI := P.factor_algebra j
    letI := P.factor_local j; letI := selectedBaseHenselian
    letI := T.stageCommRing (i + 1); letI := T.stageAlgebra (i + 1)
    letI : Algebra (T.SemilocalStage i) (T.SelectedCompletedStage i) :=
      (T.rawStageToSelected i).toRingHom.toAlgebra
    letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
      (T.semilocalStageMap i).toRingHom.toAlgebra
    -- Lean 4.31: name the factor universe, no longer inferred for fields.
    HenselianFiniteAlgebraDecomposition.{_, _, uRF} (T.SelectedCompletedStage i)
      (T.RelativeAdjacentAlgebra i)
  /-- Standard functoriality of the relative decomposition. -/
  functoriality :
    letI := T.stageCommRing i; letI := T.stageAlgebra i
    let P := T.stageDecomposition i
    let j := selectedFactorIndex (P := P) (T.stageSection i)
    letI := P.factor_commRing j; letI := P.factor_algebra j
    letI := P.factor_local j; letI := selectedBaseHenselian
    letI := T.stageCommRing (i + 1); letI := T.stageAlgebra (i + 1)
    letI : Algebra (T.SemilocalStage i) (T.SelectedCompletedStage i) :=
      (T.rawStageToSelected i).toRingHom.toAlgebra
    letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
      (T.semilocalStageMap i).toRingHom.toAlgebra
    HenselianFactorFunctoriality decomposition
  /-- Standard normal-domain inheritance for every relative local factor. -/
  normalFactors :
    letI := T.stageCommRing i; letI := T.stageAlgebra i
    let P := T.stageDecomposition i
    let j := selectedFactorIndex (P := P) (T.stageSection i)
    letI := P.factor_commRing j; letI := P.factor_algebra j
    letI := P.factor_local j; letI := selectedBaseHenselian
    letI := T.stageCommRing (i + 1); letI := T.stageAlgebra (i + 1)
    letI : Algebra (T.SemilocalStage i) (T.SelectedCompletedStage i) :=
      (T.rawStageToSelected i).toRingHom.toAlgebra
    letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
      (T.semilocalStageMap i).toRingHom.toAlgebra
    NormalLocalFactorPackage decomposition
  /-- Faithfulness of the relative algebra over the selected base. -/
  faithful :
    letI := T.stageCommRing i; letI := T.stageAlgebra i
    let P := T.stageDecomposition i
    let j := selectedFactorIndex (P := P) (T.stageSection i)
    letI := P.factor_commRing j; letI := P.factor_algebra j
    letI := P.factor_local j; letI := selectedBaseHenselian
    letI := T.stageCommRing (i + 1); letI := T.stageAlgebra (i + 1)
    letI : Algebra (T.SemilocalStage i) (T.SelectedCompletedStage i) :=
      (T.rawStageToSelected i).toRingHom.toAlgebra
    letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
      (T.semilocalStageMap i).toRingHom.toAlgebra
    FaithfulSMul (T.SelectedCompletedStage i) (T.RelativeAdjacentAlgebra i)

end VasiuICM.Conditional.RawCompletedTwoGroupStageSystem

namespace VasiuICM.Conditional.RawCompletedTwoGroupStageSystem

variable {R V : Type*} [CommRing R] [IsLocalRing R] [HenselianLocalRing R]
  [CommRing V] [Algebra R V] [IsLocalRing V]

/-- **The section-selected factor of the relative adjacent tensor algebra.**
This is `Fᵢ`; it is deliberately a separate object from `Sᵢ₁`. -/
abbrev RelativeSelectedFactor (T : RawCompletedTwoGroupStageSystem R V) (i : ℕ)
    (D : RelativeAdjacentStandardData T i) : Type _ :=
  letI := T.stageCommRing i; letI := T.stageAlgebra i
  let P := T.stageDecomposition i
  let j := selectedFactorIndex (P := P) (T.stageSection i)
  letI := P.factor_commRing j; letI := P.factor_algebra j; letI := P.factor_local j
  letI := D.selectedBaseHenselian
  letI := T.stageCommRing (i + 1); letI := T.stageAlgebra (i + 1)
  letI : Algebra (T.SemilocalStage i) (T.SelectedCompletedStage i) :=
    (T.rawStageToSelected i).toRingHom.toAlgebra
  letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
    (T.semilocalStageMap i).toRingHom.toAlgebra
  letI : Algebra (T.SemilocalStage i) V := (T.stageSection i).toRingHom.toAlgebra
  letI : Algebra (T.SelectedCompletedStage i) V :=
    (selectedCompletedFactorSection (P := P) (T.stageSection i)).toRingHom.toAlgebra
  SelectedCompletedFactor (P := D.decomposition) (T.relativeAdjacentSection i)

/-
**Map from the next raw stage into the relative algebra.**  This is the
right tensor inclusion `d ↦ 1 ⊗ d`, retained as an `R`-algebra map.
-/
noncomputable def nextRawStageToRelative
    (T : RawCompletedTwoGroupStageSystem R V) (i : ℕ) :
    letI := T.stageCommRing i; letI := T.stageAlgebra i
    let P := T.stageDecomposition i
    let j := selectedFactorIndex (P := P) (T.stageSection i)
    letI := P.factor_commRing j; letI := P.factor_algebra j
    letI := T.stageCommRing (i + 1); letI := T.stageAlgebra (i + 1)
    letI : Algebra (T.SemilocalStage i) (T.SelectedCompletedStage i) :=
      (T.rawStageToSelected i).toRingHom.toAlgebra
    letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
      (T.semilocalStageMap i).toRingHom.toAlgebra
    T.SemilocalStage (i + 1) →ₐ[R] T.RelativeAdjacentAlgebra i := by
  letI := T.stageCommRing i
  letI := T.stageAlgebra i
  let P := T.stageDecomposition i
  let j := selectedFactorIndex (P := P) (T.stageSection i)
  letI := P.factor_commRing j
  letI := P.factor_algebra j
  letI := T.stageCommRing (i + 1)
  letI := T.stageAlgebra (i + 1)
  letI : Algebra (T.SemilocalStage i) (T.SelectedCompletedStage i) :=
    (T.rawStageToSelected i).toRingHom.toAlgebra
  letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
    (T.semilocalStageMap i).toRingHom.toAlgebra
  let f := Algebra.TensorProduct.includeRight (R := T.SemilocalStage i)
    (A := T.SelectedCompletedStage i) (B := T.SemilocalStage (i + 1))
  refine { f.toRingHom with commutes' := ?_ }
  intro r
  simp [f]

/-
**Pure-tensor formula for the next-stage inclusion.**
-/
@[simp] theorem nextRawStageToRelative_apply
    (T : RawCompletedTwoGroupStageSystem R V) (i : ℕ)
    (d : T.SemilocalStage (i + 1)) :
    letI := T.stageCommRing i; letI := T.stageAlgebra i
    let P := T.stageDecomposition i
    let j := selectedFactorIndex (P := P) (T.stageSection i)
    letI := P.factor_commRing j; letI := P.factor_algebra j
    letI := T.stageCommRing (i + 1); letI := T.stageAlgebra (i + 1)
    letI : Algebra (T.SemilocalStage i) (T.SelectedCompletedStage i) :=
      (T.rawStageToSelected i).toRingHom.toAlgebra
    letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
      (T.semilocalStageMap i).toRingHom.toAlgebra
    T.nextRawStageToRelative i d = 1 ⊗ₜ[T.SemilocalStage i] d := by
  unfold RawCompletedTwoGroupStageSystem.nextRawStageToRelative; rfl;

end VasiuICM.Conditional.RawCompletedTwoGroupStageSystem
namespace VasiuICM.Conditional.RawCompletedTwoGroupStageSystem

variable {R V : Type*} [CommRing R] [IsLocalRing R] [HenselianLocalRing R]
  [CommRing V] [Algebra R V] [IsLocalRing V]

/-
**Map from the relative tensor algebra to the independently selected next
factor.**  It is induced by the selected transition `Sᵢ → Sᵢ₁` and the next raw
factor projection `Dᵢ₁ → Sᵢ₁`, which agree on `Dᵢ`.
-/
noncomputable def relativeToNextSelected
    (T : RawCompletedTwoGroupStageSystem R V) (i : ℕ) :
    letI := T.stageCommRing i; letI := T.stageAlgebra i
    let Pi := T.stageDecomposition i
    let ji := selectedFactorIndex (P := Pi) (T.stageSection i)
    letI := Pi.factor_commRing ji; letI := Pi.factor_algebra ji
    letI := T.stageCommRing (i + 1); letI := T.stageAlgebra (i + 1)
    let Pn := T.stageDecomposition (i + 1)
    let jn := selectedFactorIndex (P := Pn) (T.stageSection (i + 1))
    letI := Pn.factor_commRing jn; letI := Pn.factor_algebra jn
    letI : Algebra (T.SemilocalStage i) (T.SelectedCompletedStage i) :=
      (T.rawStageToSelected i).toRingHom.toAlgebra
    letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
      (T.semilocalStageMap i).toRingHom.toAlgebra
    T.RelativeAdjacentAlgebra i →ₐ[R] T.SelectedCompletedStage (i + 1) := by
  letI := T.stageCommRing i
  letI := T.stageAlgebra i
  let Pi := T.stageDecomposition i
  let ji := selectedFactorIndex (P := Pi) (T.stageSection i)
  letI := Pi.factor_commRing ji
  letI := Pi.factor_algebra ji
  letI := T.stageCommRing (i + 1)
  letI := T.stageAlgebra (i + 1)
  let Pn := T.stageDecomposition (i + 1)
  let jn := selectedFactorIndex (P := Pn) (T.stageSection (i + 1))
  letI := Pn.factor_commRing jn
  letI := Pn.factor_algebra jn
  letI : Algebra (T.SemilocalStage i) (T.SelectedCompletedStage i) :=
    (T.rawStageToSelected i).toRingHom.toAlgebra
  letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
    (T.semilocalStageMap i).toRingHom.toAlgebra
  let g := (selectedFactorMap_of_compatible_sections Pi Pn (T.semilocalStageMap i)
    (T.stageSection i) (T.stageSection (i + 1)) (T.sectionCompatible i)).choose
  let h := T.rawStageToSelected (i + 1)
  letI : Algebra (T.SemilocalStage i) (T.SelectedCompletedStage (i + 1)) :=
    ((h.comp (T.semilocalStageMap i))).toRingHom.toAlgebra
  let gD : T.SelectedCompletedStage i →ₐ[T.SemilocalStage i]
      T.SelectedCompletedStage (i + 1) := by
    refine { g.toRingHom with commutes' := ?_ }
    intro x
    exact congrArg (fun f => f x)
      (selectedFactorMap_of_compatible_sections Pi Pn (T.semilocalStageMap i)
        (T.stageSection i) (T.stageSection (i + 1))
        (T.sectionCompatible i)).choose_spec.1
  let hD : T.SemilocalStage (i + 1) →ₐ[T.SemilocalStage i]
      T.SelectedCompletedStage (i + 1) := by
    refine { h.toRingHom with commutes' := ?_ }
    intro x
    rfl
  let f := Algebra.TensorProduct.productMap gD hD
  refine { f.toRingHom with commutes' := ?_ }
  intro r
  change g (algebraMap R (T.SelectedCompletedStage i) r) * h 1 = _
  have hg := g.commutes r
  have hh := h.map_one
  rw [hg]
  change _ * h.toRingHom 1 = _
  rw [hh, mul_one]

/-
**Pure-tensor formula for `relativeToNextSelected`.**
-/
@[simp] theorem relativeToNextSelected_tmul
    (T : RawCompletedTwoGroupStageSystem R V) (i : ℕ)
    (s : T.SelectedCompletedStage i) (d : T.SemilocalStage (i + 1)) :
    letI := T.stageCommRing i; letI := T.stageAlgebra i
    let Pi := T.stageDecomposition i
    let ji := selectedFactorIndex (P := Pi) (T.stageSection i)
    letI := Pi.factor_commRing ji; letI := Pi.factor_algebra ji
    letI := T.stageCommRing (i + 1); letI := T.stageAlgebra (i + 1)
    let Pn := T.stageDecomposition (i + 1)
    let jn := selectedFactorIndex (P := Pn) (T.stageSection (i + 1))
    letI := Pn.factor_commRing jn; letI := Pn.factor_algebra jn
    letI : Algebra (T.SemilocalStage i) (T.SelectedCompletedStage i) :=
      (T.rawStageToSelected i).toRingHom.toAlgebra
    letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
      (T.semilocalStageMap i).toRingHom.toAlgebra
    T.relativeToNextSelected i (s ⊗ₜ[T.SemilocalStage i] d) =
      (selectedFactorMap_of_compatible_sections Pi Pn (T.semilocalStageMap i)
        (T.stageSection i) (T.stageSection (i + 1))
        (T.sectionCompatible i)).choose s * T.rawStageToSelected (i + 1) d := by
  unfold RawCompletedTwoGroupStageSystem.relativeToNextSelected; rfl;

/-
**Section compatibility of the map to the next selected factor.**
-/
theorem relativeToNextSelected_section_compatible
    (T : RawCompletedTwoGroupStageSystem R V) (i : ℕ) :
    letI := T.stageCommRing i; letI := T.stageAlgebra i
    let Pi := T.stageDecomposition i
    let ji := selectedFactorIndex (P := Pi) (T.stageSection i)
    letI := Pi.factor_commRing ji; letI := Pi.factor_algebra ji
    letI := T.stageCommRing (i + 1); letI := T.stageAlgebra (i + 1)
    let Pn := T.stageDecomposition (i + 1)
    let jn := selectedFactorIndex (P := Pn) (T.stageSection (i + 1))
    letI := Pn.factor_commRing jn; letI := Pn.factor_algebra jn
    letI : Algebra (T.SemilocalStage i) (T.SelectedCompletedStage i) :=
      (T.rawStageToSelected i).toRingHom.toAlgebra
    letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
      (T.semilocalStageMap i).toRingHom.toAlgebra
    letI : Algebra (T.SemilocalStage i) V := (T.stageSection i).toRingHom.toAlgebra
    letI : Algebra (T.SelectedCompletedStage i) V :=
      (selectedCompletedFactorSection (P := Pi) (T.stageSection i)).toRingHom.toAlgebra
    (selectedCompletedFactorSection (P := Pn) (T.stageSection (i + 1))).comp
      (T.relativeToNextSelected i) =
        (T.relativeAdjacentSection i).restrictScalars R := by
  simp +decide [ selectedCompletedFactorSection ];
  refine' DFunLike.ext _ _ _;
  intro x
  induction' x using TensorProduct.induction_on with s d h_add h_mul
  all_goals generalize_proofs at *;
  · exact map_zero _;
  · simp +decide [ RawCompletedTwoGroupStageSystem.relativeToNextSelected_tmul, RawCompletedTwoGroupStageSystem.relativeAdjacentSection_tmul ];
    congr! 1;
    · convert selectedFactorMap_section_compatible ( T.stageDecomposition i ) ( T.stageDecomposition ( i + 1 ) ) ( T.semilocalStageMap i ) ( T.stageSection i ) ( T.stageSection ( i + 1 ) ) ( T.sectionCompatible i ) |> congrArg ( fun f => f s ) using 1;
      -- Mathlib v4.31: the remaining goal is closed by unfolding the chosen section.
      all_goals try rfl
    · rename_i h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
      -- Mathlib v4.31: the generalized proofs come in a different order.
      first
        | exact congr_arg ( fun f => f d ) h₁.choose_spec.symm
        | exact congr_arg ( fun f => f d ) h₂.choose_spec.symm
        | exact congr_arg ( fun f => f d ) h₃.choose_spec.symm
        | exact congr_arg ( fun f => f d ) h₄.choose_spec.symm
        | exact congr_arg ( fun f => f d ) h₅.choose_spec.symm
        | exact congr_arg ( fun f => f d ) h₆.choose_spec.symm
        | exact congr_arg ( fun f => f d ) h₇.choose_spec.symm
        | exact congr_arg ( fun f => f d ) h₈.choose_spec.symm
        | exact congr_arg ( fun f => f d ) h₉.choose_spec.symm
  · simp +decide [ *, map_add ]

end VasiuICM.Conditional.RawCompletedTwoGroupStageSystem