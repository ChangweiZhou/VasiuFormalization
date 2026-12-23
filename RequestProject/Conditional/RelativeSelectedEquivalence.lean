import RequestProject.Conditional.RelativeAdjacentBridge

/-!
# The relative selected factor and the next selected stage

This file completes the selected-factor comparison required in the relative
adjacent step of `Vasiu_integral_models_streamlined.tex`.
-/

namespace VasiuICM.Conditional.RawCompletedTwoGroupStageSystem

open scoped TensorProduct
open VasiuICM.Verified

variable {R V : Type*} [CommRing R] [IsLocalRing R] [HenselianLocalRing R]
  [CommRing V] [Algebra R V] [IsLocalRing V]

noncomputable section

variable (T : RawCompletedTwoGroupStageSystem R V) (i : ℕ)
  (D : RelativeAdjacentStandardData T i)

include D

local instance : CommRing (T.SemilocalStage i) := T.stageCommRing i
local instance : Algebra R (T.SemilocalStage i) := T.stageAlgebra i
local instance : CommRing (T.SelectedCompletedStage i) :=
  (T.stageDecomposition i).factor_commRing _
local instance : Algebra R (T.SelectedCompletedStage i) :=
  (T.stageDecomposition i).factor_algebra _
local instance : IsLocalRing (T.SelectedCompletedStage i) :=
  (T.stageDecomposition i).factor_local _
-- Lean 4.31 refuses an instance whose argument `D` cannot be inferred (it could never
-- fire before either); the proofs below install it with `letI`.
abbrev selectedBaseHenselian : HenselianLocalRing (T.SelectedCompletedStage i) :=
  D.selectedBaseHenselian
local instance : CommRing (T.SemilocalStage (i + 1)) := T.stageCommRing (i + 1)
local instance : Algebra R (T.SemilocalStage (i + 1)) := T.stageAlgebra (i + 1)
local instance : CommRing (T.SelectedCompletedStage (i + 1)) :=
  (T.stageDecomposition (i + 1)).factor_commRing _
local instance : Algebra R (T.SelectedCompletedStage (i + 1)) :=
  (T.stageDecomposition (i + 1)).factor_algebra _
local instance : IsLocalRing (T.SelectedCompletedStage (i + 1)) :=
  (T.stageDecomposition (i + 1)).factor_local _
local instance : Algebra (T.SemilocalStage i) (T.SelectedCompletedStage i) :=
  (T.rawStageToSelected i).toRingHom.toAlgebra
local instance : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
  (T.semilocalStageMap i).toRingHom.toAlgebra
local instance : Algebra (T.SemilocalStage i) V := (T.stageSection i).toRingHom.toAlgebra
local instance : Algebra (T.SelectedCompletedStage i) V :=
  (selectedCompletedFactorSection (P := T.stageDecomposition i)
    (T.stageSection i)).toRingHom.toAlgebra
local instance : CommRing (T.RelativeSelectedFactor i D) := by
  letI : HenselianLocalRing (T.SelectedCompletedStage i) := D.selectedBaseHenselian
  exact D.decomposition.factor_commRing
    (selectedFactorIndex (P := D.decomposition) (T.relativeAdjacentSection i))
local instance : Algebra (T.SelectedCompletedStage i) (T.RelativeSelectedFactor i D) := by
  letI : HenselianLocalRing (T.SelectedCompletedStage i) := D.selectedBaseHenselian
  exact D.decomposition.factor_algebra
    (selectedFactorIndex (P := D.decomposition) (T.relativeAdjacentSection i))
local instance : IsLocalRing (T.RelativeSelectedFactor i D) := by
  letI : HenselianLocalRing (T.SelectedCompletedStage i) := D.selectedBaseHenselian
  exact D.decomposition.factor_local
    (selectedFactorIndex (P := D.decomposition) (T.relativeAdjacentSection i))
local instance : Algebra R (T.RelativeSelectedFactor i D) := by
  letI : HenselianLocalRing (T.SelectedCompletedStage i) := D.selectedBaseHenselian
  exact ((algebraMap (T.SelectedCompletedStage i) (T.RelativeSelectedFactor i D)).comp
    (algebraMap R (T.SelectedCompletedStage i))).toAlgebra
local instance : IsScalarTower R (T.SelectedCompletedStage i)
    (T.RelativeSelectedFactor i D) := by
  apply IsScalarTower.of_algebraMap_eq'
  rfl

private noncomputable abbrev selectedStageMap :
    T.SelectedCompletedStage i →ₐ[R] T.SelectedCompletedStage (i + 1) :=
  (selectedFactorMap_of_compatible_sections
    (T.stageDecomposition i) (T.stageDecomposition (i + 1))
    (T.semilocalStageMap i) (T.stageSection i) (T.stageSection (i + 1))
    (T.sectionCompatible i)).choose

local instance : Algebra (T.SelectedCompletedStage i)
    (T.SelectedCompletedStage (i + 1)) := (selectedStageMap T i).toRingHom.toAlgebra

/-- **Selected-base commutation in the relative comparison of the source.**
The existing map `Eᵢ → Sᵢ₁` sends the left tensor inclusion to the derived
selected-stage transition. -/
theorem relativeToNextSelected_commutes_selectedBase
    (s : T.SelectedCompletedStage i) :
    T.relativeToNextSelected i
      (algebraMap (T.SelectedCompletedStage i) (T.RelativeAdjacentAlgebra i) s) =
    algebraMap (T.SelectedCompletedStage i) (T.SelectedCompletedStage (i + 1)) s := by
  change T.relativeToNextSelected i (s ⊗ₜ[T.SemilocalStage i] 1) =
    selectedStageMap T i s
  simp [selectedStageMap]

/-- **The relative-to-next map over the selected base.**  This bundles the
existing `R`-algebra map; it does not introduce a second underlying map. -/
noncomputable def relativeToNextSelectedOverBase :
    T.RelativeAdjacentAlgebra i →ₐ[T.SelectedCompletedStage i]
      T.SelectedCompletedStage (i + 1) :=
  { (T.relativeToNextSelected i).toRingHom with
    commutes' := relativeToNextSelected_commutes_selectedBase T i D }

/-
**The next selected section over the selected base.**
-/
noncomputable def nextSelectedSectionOverBase :
    T.SelectedCompletedStage (i + 1) →ₐ[T.SelectedCompletedStage i] V :=
  { (selectedCompletedFactorSection (P := T.stageDecomposition (i + 1))
      (T.stageSection (i + 1))).toRingHom with
    commutes' := by
      -- By definition of `algebraMap`, we know that it is the composition of the selected factor map and the section map.
      simp [algebraMap];
      intro r;
      convert selectedFactorMap_section_compatible ( T.stageDecomposition i ) ( T.stageDecomposition ( i + 1 ) ) ( T.semilocalStageMap i ) ( T.stageSection i ) ( T.stageSection ( i + 1 ) ) ( T.sectionCompatible i ) |> congrArg ( fun f => f r ) using 1 <;> try with_unfolding_all rfl
      -- Mathlib v4.31: `convert` no longer closes this definitional goal itself.
      all_goals try with_unfolding_all rfl }

/-
**Compatibility of the two selected-base maps with the relative section.**
-/
theorem nextSelectedSectionOverBase_comp :
    (nextSelectedSectionOverBase T i).comp
      (relativeToNextSelectedOverBase T i D) = T.relativeAdjacentSection i := by
  convert T.relativeToNextSelected_section_compatible i using 1 <;> try with_unfolding_all rfl;
  simp +decide [AlgHom.ext_iff];
  convert Iff.rfl
  all_goals try with_unfolding_all rfl

/-- **The forward selected-factor map `α : Fᵢ → Sᵢ₁`.** -/
noncomputable def relativeSelectedToNextSelected :
    letI := D.selectedBaseHenselian
    T.RelativeSelectedFactor i D →ₐ[T.SelectedCompletedStage i]
      T.SelectedCompletedStage (i + 1) := by
  letI := D.selectedBaseHenselian
  exact (selectedFactorMap_to_local D.decomposition (T.relativeAdjacentSection i)
    (relativeToNextSelectedOverBase T i D) (nextSelectedSectionOverBase T i)
    (nextSelectedSectionOverBase_comp T i D)).choose

/-- **Defining projection equation for `α`.** -/
theorem relativeSelectedToNextSelected_comp_projection :
    letI := D.selectedBaseHenselian
    (relativeSelectedToNextSelected T i D).comp
      (D.decomposition.factorProjection
        (selectedFactorIndex (P := D.decomposition) (T.relativeAdjacentSection i))) =
      relativeToNextSelectedOverBase T i D := by
  letI := D.selectedBaseHenselian
  exact (selectedFactorMap_to_local D.decomposition (T.relativeAdjacentSection i)
    (relativeToNextSelectedOverBase T i D) (nextSelectedSectionOverBase T i)
    (nextSelectedSectionOverBase_comp T i D)).choose_spec.1

/-
**Raw map used to construct the inverse selected-factor map.**
-/
noncomputable def nextRawToRelativeSelected :
    letI := D.selectedBaseHenselian
    T.SemilocalStage (i + 1) →ₐ[R] T.RelativeSelectedFactor i D := by
  letI := D.selectedBaseHenselian
  let p := D.decomposition.factorProjection
    (selectedFactorIndex (P := D.decomposition) (T.relativeAdjacentSection i))
  let f := p.toRingHom.comp (T.nextRawStageToRelative i).toRingHom
  refine { f with commutes' := ?_ }
  intro r;
  convert p.commutes ( algebraMap R ( T.SelectedCompletedStage i ) r ) using 1 <;> try with_unfolding_all rfl;
  simp +decide [f]

/-- **Section compatibility of the raw map used for `β`.** -/
theorem nextRawToRelativeSelected_section_compatible :
    letI := D.selectedBaseHenselian
    (let q : T.RelativeSelectedFactor i D →ₐ[R] V :=
      { (selectedCompletedFactorSection (P := D.decomposition)
          (T.relativeAdjacentSection i)).toRingHom with commutes' := by intro r; simp }
    q.comp (nextRawToRelativeSelected T i D)) =
      T.stageSection (i + 1) := by
  letI := D.selectedBaseHenselian
  ext d
  let p := D.decomposition.factorProjection
    (selectedFactorIndex (P := D.decomposition) (T.relativeAdjacentSection i))
  let q : T.RelativeSelectedFactor i D →ₐ[R] V :=
    { (selectedCompletedFactorSection (P := D.decomposition)
        (T.relativeAdjacentSection i)).toRingHom with commutes' := by intro r; simp }
  have hcomp := congrArg (fun f => f (T.nextRawStageToRelative i d))
    (selectedCompletedFactorSection_comp (P := D.decomposition)
      (T.relativeAdjacentSection i))
  change q (p (T.nextRawStageToRelative i d)) = T.stageSection (i + 1) d
  calc
    q (p (T.nextRawStageToRelative i d)) =
        T.relativeAdjacentSection i (T.nextRawStageToRelative i d) := by
          exact hcomp.symm
    _ = T.stageSection (i + 1) d := T.relativeAdjacentSection_includeRight i d

/-- **The reverse selected-factor map, initially as an `R`-algebra map.** -/
noncomputable def nextSelectedToRelativeSelected :
    letI := D.selectedBaseHenselian
    T.SelectedCompletedStage (i + 1) →ₐ[R] T.RelativeSelectedFactor i D := by
  letI := D.selectedBaseHenselian
  exact (selectedFactorMap_to_local (T.stageDecomposition (i + 1))
    (T.stageSection (i + 1)) (nextRawToRelativeSelected T i D)
    (let q : T.RelativeSelectedFactor i D →ₐ[R] V :=
      { (selectedCompletedFactorSection (P := D.decomposition)
          (T.relativeAdjacentSection i)).toRingHom with commutes' := by intro r; simp }
     q)
    (nextRawToRelativeSelected_section_compatible T i D)).choose

/-
**Defining projection equation for `β`.**
-/
theorem nextSelectedToRelativeSelected_comp_projection :
    letI := D.selectedBaseHenselian
    (nextSelectedToRelativeSelected T i D).comp
      ((T.stageDecomposition (i + 1)).factorProjection
        (selectedFactorIndex (P := T.stageDecomposition (i + 1))
          (T.stageSection (i + 1)))) = nextRawToRelativeSelected T i D := by
  -- Mathlib v4.31: `grind` no longer finds this; it is the chosen map's defining property.
  delta nextSelectedToRelativeSelected
  generalize_proofs hp
  exact hp.choose_spec.1

/-- **Balancing identity for the two descriptions of a raw transition in the
relative tensor algebra.** -/
theorem nextRawStageToRelative_transition (x : T.SemilocalStage i) :
    (1 ⊗ₜ[T.SemilocalStage i] T.semilocalStageMap i x : T.RelativeAdjacentAlgebra i) =
      T.rawStageToSelected i x ⊗ₜ[T.SemilocalStage i] 1 := by
  change 1 ⊗ₜ[T.SemilocalStage i]
      (algebraMap (T.SemilocalStage i) (T.SemilocalStage (i + 1)) x) =
    (algebraMap (T.SemilocalStage i) (T.SelectedCompletedStage i) x) ⊗ₜ[T.SemilocalStage i] 1
  simpa [Algebra.smul_def] using!
    (TensorProduct.smul_tmul x (1 : T.SelectedCompletedStage i)
      (1 : T.SemilocalStage (i + 1))).symm

/-
**The key selected-base commutation equation for `β`.**
-/
theorem nextSelectedToRelativeSelected_commutes_selectedStageMap
    (s : T.SelectedCompletedStage i) :
    letI := D.selectedBaseHenselian
    nextSelectedToRelativeSelected T i D
      (algebraMap (T.SelectedCompletedStage i) (T.SelectedCompletedStage (i + 1)) s) =
    algebraMap (T.SelectedCompletedStage i) (T.RelativeSelectedFactor i D) s := by
  obtain ⟨x, hx⟩ : ∃ x : T.SemilocalStage i, s = T.rawStageToSelected i x := by
    have h_surjective : Function.Surjective (T.rawStageToSelected i) := by
      convert ( T.stageDecomposition i ).factorProjection_surjective _ using 1 <;> try with_unfolding_all rfl;
    exact h_surjective s |> Exists.imp fun x hx => hx.symm;
  have h_comm : T.nextSelectedToRelativeSelected i D (selectedStageMap T i (T.rawStageToSelected i x)) = T.nextRawToRelativeSelected i D (T.semilocalStageMap i x) := by
    convert congr_arg ( fun f => f x ) ( selectedFactorMap_of_compatible_sections ( T.stageDecomposition i ) ( T.stageDecomposition ( i + 1 ) ) ( T.semilocalStageMap i ) ( T.stageSection i ) ( T.stageSection ( i + 1 ) ) ( T.sectionCompatible i ) |> Exists.choose_spec |> And.left ) using 1 <;> try with_unfolding_all rfl;
    simp +decide [ ← nextSelectedToRelativeSelected_comp_projection ];
    apply Iff.intro;
    · intro h;
      convert congr_arg ( fun f => f x ) ( selectedFactorMap_of_compatible_sections ( T.stageDecomposition i ) ( T.stageDecomposition ( i + 1 ) ) ( T.semilocalStageMap i ) ( T.stageSection i ) ( T.stageSection ( i + 1 ) ) ( T.sectionCompatible i ) |> Exists.choose_spec |> And.left ) using 1 <;> try with_unfolding_all rfl;
    · exact fun h => congr_arg _ h;
  convert h_comm using 1 <;> try with_unfolding_all rfl;
  · exact hx.symm ▸ rfl;
  · simp +decide [ hx, nextRawToRelativeSelected ];
    rw [ nextRawStageToRelative_transition ];
    · convert rfl;
      convert ( D.decomposition.factorProjection ( selectedFactorIndex ( T.relativeAdjacentSection i ) ) ).commutes ( T.rawStageToSelected i x ) using 1 <;> try with_unfolding_all rfl;
    · exact D

/-- **The reverse map `β`, bundled over the selected base without changing its
underlying function.** -/
noncomputable def nextSelectedToRelativeSelectedOverBase :
    letI := D.selectedBaseHenselian
    T.SelectedCompletedStage (i + 1) →ₐ[T.SelectedCompletedStage i]
      T.RelativeSelectedFactor i D :=
  { (nextSelectedToRelativeSelected T i D).toRingHom with
    commutes' := nextSelectedToRelativeSelected_commutes_selectedStageMap T i D }

/-- **Pointwise first inverse identity on the surjective next-stage projection.** -/
theorem relativeSelectedToNextSelected_comp_on_projection
    (d : T.SemilocalStage (i + 1)) :
    letI := D.selectedBaseHenselian
    relativeSelectedToNextSelected T i D
      (nextSelectedToRelativeSelectedOverBase T i D
        (T.rawStageToSelected (i + 1) d)) = T.rawStageToSelected (i + 1) d := by
  letI := D.selectedBaseHenselian
  let p := D.decomposition.factorProjection
    (selectedFactorIndex (P := D.decomposition) (T.relativeAdjacentSection i))
  have hbeta := congrArg (fun f => f d)
    (nextSelectedToRelativeSelected_comp_projection T i D)
  have halpha := congrArg (fun f => f (T.nextRawStageToRelative i d))
    (relativeSelectedToNextSelected_comp_projection T i D)
  change relativeSelectedToNextSelected T i D
    (nextSelectedToRelativeSelected T i D (T.rawStageToSelected (i + 1) d)) = _
  have hbeta' : nextSelectedToRelativeSelected T i D
      (T.rawStageToSelected (i + 1) d) = nextRawToRelativeSelected T i D d := by
    exact hbeta
  rw [hbeta']
  change relativeSelectedToNextSelected T i D (p (T.nextRawStageToRelative i d)) = _
  have halpha' : relativeSelectedToNextSelected T i D
      (p (T.nextRawStageToRelative i d)) =
      T.relativeToNextSelected i (T.nextRawStageToRelative i d) := by
    exact halpha
  rw [halpha']
  simp

/-
**First inverse identity, `αβ = id`.**
-/
theorem relativeSelectedToNextSelected_comp :
    letI := D.selectedBaseHenselian
    (relativeSelectedToNextSelected T i D).comp
      (nextSelectedToRelativeSelectedOverBase T i D) =
    AlgHom.id (T.SelectedCompletedStage i) (T.SelectedCompletedStage (i + 1)) := by
  by_contra h_contra;
  simp_all +decide [ AlgHom.ext_iff ];
  obtain ⟨ x, hx ⟩ := h_contra;
  -- By factorProjection_surjective for stage i+1 choose d with rawStageToSelected(i+1)d=y.
  obtain ⟨d, hd⟩ : ∃ d : T.SemilocalStage (i + 1), x = T.rawStageToSelected (i + 1) d := by
    have h_surjective : Function.Surjective (T.rawStageToSelected (i + 1)) := by
      convert ( T.stageDecomposition ( i + 1 ) ).factorProjection_surjective _ using 1 <;> try with_unfolding_all rfl;
    exact h_surjective x |> Exists.imp fun d hd => hd.symm;
  exact hx ( hd ▸ relativeSelectedToNextSelected_comp_on_projection T i D d )

/-- **Pointwise second inverse identity on a pure tensor before projection.** -/
theorem nextSelectedToRelativeSelected_comp_on_tmul
    (s : T.SelectedCompletedStage i) (d : T.SemilocalStage (i + 1)) :
    letI := D.selectedBaseHenselian
    nextSelectedToRelativeSelectedOverBase T i D
      (relativeToNextSelected T i (s ⊗ₜ[T.SemilocalStage i] d)) =
    D.decomposition.factorProjection
      (selectedFactorIndex (P := D.decomposition) (T.relativeAdjacentSection i))
      (s ⊗ₜ[T.SemilocalStage i] d) := by
  letI := D.selectedBaseHenselian
  let p := D.decomposition.factorProjection
    (selectedFactorIndex (P := D.decomposition) (T.relativeAdjacentSection i))
  let beta := nextSelectedToRelativeSelected T i D
  let g := selectedStageMap T i
  have hbase := nextSelectedToRelativeSelected_commutes_selectedStageMap T i D s
  have hraw := congrArg (fun f => f d)
    (nextSelectedToRelativeSelected_comp_projection T i D)
  change beta (T.relativeToNextSelected i (s ⊗ₜ[T.SemilocalStage i] d)) =
    p (s ⊗ₜ[T.SemilocalStage i] d)
  rw [T.relativeToNextSelected_tmul]
  change beta (g s * T.rawStageToSelected (i + 1) d) = _
  rw [map_mul]
  have hbase' : beta (g s) = p (s ⊗ₜ[T.SemilocalStage i] 1) := by
    calc
      beta (g s) = nextSelectedToRelativeSelected T i D
          (algebraMap (T.SelectedCompletedStage i)
            (T.SelectedCompletedStage (i + 1)) s) := rfl
      _ = algebraMap (T.SelectedCompletedStage i) (T.RelativeSelectedFactor i D) s := hbase
      _ = p (s ⊗ₜ[T.SemilocalStage i] 1) := by
        exact (p.commutes s).symm
  rw [hbase']
  have hraw' : beta (T.rawStageToSelected (i + 1) d) = p (1 ⊗ₜ[T.SemilocalStage i] d) := by
    exact hraw
  rw [hraw']
  change p (s ⊗ₜ[T.SemilocalStage i] 1) * p (1 ⊗ₜ[T.SemilocalStage i] d) = _
  rw [← map_mul]
  simp

/-- **Second inverse identity, `βα = id`.** -/
theorem nextSelectedToRelativeSelected_comp :
    letI := D.selectedBaseHenselian
    (nextSelectedToRelativeSelectedOverBase T i D).comp
      (relativeSelectedToNextSelected T i D) =
    AlgHom.id (T.SelectedCompletedStage i) (T.RelativeSelectedFactor i D) := by
  letI := D.selectedBaseHenselian
  ext y
  let p := D.decomposition.factorProjection
    (selectedFactorIndex (P := D.decomposition) (T.relativeAdjacentSection i))
  obtain ⟨x, rfl⟩ := D.decomposition.factorProjection_surjective
    (selectedFactorIndex (P := D.decomposition) (T.relativeAdjacentSection i)) y
  change nextSelectedToRelativeSelectedOverBase T i D
    (relativeSelectedToNextSelected T i D (p x)) = p x
  have halpha := relativeSelectedToNextSelected_comp_projection T i D
  have halpha_x : relativeSelectedToNextSelected T i D (p x) =
      T.relativeToNextSelected i x := by
    exact congrArg (fun f => f x) halpha
  rw [halpha_x]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s d => exact nextSelectedToRelativeSelected_comp_on_tmul T i D s d
  | add x y hx hy =>
      rw [map_add, map_add, map_add]
      apply congrArg₂ (· + ·)
      · apply hx
        exact congrArg (fun f => f x) halpha
      · apply hy
        exact congrArg (fun f => f y) halpha

/-- **Relative selected-factor equivalence with the independently selected next
stage.**  This is the comparison `Fᵢ ≃ₐ[Sᵢ] Sᵢ₁` in the source. -/
noncomputable def relativeSelectedEquivNextSelectedOverBase :
    letI := D.selectedBaseHenselian
    T.RelativeSelectedFactor i D ≃ₐ[T.SelectedCompletedStage i]
      T.SelectedCompletedStage (i + 1) :=
  AlgEquiv.ofAlgHom (relativeSelectedToNextSelected T i D)
    (nextSelectedToRelativeSelectedOverBase T i D)
    (relativeSelectedToNextSelected_comp T i D)
    (nextSelectedToRelativeSelected_comp T i D)

/-- **The relative selected-factor equivalence after restricting scalars to the
completed base.** -/
noncomputable def relativeSelectedEquivNextSelected :
    letI := D.selectedBaseHenselian
    T.RelativeSelectedFactor i D ≃ₐ[R] T.SelectedCompletedStage (i + 1) :=
  (relativeSelectedEquivNextSelectedOverBase T i D).restrictScalars R

@[simp] theorem relativeSelectedEquivNextSelected_apply
    (x : T.RelativeSelectedFactor i D) :
    relativeSelectedEquivNextSelected T i D x = relativeSelectedToNextSelected T i D x := rfl

@[simp] theorem relativeSelectedEquivNextSelected_symm_apply
    (x : T.SelectedCompletedStage (i + 1)) :
    (relativeSelectedEquivNextSelected T i D).symm x =
      nextSelectedToRelativeSelected T i D x := rfl

/-
**Structural faithfulness of a relative selected factor.**  This is
obtained from faithfulness of the whole relative finite algebra and the
transitive action on its henselian factors, never from its section to `V`.
-/
theorem relativeSelectedFactor_faithful
    (hi : i < T.length) (hTwoR : IsUnit (2 : R)) :
    letI := D.selectedBaseHenselian
    FaithfulSMul (T.SelectedCompletedStage i) (T.RelativeSelectedFactor i D) := by
  obtain ⟨g, hg⟩ := D.decomposition;
  have := @selectedFactor_faithful_of_pretransitive;
  convert this ( D.functoriality ) ( T.relativeAdjacentAction i hi ) _ _ _;
  · exact T.adjacentFintype i;
  · convert factorIndexAction_isPretransitive D.functoriality ( T.relativeAdjacentAction i hi ) ( T.relativeAdjacent_isInvariant i hi hTwoR ) D.faithful using 1 <;> try with_unfolding_all rfl;
    exact T.adjacentFintype i;
  · convert D.faithful

/-
**Structural faithfulness of the next selected stage over the preceding
one.**  Faithfulness is transported from the relative selected factor across
`relativeSelectedEquivNextSelectedOverBase`.
-/
theorem relativeNextSelected_faithful
    (hi : i < T.length) (hTwoR : IsUnit (2 : R)) :
    letI := D.selectedBaseHenselian
    FaithfulSMul (T.SelectedCompletedStage i)
      (T.SelectedCompletedStage (i + 1)) := by
  have := relativeSelectedFactor_faithful T i D hi hTwoR;
  convert this using 1 <;> try with_unfolding_all rfl;
  constructor <;> intro h;
  · convert this using 1 <;> try with_unfolding_all rfl;
  · convert h.of_injective ( relativeSelectedEquivNextSelectedOverBase T i D |> AlgEquiv.toAlgHom |> AlgHom.toLinearMap ) ( relativeSelectedEquivNextSelectedOverBase T i D |> AlgEquiv.injective ) using 1 <;> try with_unfolding_all rfl

/-- **Relative adjacent alternative derived from the raw order-two system.**
The section selects the relevant factor, while all faithfulness is supplied by
the finite relative algebra and its transitive structural action. -/
theorem relativeAdjacentAlternative_of_rawSystem
    (hi : i < T.length) (hTwoR : IsUnit (2 : R)) :
    letI := D.selectedBaseHenselian
    letI : IsDomain (T.SelectedCompletedStage i) :=
      (T.normalFactors i).factorDomain _
    letI : IsDomain (T.SelectedCompletedStage (i + 1)) :=
      (T.normalFactors (i + 1)).factorDomain _
    letI : FaithfulSMul (T.SelectedCompletedStage i)
        (T.SelectedCompletedStage (i + 1)) :=
      T.relativeNextSelected_faithful i D hi hTwoR
    SelectedAdjacentAlternative (T.SelectedCompletedStage i)
      (T.SelectedCompletedStage (i + 1)) := by
  letI := D.selectedBaseHenselian
  letI : IsDomain (T.SelectedCompletedStage i) :=
    (T.normalFactors i).factorDomain _
  letI : IsDomain (T.SelectedCompletedStage (i + 1)) :=
    (T.normalFactors (i + 1)).factorDomain _
  letI : FaithfulSMul (T.SelectedCompletedStage i)
      (T.SelectedCompletedStage (i + 1)) :=
    T.relativeNextSelected_faithful i D hi hTwoR
  letI := T.adjacentGroup i
  letI := T.adjacentFintype i
  letI : MulSemiringAction (T.AdjacentQuotient i) (T.RelativeAdjacentAlgebra i) :=
    MulSemiringAction.compHom _ (T.relativeAdjacentAction i hi)
  letI : Module.Finite (T.SelectedCompletedStage i) (T.RelativeAdjacentAlgebra i) :=
    T.relativeAdjacent_moduleFinite i hi
  letI : FaithfulSMul (T.SelectedCompletedStage i) (T.RelativeAdjacentAlgebra i) :=
    D.faithful
  letI : FaithfulSMul (T.SelectedCompletedStage i) (T.RelativeSelectedFactor i D) :=
    T.relativeSelectedFactor_faithful i D hi hTwoR
  letI : IsDomain (T.RelativeSelectedFactor i D) :=
    D.normalFactors.factorDomain _
  have hTwoSelected : IsUnit (2 : T.SelectedCompletedStage i) := by
    rw [← map_ofNat (algebraMap R (T.SelectedCompletedStage i)) 2]
    exact hTwoR.map (algebraMap R (T.SelectedCompletedStage i))
  have hTwoFrac : (2 : FractionRing (T.SelectedCompletedStage i)) ≠ 0 := by
    intro hz
    have hu := hTwoSelected.map
      (algebraMap (T.SelectedCompletedStage i)
        (FractionRing (T.SelectedCompletedStage i)))
    apply hu.ne_zero
    simpa only [map_ofNat] using! hz
  have halt := selectedCompletedAdjacent_trivial_or_quadratic
    (P := D.decomposition) D.functoriality (T.relativeAdjacentSection i)
    D.normalFactors.factorDomain (T.relativeAdjacentAction i hi)
    (T.relativeAdjacent_isInvariant i hi hTwoR) D.faithful
    (T.adjacentCardTwo i hi) hTwoFrac
  rcases halt with hEtale | hQuadratic
  · left
    letI : Algebra.Etale (T.SelectedCompletedStage i) (T.RelativeSelectedFactor i D) := hEtale
    exact Algebra.Etale.of_equiv (relativeSelectedEquivNextSelectedOverBase T i D)
  · right
    obtain ⟨Q⟩ := hQuadratic
    exact ⟨QuadraticGenericFiberData.transportTargetEquiv Q
      (relativeSelectedEquivNextSelectedOverBase T i D)⟩

omit D in
/-- **Structural faithfulness of every selected completed stage.**  Stage zero
is transported from the base equivalence.  At each successor, relative-factor
faithfulness is transported to the next selected stage and composed with the
inductively faithful base map.  Sections to `V` play no role. -/
theorem selectedStageFaithful_of_relativeSystem
    (Dall : ∀ i, i < T.length → RelativeAdjacentStandardData T i)
    (hTwoR : IsUnit (2 : R)) (n : ℕ) (hn : n ≤ T.length) :
    FaithfulSMul R (T.SelectedCompletedStage n) := by
  rw [faithfulSMul_iff_algebraMap_injective]
  induction' n with n ih
  · intro x y hxy
    simpa using! congrArg T.zeroEquiv hxy
  · have hrel := T.relativeNextSelected_faithful n
      (Dall n (Nat.lt_of_succ_le hn)) (Nat.lt_of_succ_le hn) hTwoR
    intro x y hxy
    apply ih (Nat.le_of_succ_le hn)
    apply hrel.algebraMap_injective
    let Dn := Dall n (Nat.lt_of_succ_le hn)
    let e := relativeSelectedEquivNextSelectedOverBase T n Dn
    let eR := relativeSelectedEquivNextSelected T n Dn
    have hc (z : R) :
        algebraMap (T.SelectedCompletedStage n)
            (T.SelectedCompletedStage (n + 1))
            (algebraMap R (T.SelectedCompletedStage n) z) =
          algebraMap R (T.SelectedCompletedStage (n + 1)) z := by
      rw [← e.commutes]
      rw [← eR.commutes]
      congr 1
    simpa only [hc] using! hxy





/-- **All actual relative adjacent alternatives.**  Adjacent alternatives are
not stored as input: each is derived from the raw action, invariant identity,
relative finite algebra, and structural factor faithfulness. -/
theorem all_relativeAdjacentAlternatives
    (Dall : ∀ i, i < T.length → RelativeAdjacentStandardData T i)
    (hTwoR : IsUnit (2 : R)) :
    ∀ i, (hi : i < T.length) →
      let D := Dall i hi
      letI := D.selectedBaseHenselian
      letI : IsDomain (T.SelectedCompletedStage i) :=
        (T.normalFactors i).factorDomain _
      letI : IsDomain (T.SelectedCompletedStage (i + 1)) :=
        (T.normalFactors (i + 1)).factorDomain _
      letI : FaithfulSMul (T.SelectedCompletedStage i)
          (T.SelectedCompletedStage (i + 1)) :=
        T.relativeNextSelected_faithful i D hi hTwoR
      SelectedAdjacentAlternative (T.SelectedCompletedStage i)
        (T.SelectedCompletedStage (i + 1)) := by
  intro i hi
  exact T.relativeAdjacentAlternative_of_rawSystem i (Dall i hi) hi hTwoR

/-- **Actual selected-stage family constructor.**  This constructs the selected
tower from raw two-group stages and relative standard decomposition data.  Its
faithfulness field is populated by structural finite-index induction, not by
the sections to `V`. -/
noncomputable def completedSelectedStageTowerData_of_twoGroupRawSystem
    (T : RawCompletedTwoGroupStageSystem R V)
    (Dall : ∀ i, i < T.length → RelativeAdjacentStandardData T i)
    (hTwoR : IsUnit (2 : R)) : CompletedSelectedStageTowerData R V where
  length := T.length
  CompletedStage := T.SelectedCompletedStage
  stageCommRing i := by
    letI := T.stageCommRing i
    letI := T.stageAlgebra i
    exact (T.stageDecomposition i).factor_commRing _
  stageAlgebra i := by
    letI := T.stageCommRing i
    letI := T.stageAlgebra i
    exact (T.stageDecomposition i).factor_algebra _
  stageLocal i := by
    letI := T.stageCommRing i
    letI := T.stageAlgebra i
    exact (T.stageDecomposition i).factor_local _
  stageFinite i := by
    letI := T.stageCommRing i
    letI := T.stageAlgebra i
    exact (T.stageDecomposition i).factor_finite _
  stageDomain i := by
    letI := T.stageCommRing i
    letI := T.stageAlgebra i
    exact (T.normalFactors i).factorDomain _
  stageNormal i := by
    letI := T.stageCommRing i
    letI := T.stageAlgebra i
    exact (T.normalFactors i).factorNormal _
  stageFaithful i hi := by
    exact T.selectedStageFaithful_of_relativeSystem Dall hTwoR i hi
  completedStageMap i := by
    letI := T.stageCommRing i
    letI := T.stageAlgebra i
    letI := T.stageCommRing (i + 1)
    letI := T.stageAlgebra (i + 1)
    exact (selectedFactorMap_of_compatible_sections
      (T.stageDecomposition i) (T.stageDecomposition (i + 1))
      (T.semilocalStageMap i) (T.stageSection i) (T.stageSection (i + 1))
      (T.sectionCompatible i)).choose
  completedStageSection i := by
    letI := T.stageCommRing i
    letI := T.stageAlgebra i
    exact selectedCompletedFactorSection (P := T.stageDecomposition i) (T.stageSection i)
  section_compatible i := by
    letI := T.stageCommRing i
    letI := T.stageAlgebra i
    letI := T.stageCommRing (i + 1)
    letI := T.stageAlgebra (i + 1)
    exact selectedFactorMap_section_compatible
      (T.stageDecomposition i) (T.stageDecomposition (i + 1))
      (T.semilocalStageMap i) (T.stageSection i) (T.stageSection (i + 1))
      (T.sectionCompatible i)
  zeroEquiv := T.zeroEquiv

end

end VasiuICM.Conditional.RawCompletedTwoGroupStageSystem