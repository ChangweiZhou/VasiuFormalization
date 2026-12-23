import RequestProject.Conditional.RelativeSelectedEquivalence

/-!
# Transport of a relative quadratic fibre to the completed bottom base

This file formalizes the base-transport step in the first-bad-stage argument of
`Vasiu_integral_models_streamlined.tex`.
-/

namespace VasiuICM.Conditional

open VasiuICM.Verified

universe u v w

/-
**Base equivalence compatibility (completed local `(2)`-group argument in
`Vasiu_integral_models_streamlined.tex`).**  The inverse of an `R`-algebra
equivalence `S ≃ₐ[R] R` is the structural map from `R` to `S`.
-/
theorem baseEquiv_symm_apply
    {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    (e : S ≃ₐ[R] R) (r : R) : e.symm r = algebraMap R S r := by
  exact e.injective ( by aesop )

/-
**Base equivalence compatibility (completed local `(2)`-group argument in
`Vasiu_integral_models_streamlined.tex`).**  Mapping `e s` back along the
structural map recovers `s`.
-/
theorem baseEquiv_algebraMap_apply
    {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    (e : S ≃ₐ[R] R) (s : S) : algebraMap R S (e s) = s := by
  rw [ ← baseEquiv_symm_apply e, e.symm_apply_apply ]

/-- **Fraction-field base transport (completed local `(2)`-group argument in
`Vasiu_integral_models_streamlined.tex`).**  An equivalence from the preceding
selected stage to the bottom base induces the corresponding fraction-field
algebra equivalence. -/
noncomputable def fractionRingBaseEquivToBottom
    {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra R S] [FaithfulSMul R S] (e : S ≃ₐ[R] R) :
    FractionRing S ≃ₐ[FractionRing R] FractionRing R :=
  IsFractionRing.fieldEquivOfAlgEquiv
    (FractionRing R) (FractionRing S) (FractionRing R) e

/-
**Integral-element formula for fraction-field base transport (completed
local `(2)`-group argument in `Vasiu_integral_models_streamlined.tex`).**
-/
@[simp] theorem fractionRingBaseEquivToBottom_algebraMap
    {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra R S] [FaithfulSMul R S] (e : S ≃ₐ[R] R) (s : S) :
    fractionRingBaseEquivToBottom e (algebraMap S (FractionRing S) s) =
      algebraMap R (FractionRing R) (e s) := by
  convert IsFractionRing.fieldEquivOfAlgEquiv_algebraMap ( FractionRing R ) ( FractionRing S ) ( FractionRing R ) e s using 1
  -- Mathlib v4.31: `convert` no longer closes this definitional goal itself.
  all_goals try with_unfolding_all rfl

/-
**Compatibility of fraction-field structural maps (completed local
`(2)`-group argument in `Vasiu_integral_models_streamlined.tex`).**  The map
from the preceding-stage fraction field to the target fraction field is the
bottom-base map after the induced base equivalence.
-/
theorem fractionRing_baseMap_compatibility
    {R S E : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [CommRing E] [IsDomain E]
    [Algebra R S] [Algebra R E] [Algebra S E] [IsScalarTower R S E]
    [FaithfulSMul R S] [FaithfulSMul R E] [FaithfulSMul S E]
    (e : S ≃ₐ[R] R) :
    (algebraMap (FractionRing S) (FractionRing E)) =
      (algebraMap (FractionRing R) (FractionRing E)).comp
        (fractionRingBaseEquivToBottom e).toAlgHom := by
  convert IsLocalization.ringHom_ext ( nonZeroDivisors S ) _ using 1;
  all_goals try infer_instance;
  ext s; simp +decide [ fractionRingBaseEquivToBottom ] ;
  rw [ ← baseEquiv_algebraMap_apply e s ];
  simp +decide [ ← IsScalarTower.algebraMap_apply ]

namespace QuadraticGenericFiberData

/-
**Transported square equation (completed local `(2)`-group argument in
`Vasiu_integral_models_streamlined.tex`).**
-/
theorem transportBase_root_sq
    {R S E : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [CommRing E] [IsDomain E]
    [Algebra R S] [Algebra R E] [Algebra S E] [IsScalarTower R S E]
    [FaithfulSMul R S] [FaithfulSMul R E] [FaithfulSMul S E]
    (Q : QuadraticGenericFiberData (R := S) (E := E))
    (e : S ≃ₐ[R] R) :
    Q.root ^ 2 = algebraMap (FractionRing R) (FractionRing E)
      (fractionRingBaseEquivToBottom e Q.z) := by
  convert Q.root_sq;
  rw [ fractionRing_baseMap_compatibility e ];
  rfl

/-
**Transported generation statement (completed local `(2)`-group argument
in `Vasiu_integral_models_streamlined.tex`).**
-/
theorem transportBase_generates
    {R S E : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [CommRing E] [IsDomain E]
    [Algebra R S] [Algebra R E] [Algebra S E] [IsScalarTower R S E]
    [FaithfulSMul R S] [FaithfulSMul R E] [FaithfulSMul S E]
    (Q : QuadraticGenericFiberData (R := S) (E := E))
    (e : S ≃ₐ[R] R) :
    Algebra.adjoin (FractionRing R) {Q.root} = ⊤ := by
  apply top_unique
  intro x _
  have hxS : x ∈ Algebra.adjoin (FractionRing S) {Q.root} := by
    rw [Q.generates]
    exact trivial
  refine Algebra.adjoin_induction
    (p := fun x _ => x ∈ Algebra.adjoin (FractionRing R) {Q.root})
    (fun x hx => Algebra.subset_adjoin hx) ?_ ?_ ?_ hxS
  · intro s
    rw [fractionRing_baseMap_compatibility e]
    exact Subalgebra.algebraMap_mem _ (fractionRingBaseEquivToBottom e s)
  · intro x y hx hy hx' hy'
    exact add_mem hx' hy'
  · intro x y hx hy hx' hy'
    exact mul_mem hx' hy'

/-
**Bottom-base transport of the relative quadratic generic fibre (completed
local `(2)`-group argument in `Vasiu_integral_models_streamlined.tex`).**  Both
the square equation and the full one-generator adjoin statement are transported
from the preceding selected stage to the completed bottom base.
-/
noncomputable def transportBaseEquivToBottom
    {R S E : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [CommRing E] [IsDomain E]
    [Algebra R S] [Algebra R E] [Algebra S E] [IsScalarTower R S E]
    [FaithfulSMul R S] [FaithfulSMul R E] [FaithfulSMul S E]
    (Q : QuadraticGenericFiberData (R := S) (E := E))
    (e : S ≃ₐ[R] R) : QuadraticGenericFiberData (R := R) (E := E) :=
  { z := fractionRingBaseEquivToBottom e Q.z
    z_ne_zero := by
      simpa using! (fractionRingBaseEquivToBottom e).injective.ne Q.z_ne_zero
    root := Q.root
    root_sq := transportBase_root_sq Q e
    generates := transportBase_generates Q e }

/-
**Simultaneous base-and-target transport (completed local `(2)`-group
argument in `Vasiu_integral_models_streamlined.tex`).**
-/
noncomputable def transportBaseAndTargetEquiv
    {R S E F : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [CommRing E] [IsDomain E]
    [CommRing F] [IsDomain F]
    [Algebra R S] [Algebra R E] [Algebra S E] [IsScalarTower R S E]
    [Algebra R F]
    [FaithfulSMul R S] [FaithfulSMul R E] [FaithfulSMul S E]
    [FaithfulSMul R F]
    (Q : QuadraticGenericFiberData (R := S) (E := E))
    (eBase : S ≃ₐ[R] R) (eTarget : E ≃ₐ[R] F) :
    QuadraticGenericFiberData (R := R) (E := F) :=
  QuadraticGenericFiberData.transportTargetEquiv
    (transportBaseEquivToBottom Q eBase) eTarget

end QuadraticGenericFiberData

/-
**Abstract first-bad transport step (completed local `(2)`-group argument
in `Vasiu_integral_models_streamlined.tex`).**
-/
theorem bottomQuadratic_of_relativeAlternative
    {R S E : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [CommRing E] [IsDomain E]
    [Algebra R S] [Algebra R E] [Algebra S E] [IsScalarTower R S E]
    [FaithfulSMul R S] [FaithfulSMul R E] [FaithfulSMul S E]
    (e : S ≃ₐ[R] R) (hPrev : Algebra.Etale R S)
    (hBad : ¬ Algebra.Etale R E)
    (hAlt : SelectedAdjacentAlternative S E) :
    Nonempty (QuadraticGenericFiberData (R := R) (E := E)) := by
  rcases hAlt with hEtale | hQuadratic
  · exact False.elim (hBad (relativeEtaleArm_contradicts_firstBad hPrev hEtale))
  · obtain ⟨Q⟩ := hQuadratic
    exact ⟨QuadraticGenericFiberData.transportBaseEquivToBottom Q e⟩

/-- **Bottom-base quadratic fibre at the first bad stage (completed local
`(2)`-group argument in `Vasiu_integral_models_streamlined.tex`).**  The relative
étale arm contradicts first badness; the quadratic arm is transported through
the strict-henselian identification of the preceding stage with the bottom
base. -/
theorem firstBadStage_has_bottomQuadraticGenericFiber
    {R : Type u} {V : Type v} [CommRing R] [IsDomain R] [IsLocalRing R]
    [CommRing V] [Algebra R V]
    (T : CompletedSelectedStageTowerData.{u, v, w} R V)
    (H : StrictHenselianEtaleLocalTrivialityPackage.{u, w} R)
    (i : ℕ) (hi : i < T.length)
    (hPrev : T.selectedStageEtale i)
    (hBad : ¬ T.selectedStageEtale (i + 1))
    (hRelFaith :
      letI := T.stageCommRing i
      letI := T.stageAlgebra i
      letI := T.stageCommRing (i + 1)
      letI := T.stageAlgebra (i + 1)
      letI : Algebra (T.SelectedCompletedStage i)
          (T.SelectedCompletedStage (i + 1)) := (T.completedStageMap i).toAlgebra
      FaithfulSMul (T.SelectedCompletedStage i)
        (T.SelectedCompletedStage (i + 1)))
    (hAlt :
      letI := T.stageCommRing i
      letI := T.stageAlgebra i
      letI := T.stageDomain i
      letI := T.stageCommRing (i + 1)
      letI := T.stageAlgebra (i + 1)
      letI := T.stageDomain (i + 1)
      letI : Algebra (T.SelectedCompletedStage i)
          (T.SelectedCompletedStage (i + 1)) := (T.completedStageMap i).toAlgebra
      letI : FaithfulSMul (T.SelectedCompletedStage i)
          (T.SelectedCompletedStage (i + 1)) := hRelFaith
      SelectedAdjacentAlternative (T.SelectedCompletedStage i)
        (T.SelectedCompletedStage (i + 1))) :
    letI := T.stageCommRing (i + 1)
    letI := T.stageAlgebra (i + 1)
    letI := T.stageDomain (i + 1)
    letI := T.stageFaithful (i + 1) (Nat.succ_le_of_lt hi)
    Nonempty (QuadraticGenericFiberData
      (R := R) (E := T.SelectedCompletedStage (i + 1))) := by
  letI := T.stageCommRing i
  letI := T.stageAlgebra i
  letI := T.stageDomain i
  letI := T.stageCommRing (i + 1)
  letI := T.stageAlgebra (i + 1)
  letI := T.stageDomain (i + 1)
  letI : Algebra (T.SelectedCompletedStage i)
      (T.SelectedCompletedStage (i + 1)) := (T.completedStageMap i).toAlgebra
  letI : FaithfulSMul (T.SelectedCompletedStage i)
      (T.SelectedCompletedStage (i + 1)) := hRelFaith
  letI : FaithfulSMul R (T.SelectedCompletedStage i) :=
    T.stageFaithful i (Nat.le_of_lt hi)
  letI : FaithfulSMul R (T.SelectedCompletedStage (i + 1)) :=
    T.stageFaithful (i + 1) (Nat.succ_le_of_lt hi)
  letI : IsScalarTower R (T.SelectedCompletedStage i)
      (T.SelectedCompletedStage (i + 1)) :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      exact (T.completedStageMap i).commutes r |>.symm)
  have hp : Algebra.Etale R (T.SelectedCompletedStage i) := hPrev
  have hb : ¬ Algebra.Etale R (T.SelectedCompletedStage (i + 1)) := hBad
  let e : T.SelectedCompletedStage i ≃ₐ[R] R :=
    CompletedSelectedStageTowerData.precedingStageEquivBase
      (R := R) (V := V) (T := T) H i hPrev
  exact bottomQuadratic_of_relativeAlternative
    (R := R) (S := T.SelectedCompletedStage i)
    (E := T.SelectedCompletedStage (i + 1))
    e hp hb hAlt

/-
**Least-bad-stage extraction with bottom-base quadratic data (completed local
`(2)`-group argument in `Vasiu_integral_models_streamlined.tex`).**  If the final
selected stage is not étale, this returns a first bad transition, its preceding
étaleness, its target non-étaleness, the strict-henselian base equivalence, and
the transported bottom-base quadratic generic fibre.
-/
theorem exists_firstBadStage_with_bottomQuadraticGenericFiber
    {R : Type u} {V : Type v} [CommRing R] [IsDomain R] [IsLocalRing R]
    [CommRing V] [Algebra R V]
    (T : CompletedSelectedStageTowerData.{u, v, w} R V)
    (H : StrictHenselianEtaleLocalTrivialityPackage.{u, w} R)
    (hRelFaith : ∀ i, i < T.length →
      letI := T.stageCommRing i
      letI := T.stageAlgebra i
      letI := T.stageCommRing (i + 1)
      letI := T.stageAlgebra (i + 1)
      letI : Algebra (T.SelectedCompletedStage i)
          (T.SelectedCompletedStage (i + 1)) := (T.completedStageMap i).toAlgebra
      FaithfulSMul (T.SelectedCompletedStage i)
        (T.SelectedCompletedStage (i + 1)))
    (hAlt : ∀ i, (hi : i < T.length) →
      letI := T.stageCommRing i
      letI := T.stageAlgebra i
      letI := T.stageDomain i
      letI := T.stageCommRing (i + 1)
      letI := T.stageAlgebra (i + 1)
      letI := T.stageDomain (i + 1)
      letI : Algebra (T.SelectedCompletedStage i)
          (T.SelectedCompletedStage (i + 1)) := (T.completedStageMap i).toAlgebra
      letI : FaithfulSMul (T.SelectedCompletedStage i)
          (T.SelectedCompletedStage (i + 1)) := hRelFaith i hi
      SelectedAdjacentAlternative (T.SelectedCompletedStage i)
        (T.SelectedCompletedStage (i + 1)))
    (hFinal : ¬ T.selectedStageEtale T.length) :
    ∃ i, ∃ hi : i < T.length,
      T.selectedStageEtale i ∧ ¬ T.selectedStageEtale (i + 1) ∧
      (letI := T.stageCommRing i
       letI := T.stageAlgebra i
       Nonempty (T.SelectedCompletedStage i ≃ₐ[R] R)) ∧
      (letI := T.stageCommRing (i + 1)
       letI := T.stageAlgebra (i + 1)
       letI := T.stageDomain (i + 1)
       letI := T.stageFaithful (i + 1) (Nat.succ_le_of_lt hi)
       Nonempty (QuadraticGenericFiberData
         (R := R) (E := T.SelectedCompletedStage (i + 1)))) := by
  obtain ⟨i, hi, hprev, hbad⟩ := T.exists_firstBadStage hFinal;
  refine' ⟨ i, hi, hprev, hbad, _, _ ⟩;
  · exact ⟨ T.precedingStageEquivBase H i hprev ⟩;
  · convert firstBadStage_has_bottomQuadraticGenericFiber T H i hi hprev hbad ( hRelFaith i hi ) ( hAlt i hi )

end VasiuICM.Conditional