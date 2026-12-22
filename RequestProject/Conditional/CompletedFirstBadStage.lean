import Mathlib.Data.Int.Star
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import RequestProject.Conditional.CompletedAdjacentAlternative
import RequestProject.Conditional.CompletedLocalBase
import RequestProject.Conditional.StandardHenselianLocalAlgebra
import RequestProject.Verified.SectionedQuadraticEtale

/-!
# The completed selected-stage tower and first-bad-stage argument

This file formalizes the assembly in the streamlined reconstruction of Vasiu's
local `(2)`-group argument.  The adjacent input is the already proved actual
selected-factor dichotomy `selectedCompletedAdjacent_trivial_or_quadratic`.
The two narrow interfaces below isolate only standard stability of étaleness
under completion/localization/factors and the height-one quadratic ramification
test; neither interface contains the desired local étaleness conclusion.
-/

namespace VasiuICM.Conditional

open VasiuICM.Verified

universe u v

/-- **Completed-stage tower (Prompt B, steps 1–3).**  `CompletedStage i` is the
finite completed algebra at invariant stage `i`, and `SelectedCompletedStage i`
is its section-selected henselian local factor.  This interface records the
result of applying the already developed completion and factor-selection
construction uniformly over one fixed completed base. -/
structure CompletedSelectedStageTowerData
    (R V : Type*) [CommRing R] [CommRing V] [Algebra R V] where
  /-- Number of adjacent order-two steps. -/
  length : ℕ
  /-- Completed section-selected stage over the fixed bottom ring. -/
  CompletedStage : ℕ → Type*
  /-- Ring structure on every completed selected stage. -/
  stageCommRing : ∀ i, CommRing (CompletedStage i)
  /-- Algebra structure over the same completed bottom ring. -/
  stageAlgebra : ∀ i, letI := stageCommRing i; Algebra R (CompletedStage i)
  /-- Every selected factor is local. -/
  stageLocal : ∀ i, letI := stageCommRing i; IsLocalRing (CompletedStage i)
  /-- Every selected factor is finite over the completed base. -/
  stageFinite : ∀ i, letI := stageCommRing i; letI := stageAlgebra i;
    Module.Finite R (CompletedStage i)
  /-- Every selected factor is a domain. -/
  stageDomain : ∀ i, letI := stageCommRing i; IsDomain (CompletedStage i)
  /-- Every selected factor is normal. -/
  stageNormal : ∀ i, letI := stageCommRing i; IsIntegrallyClosed (CompletedStage i)
  /-- The structural map to each selected factor is faithful. -/
  stageFaithful : ∀ i, i ≤ length → letI := stageCommRing i; letI := stageAlgebra i;
    FaithfulSMul R (CompletedStage i)
  /-- Transition map between adjacent selected factors. -/
  completedStageMap : ∀ i, letI := stageCommRing i; letI := stageAlgebra i;
    letI := stageCommRing (i + 1); letI := stageAlgebra (i + 1);
    CompletedStage i →ₐ[R] CompletedStage (i + 1)
  /-- Compatible section of each selected completed factor. -/
  completedStageSection : ∀ i, letI := stageCommRing i; letI := stageAlgebra i;
    CompletedStage i →ₐ[R] V
  /-- Adjacent transition maps preserve the selected sections. -/
  section_compatible : ∀ i,
    letI := stageCommRing i; letI := stageAlgebra i
    letI := stageCommRing (i + 1); letI := stageAlgebra (i + 1)
    (completedStageSection (i + 1)).comp (completedStageMap i) = completedStageSection i
  /-- Stage zero is the bottom ring. -/
  zeroEquiv : letI := stageCommRing 0; letI := stageAlgebra 0;
    CompletedStage 0 ≃ₐ[R] R

namespace CompletedSelectedStageTowerData

variable {R V : Type*} [CommRing R] [CommRing V] [Algebra R V]

/-- **`SelectedCompletedStage i` (Prompt B, step 1).**  The tower stores the
already section-selected local factor, so this is definitionally the stage. -/
abbrev SelectedCompletedStage (T : CompletedSelectedStageTowerData R V) (i : ℕ) :=
  T.CompletedStage i

/-- **Stage étaleness (Prompt B, step 3).** -/
def selectedStageEtale (T : CompletedSelectedStageTowerData R V) (i : ℕ) : Prop :=
  letI := T.stageCommRing i
  letI := T.stageAlgebra i
  Algebra.Etale R (T.CompletedStage i)

/-- Stage zero is étale because it is identified with the completed base. -/
theorem selectedStageEtale_zero (T : CompletedSelectedStageTowerData R V) :
    T.selectedStageEtale 0 := by
      obtain ⟨I, f, hI⟩ := T;
      convert Algebra.Etale.of_equiv ( ‹f 0 ≃ₐ[R] R›.symm ) using 1 <;> first | exact Iff.rfl | rfl

end CompletedSelectedStageTowerData

/-- **Étale away from the vertical uniformizer (Prompt B, step 6).** -/
def EtaleAwayFromUniformizer
    (R E : Type*) [CommRing R] [CommRing E] [Algebra R E] (π : R) : Prop :=
  letI : Algebra (Localization.Away π)
      (Localization.Away (algebraMap R E π)) :=
    (Localization.awayMap (algebraMap R E) π).toAlgebra
  Algebra.Etale (Localization.Away π)
    (Localization.Away (algebraMap R E π))

/-- **Narrow standard stability interface (Prompt B, step 6).**  This packages
only the passage of generic étaleness from the full completed cover through
invariant stages, completed base change, product decomposition, and the
section-selected factor. -/
structure CompletedTowerEtaleAwayStabilityPackage
    {R V : Type*} [CommRing R] [CommRing V] [Algebra R V]
    (T : CompletedSelectedStageTowerData R V) (π : R) : Prop where
  /-- Étaleness of the full cover away from `π` propagates to every selected
  completed invariant stage. -/
  propagate :
    (letI := T.stageCommRing T.length; letI := T.stageAlgebra T.length
      EtaleAwayFromUniformizer R (T.CompletedStage T.length) π) →
    ∀ i ≤ T.length,
      letI := T.stageCommRing i; letI := T.stageAlgebra i
      EtaleAwayFromUniformizer R (T.CompletedStage i) π

/-- **Narrow height-one quadratic test (Prompt B, step 7).**  This is the exact
local consequence of localizing at a horizontal prime, using the height-one DVR
theorem and the verified Kummer valuation obstruction.  It does not assert
horizontal parity: it says that an odd multiplicity forces failure of étaleness
away from the vertical prime. -/
structure HorizontalQuadraticRamificationPackage
    (R : Type u) (E : Type v) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [CommRing E] [IsDomain E]
    [Algebra R E] [FaithfulSMul R E] : Prop where
  odd_not_etaleAway : ∀
    (Q : QuadraticGenericFiberData (R := R) (E := E)) (π q : R),
    Prime q → ¬ Associated q π → ¬ Even (multiplicity q Q.integralRepresentative) →
    ¬ EtaleAwayFromUniformizer R E π

/-- Étaleness away from the vertical prime forces even multiplicity at every
horizontal prime of the actual quadratic generic fibre. -/
theorem horizontalEven_of_etaleAwayUniformizer
    {R : Type u} {E : Type v} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing E] [IsDomain E] [Algebra R E] [FaithfulSMul R E]
    (K : HorizontalQuadraticRamificationPackage R E)
    (Q : QuadraticGenericFiberData (R := R) (E := E)) (π : R)
    (hEt : EtaleAwayFromUniformizer R E π) :
    HorizontalEvenMultiplicity Q.integralRepresentative π := by
  intro q hq hassoc
  by_contra hn
  exact K.odd_not_etaleAway Q π q hq hassoc hn hEt

/-- **Quadratic inputs common to all selected stages (Prompt B, step 8).**
These are vertical/base facts, never an étaleness conclusion or a Kummer
presentation. -/
structure CompletedTowerQuadraticBaseData
    (V R : Type*) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Algebra R V] where
  /-- Vertical uniformizer in the completed base. -/
  uniformizer : R
  /-- The vertical element is prime. -/
  uniformizer_prime : Prime uniformizer
  /-- Its image in the Witt DVR is irreducible. -/
  uniformizer_irreducible : Irreducible (algebraMap R V uniformizer)

/-- Assemble the complete actual sectioned quadratic-normalization data at one
selected stage. Every field is derived from the tower, actual quadratic fibre,
and the proved horizontal parity. -/
noncomputable def actualSectionedQuadraticData_of_stage
    {V R : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Algebra R V]
    (T : CompletedSelectedStageTowerData R V)
    (D : CompletedTowerQuadraticBaseData V R) (i : ℕ) (hi : i ≤ T.length)
    (Q : letI := T.stageCommRing i; letI := T.stageAlgebra i
      letI := T.stageDomain i; letI := T.stageFaithful i hi
      QuadraticGenericFiberData (R := R) (E := T.CompletedStage i))
    (hEven : letI := T.stageCommRing i; letI := T.stageAlgebra i
      letI := T.stageDomain i; letI := T.stageFaithful i hi
      HorizontalEvenMultiplicity Q.integralRepresentative D.uniformizer) :
    letI := T.stageCommRing i
    letI := T.stageAlgebra i
    letI := T.stageDomain i
    letI := T.stageFaithful i hi
    ActualSectionedQuadraticNormalizationData V R (T.CompletedStage i) := by
  letI := T.stageCommRing i
  letI := T.stageAlgebra i
  letI := T.stageDomain i
  letI := T.stageFaithful i hi
  exact
    { uniformizerR := D.uniformizer
      uniformizerR_prime := D.uniformizer_prime
      uniformizer_irreducible := D.uniformizer_irreducible
      finite := T.stageFinite i
      normalE := T.stageNormal i
      sec := T.completedStageSection i
      genericQuadratic := Q
      horizontalEven := hEven }

/-- The first bad stage has an actual quadratic generic fibre: the étale arm of
`selectedCompletedAdjacent_trivial_or_quadratic` contradicts badness. -/
theorem firstBadStage_has_actualQuadraticGenericFiber
    {R V : Type*} [CommRing R] [CommRing V] [Algebra R V]
    (T : CompletedSelectedStageTowerData R V) (i : ℕ) (hi : i < T.length)
    (hadj : letI := T.stageCommRing (i + 1); letI := T.stageAlgebra (i + 1)
      letI := T.stageDomain (i + 1); letI := T.stageFaithful (i + 1) (Nat.succ_le_of_lt hi)
      Algebra.Etale R (T.CompletedStage (i + 1)) ∨
        Nonempty (QuadraticGenericFiberData (R := R) (E := T.CompletedStage (i + 1))))
    (hbad : ¬ T.selectedStageEtale (i + 1)) :
    letI := T.stageCommRing (i + 1)
    letI := T.stageAlgebra (i + 1)
    letI := T.stageDomain (i + 1)
    letI := T.stageFaithful (i + 1) (Nat.succ_le_of_lt hi)
    Nonempty (QuadraticGenericFiberData (R := R) (E := T.CompletedStage (i + 1))) := by
  letI := T.stageCommRing (i + 1)
  letI := T.stageAlgebra (i + 1)
  letI := T.stageDomain (i + 1)
  letI := T.stageFaithful (i + 1) (Nat.succ_le_of_lt hi)
  rcases hadj with het | hquad
  · exact False.elim (hbad het)
  · exact hquad

/-- A nonzero selected stage cannot be bad once its actual adjacent dichotomy
and étaleness away from the vertical uniformizer are available. -/
theorem selectedStageEtale_of_positive
    {V R : Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Algebra R V]
    (T : CompletedSelectedStageTowerData R V)
    (D : CompletedTowerQuadraticBaseData V R)
    (i : ℕ) (hi : i < T.length)
    (K : letI := T.stageCommRing (i + 1); letI := T.stageAlgebra (i + 1)
      letI := T.stageDomain (i + 1); letI := T.stageFaithful (i + 1) (Nat.succ_le_of_lt hi)
      HorizontalQuadraticRamificationPackage R (T.CompletedStage (i + 1)))
    (hadj : letI := T.stageCommRing (i + 1); letI := T.stageAlgebra (i + 1)
      letI := T.stageDomain (i + 1); letI := T.stageFaithful (i + 1) (Nat.succ_le_of_lt hi)
      Algebra.Etale R (T.CompletedStage (i + 1)) ∨
        Nonempty (QuadraticGenericFiberData (R := R) (E := T.CompletedStage (i + 1))))
    (hAway : letI := T.stageCommRing (i + 1); letI := T.stageAlgebra (i + 1)
      EtaleAwayFromUniformizer R (T.CompletedStage (i + 1)) D.uniformizer)
    (hTwo : IsUnit (2 : R)) :
    T.selectedStageEtale (i + 1) := by
  letI := T.stageCommRing (i + 1)
  letI := T.stageAlgebra (i + 1)
  letI := T.stageDomain (i + 1)
  letI := T.stageFaithful (i + 1) (Nat.succ_le_of_lt hi)
  by_contra hbad
  obtain ⟨Q⟩ := firstBadStage_has_actualQuadraticGenericFiber T i hi hadj hbad
  have hEven := horizontalEven_of_etaleAwayUniformizer K Q D.uniformizer hAway
  let AD := actualSectionedQuadraticData_of_stage T D (i + 1) (Nat.succ_le_of_lt hi) Q hEven
  exact hbad (sectioned_quadratic_normalization_isEtale AD hTwo)

/-- **Conditional assembly theorem (historical interface).**  This theorem
assembles the conclusion from an explicitly supplied family of absolute
adjacent alternatives, the stagewise propagation package, and the horizontal
ramification package.  It is retained for compatibility, but is **not** the
deconditioned completed local `(2)`-group theorem: those three inputs contain
deductions that the actual tower argument must derive.  Unlike the former
structure, `CompletedSelectedStageTowerData` itself no longer stores an
`adjacentDichotomy` field. -/
theorem sectioned_finite_twoGroup_completedCover_isEtale
    {V R : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Algebra R V]
    (T : CompletedSelectedStageTowerData R V)
    (D : CompletedTowerQuadraticBaseData V R)
    (S : CompletedTowerEtaleAwayStabilityPackage T D.uniformizer)
    (K : ∀ i, (hi : i ≤ T.length) → letI := T.stageCommRing i; letI := T.stageAlgebra i
      letI := T.stageDomain i; letI := T.stageFaithful i hi
      HorizontalQuadraticRamificationPackage R (T.CompletedStage i))
    (hAdjacent : ∀ i, (hi : i < T.length) →
      letI := T.stageCommRing (i + 1); letI := T.stageAlgebra (i + 1)
      letI := T.stageDomain (i + 1); letI := T.stageFaithful (i + 1) (Nat.succ_le_of_lt hi)
      Algebra.Etale R (T.CompletedStage (i + 1)) ∨
        Nonempty (QuadraticGenericFiberData (R := R) (E := T.CompletedStage (i + 1))))
    (hAway : letI := T.stageCommRing T.length; letI := T.stageAlgebra T.length
      EtaleAwayFromUniformizer R (T.CompletedStage T.length) D.uniformizer)
    (hTwo : IsUnit (2 : R)) :
    T.selectedStageEtale T.length := by
      rcases T with ⟨ l, C, hC₁, hC₂, hC₃, hC₄, hC₅, hC₆, hC₇, hC₈, hC₉, hC₁₀, hC₁₁ ⟩;
      rcases l with ( _ | l );
      · convert Algebra.Etale.of_equiv ( hC₁₁.symm ) using 1 <;> first | exact Iff.rfl | rfl;
      · have := S.propagate hAway l.succ ( by linarith ) ; simp_all +decide [ CompletedSelectedStageTowerData.selectedStageEtale ] ;
        contrapose! this;
        intro hEtaleAway
        obtain ⟨Q⟩ := firstBadStage_has_actualQuadraticGenericFiber ⟨l + 1, C, hC₁, hC₂, hC₃, hC₄, hC₅, hC₆, hC₇, hC₈, hC₉, hC₁₀, hC₁₁⟩ l (by linarith) (hAdjacent l (by linarith)) this
        let hbad := this
        letI : FaithfulSMul R (C (l + 1)) := hC₇ (l + 1) (by omega)
        have hEven := horizontalEven_of_etaleAwayUniformizer (K (l + 1) (by omega)) Q D.uniformizer hEtaleAway
        let AD := actualSectionedQuadraticData_of_stage ⟨l + 1, C, hC₁, hC₂, hC₃, hC₄, hC₅, hC₆, hC₇, hC₈, hC₉, hC₁₀, hC₁₁⟩ D (l + 1) (show l + 1 ≤ l + 1 by omega) Q hEven
        exact hbad (sectioned_quadratic_normalization_isEtale AD hTwo)

end VasiuICM.Conditional