import Mathlib.LinearAlgebra.TensorProduct.Basic
import RequestProject.Conditional.StandardSl2CorootWeights

/-!
# Full characters from aggregate standard-coroot weights

This file formalizes the corrected mixed-range AE.3 construction.  A full
character is identified by its vector of integer pairings with all simple
coroots.  The integral candidate is therefore an intersection of aggregate
weight submodules; no multiplicity label occurs in its signature.
-/

namespace VasiuICM

open scoped TensorProduct

universe uR uK uM uA uX uB uT uAuxW
-- uAuxW: universe that Lean 4.28 added to the structure below automatically (Lean 4.31 needs it named).

variable {R : Type uR} [CommRing R] [Nontrivial R]
variable {K : Type uK} [Field K] [Algebra R K]
variable {M : Type uM} [AddCommGroup M] [Module R M]

/-- **All-simple-root aggregate coroot data in corrected AE.3.**  The generic
basis has an assigned full character, and its weight in every supplied
standard `sl₂` string is exactly the corresponding root-datum pairing. -/
structure StandardRootCorootWeightRecoveryData (R : Type uR) (K : Type uK)
    (M : Type uM) [CommRing R] [Nontrivial R] [Field K] [Algebra R K]
    [AddCommGroup M] [Module R M] where
  SimpleRoot : Type uA
  simpleRootFintype : Fintype SimpleRoot
  Character : Type uX
  characterFintype : Fintype Character
  pairing : Character → SimpleRoot → ℤ
  pairing_injective : Function.Injective pairing
  rootData : SimpleRoot → StandardSl2CorootWeightData.{uR, uM, uAuxW} (R := R) (M := M)
  BasisIndex : Type uB
  basisIndexFintype : Fintype BasisIndex
  genericBasis : Module.Basis BasisIndex K (K ⊗[R] M)
  basisCharacter : BasisIndex → Character
  character_occurs : Function.Surjective basisCharacter
  genericCorootWeight : SimpleRoot → BasisIndex → ℤ
  genericCorootWeight_compatibility : ∀ α b,
    genericCorootWeight α b = pairing (basisCharacter b) α

namespace StandardRootCorootWeightRecoveryData

attribute [instance] simpleRootFintype characterFintype basisIndexFintype

/-- **Full-character candidate from all simple-coroot aggregate weights in
corrected AE.3.**  Its only character index is `χ`; multiplicity labels occur
solely inside each supplied rank-one aggregate. -/
noncomputable def fullCharacterSubmodule
    (D : StandardRootCorootWeightRecoveryData R K M) (χ : D.Character) :
    Submodule R M :=
  ⨅ α, (D.rootData α).corootWeightSubmodule (D.pairing χ α)

/-- Generic basis indices lying simultaneously in all simple-coroot weights
of the full character `χ`. -/
def fullCharacterGenericIndices
    (D : StandardRootCorootWeightRecoveryData R K M) (χ : D.Character) :
    Set D.BasisIndex :=
  {b | ∀ α, D.genericCorootWeight α b = D.pairing χ α}

/-- **Generic full-character recovery in corrected AE.3.**  Intersecting all
aggregate simple-coroot weights selects exactly the generic basis vectors with
full character `χ`, by compatibility and injectivity of the root-datum pairing.
-/
theorem fullCharacterGenericIndices_eq
    (D : StandardRootCorootWeightRecoveryData R K M) (χ : D.Character) :
    D.fullCharacterGenericIndices χ = {b | D.basisCharacter b = χ} := by
  ext b
  simp only [fullCharacterGenericIndices, Set.mem_setOf_eq]
  constructor
  · intro h
    apply D.pairing_injective
    funext α
    rw [← D.genericCorootWeight_compatibility α b, h α]
  · intro h α
    rw [D.genericCorootWeight_compatibility, h]

/-- **Exact integral descent interface for aggregate intersections in corrected
AE.3.**  It asserts direct-sum descent and identifies the base change of each
explicitly defined candidate with the generic basis span selected above.  It
contains neither a torus nor an equality of torus actions. -/
structure CorootWeightIntersectionDescentInterface
    (D : StandardRootCorootWeightRecoveryData R K M) where
  candidateDecomposition :
    ((χ : D.Character) → D.fullCharacterSubmodule χ) ≃ₗ[R] M
  baseChange : Submodule R M → Submodule K (K ⊗[R] M)
  baseChange_candidate : ∀ χ,
    baseChange (D.fullCharacterSubmodule χ) =
      Submodule.span K (D.genericBasis '' D.fullCharacterGenericIndices χ)

/-- **Aggregate full-character decomposition in corrected AE.3.**  This is the
explicit candidate decomposition supplied by integral descent. -/
noncomputable def fullCharacterDecomposition
    (D : StandardRootCorootWeightRecoveryData R K M)
    (I : CorootWeightIntersectionDescentInterface D) :
    ((χ : D.Character) → D.fullCharacterSubmodule χ) ≃ₗ[R] M :=
  I.candidateDecomposition

/-- **Actual represented-torus actions on recovered candidates in corrected
AE.3.**  Both actual generic scalars and action characters depend on the torus.
Faithfulness and the endpoint from character equality are source
representation interfaces, not preinstalled cross-torus equality. -/
structure MixedRangeRepresentedTorusAction
    (D : StandardRootCorootWeightRecoveryData R K M) where
  RepresentedTorus : Type uT
  actualGenericAction : RepresentedTorus → D.BasisIndex → K
  actionCharacter : RepresentedTorus → D.Character → K
  genericBasis_action : ∀ T b,
    actualGenericAction T b = actionCharacter T (D.basisCharacter b)
  candidate_is_character_submodule :
    RepresentedTorus → D.Character → Prop
  faithful : RepresentedTorus → Prop
  equal_of_actionCharacter_eq :
    CorootWeightIntersectionDescentInterface D →
    ∀ p s, s ≤ p → p ≤ 2 * s → ∀ T₁ T₂,
    faithful T₁ → faithful T₂ →
    (∀ χ, candidate_is_character_submodule T₁ χ) →
    (∀ χ, candidate_is_character_submodule T₂ χ) →
    (∀ χ, actionCharacter T₁ χ = actionCharacter T₂ χ) → T₁ = T₂

/-- **Equality of the two actual mixed-range action characters from their
common generic action.**  Character occurrence selects a basis vector, so the
actual cross-torus generic-action equality is load-bearing. -/
theorem mixedRange_actionCharacter_eq_of_commonGenericAction
    (D : StandardRootCorootWeightRecoveryData R K M)
    (I : MixedRangeRepresentedTorusAction D)
    (T₁ T₂ : I.RepresentedTorus)
    (commonGenericAction : ∀ b,
      I.actualGenericAction T₁ b = I.actualGenericAction T₂ b)
    (χ : D.Character) :
    I.actionCharacter T₁ χ = I.actionCharacter T₂ χ := by
  obtain ⟨b, hb⟩ := D.character_occurs χ
  calc
    I.actionCharacter T₁ χ = I.actualGenericAction T₁ b := by
      rw [I.genericBasis_action, hb]
    _ = I.actualGenericAction T₂ b := commonGenericAction b
    _ = I.actionCharacter T₂ χ := by
      rw [I.genericBasis_action, hb]

/-- **Conditional mixed-range represented maximal-torus recovery in corrected
AE.3 (`s ≤ p ≤ 2s`).**  The aggregate intersection descent, both numerical
range hypotheses, faithful actual actions, and common generic action are all
explicit source inputs.  The remaining source theorem is precisely that
Vasiu's two lifted tori instantiate these data and have this common generic
action. -/
theorem ae3_torusRecovery_of_s_le_p_le_two_mul_s
    (D : StandardRootCorootWeightRecoveryData R K M)
    (descent : CorootWeightIntersectionDescentInterface D)
    (I : MixedRangeRepresentedTorusAction D)
    (p s : ℕ) (s_le_p : s ≤ p) (p_le_two_mul_s : p ≤ 2 * s)
    (T₁ T₂ : I.RepresentedTorus) (hT₁ : I.faithful T₁)
    (hT₂ : I.faithful T₂)
    (candidate₁ : ∀ χ, I.candidate_is_character_submodule T₁ χ)
    (candidate₂ : ∀ χ, I.candidate_is_character_submodule T₂ χ)
    (commonGenericAction : ∀ b,
      I.actualGenericAction T₁ b = I.actualGenericAction T₂ b) :
    T₁ = T₂ := by
  apply I.equal_of_actionCharacter_eq descent p s s_le_p p_le_two_mul_s
    T₁ T₂ hT₁ hT₂ candidate₁ candidate₂
  exact D.mixedRange_actionCharacter_eq_of_commonGenericAction I T₁ T₂
    commonGenericAction

end StandardRootCorootWeightRecoveryData
end VasiuICM

#print axioms VasiuICM.StandardRootCorootWeightRecoveryData.fullCharacterSubmodule
#print axioms VasiuICM.StandardRootCorootWeightRecoveryData.mixedRange_actionCharacter_eq_of_commonGenericAction
#print axioms VasiuICM.StandardRootCorootWeightRecoveryData.ae3_torusRecovery_of_s_le_p_le_two_mul_s
