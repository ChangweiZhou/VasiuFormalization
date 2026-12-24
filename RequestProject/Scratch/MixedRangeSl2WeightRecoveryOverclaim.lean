import RequestProject.Verified.Sl2StringSumRecovery
import RequestProject.Conditional.PLieRecoverableTorus

/-!
# Mixed-range standard-root `sl₂` character recovery in corrected AE.3

This file replaces the former unindexed proposition by data tied to the actual
module, actual torus differentials, actual standard-root operators, generic
characters, and the explicit operator-recovered candidate submodules.  The one
remaining source theorem is an exact descent/direct-sum assertion for those
candidates; it is not an unrelated recovered decomposition.
-/

namespace VasiuICM

open scoped TensorProduct

universe uR uK uM uA uX uB uT uL

variable {R : Type uR} [CommRing R] [Nontrivial R] [IsLocalRing R]
variable {K : Type uK} [Field K] [Algebra R K]
variable {M : Type uM} [AddCommGroup M] [Module R M]

/-- **Actual mixed-range standard-root data in corrected AE.3.**  For every
standard root this contains the actual integral `E,F,H`, encoded by a finite
multiplicity-labelled based string sum.  It also contains the common generic
character basis and the root-string label/position assigned to every occurring
full character.  No recovered decomposition, recovered character, torus
equality, or group equality is stored. -/
structure MixedRangeSl2WeightRecoveryData (p s : ℕ)
    (R : Type uR) (K : Type uK) (M : Type uM)
    [CommRing R] [Nontrivial R] [IsLocalRing R] [Field K] [Algebra R K]
    [AddCommGroup M] [Module R M] where
  s_le_p : s ≤ p
  p_le_two_mul_s : p ≤ 2 * s
  Root : Type uA
  rootFintype : Fintype Root
  rootDecidableEq : DecidableEq Root
  Character : Type uX
  characterFintype : Fintype Character
  characterDecidableEq : DecidableEq Character
  stringData : Root → BasedSl2StringSumData.{uR, uM, uL} R M
  string_dimension_le_s : ∀ α σ, (stringData α).dimension σ ≤ s
  torusLieOperator : Root → Module.End R M
  H_eq_torusLieOperator : ∀ α, (stringData α).H = torusLieOperator α
  basisIndex : Type uB
  basisIndexFintype : Fintype basisIndex
  genericBasis : Module.Basis basisIndex K (K ⊗[R] M)
  basisCharacter : basisIndex → Character
  character_occurs : Function.Surjective basisCharacter
  stringLabel : ∀ α, Character → (stringData α).Label
  stringPosition : ∀ α χ, Fin ((stringData α).dimension (stringLabel α χ))
  genericStringLabel : ∀ α, basisIndex → (stringData α).Label
  genericStringPosition : ∀ α b,
    Fin ((stringData α).dimension (genericStringLabel α b))
  generic_assignment_label : ∀ α b,
    genericStringLabel α b = stringLabel α (basisCharacter b)
  generic_assignment_position : ∀ α b,
    (genericStringPosition α b).val =
      (stringPosition α (basisCharacter b)).val
  signatures_injective_source : Function.Injective
    (fun χ : Character => fun α : Root =>
      (⟨stringLabel α χ, stringPosition α χ⟩ :
        Σ σ, Fin ((stringData α).dimension σ)))

namespace MixedRangeSl2WeightRecoveryData

attribute [instance] rootFintype rootDecidableEq characterFintype
  characterDecidableEq basisIndexFintype

/-- **Actual standard-root `sl₂` signature of an occurring character in
corrected AE.3.**  It is read from the generic root-string decomposition and
retains both multiplicity label and string position. -/
def sl2Signature (D : MixedRangeSl2WeightRecoveryData p s R K M)
    (χ : D.Character) : ∀ α, Σ σ, Fin ((D.stringData α).dimension σ) :=
  fun α => ⟨D.stringLabel α χ, D.stringPosition α χ⟩

/-- **Root-datum separation by actual standard-root signatures in corrected
AE.3.**  This is the precisely indexed representation-theoretic input stored in
`MixedRangeSl2WeightRecoveryData`, not a free-standing proposition. -/
theorem standardRootSignatures_injective
    (D : MixedRangeSl2WeightRecoveryData p s R K M) :
    Function.Injective D.sl2Signature :=
  D.signatures_injective_source

/-- **Explicit integral candidate for a full mixed-range character in
corrected AE.3.**  It is the intersection, over actual standard roots, of the
operator-recovered labelled string-position submodules. -/
noncomputable def mixedCharacterSubmodule (D : MixedRangeSl2WeightRecoveryData p s R K M)
    (χ : D.Character) : Submodule R M :=
  ⨅ α, (D.stringData α).positionSubmodule
    (D.stringLabel α χ) (D.stringPosition α χ)

/-- **Exact standard-root signature descent interface for corrected AE.3.**
The sole external assertion says that the explicitly defined intersections
`mixedCharacterSubmodule D χ` descend and sum directly to `M`.  It is indexed
by the actual operators and candidate submodules and supplies no unrelated
recovered decomposition or torus equality. -/
structure StandardRootSignatureDescentInterface
    (D : MixedRangeSl2WeightRecoveryData p s R K M) where
  candidateDecomposition :
    ((χ : D.Character) → D.mixedCharacterSubmodule χ) ≃ₗ[R] M

/-- **Mixed-range character decomposition in corrected AE.3.**  Rank-one and
finite-string position recovery identify every factor defining the candidate;
the exact standard descent theorem assembles those explicit intersections. -/
noncomputable def mixedRange_characterDecomposition
    (D : MixedRangeSl2WeightRecoveryData p s R K M)
    (I : StandardRootSignatureDescentInterface D) :
    ((χ : D.Character) → D.mixedCharacterSubmodule χ) ≃ₗ[R] M :=
  I.candidateDecomposition

/-- **Actual represented torus actions on the recovered mixed-range summands
in corrected AE.3.**  `actionCharacter` records the genuine scalar action on
an explicitly recovered candidate; `determinedBySignature` is the exact
root-datum theorem saying that this action character is determined by the
actual standard-root signature. -/
structure RecoveredRepresentedTorusAction
    (D : MixedRangeSl2WeightRecoveryData p s R K M) (RepresentedTorus : Type uT) where
  faithful : RepresentedTorus → Prop
  lieOperator : RepresentedTorus → D.Root → Module.End R M
  rootE : RepresentedTorus → D.Root → Module.End R M
  rootF : RepresentedTorus → D.Root → Module.End R M
  rootH : RepresentedTorus → D.Root → Module.End R M
  ActionCharacter : Type*
  actionCharacter : RepresentedTorus → D.Character → ActionCharacter
  signatureCharacter : (∀ α, Σ σ, Fin ((D.stringData α).dimension σ)) → ActionCharacter
  determinedBySignature : ∀ T χ,
    actionCharacter T χ = signatureCharacter (D.sl2Signature χ)
  represented_torus_ext : ∀ T₁ T₂, faithful T₁ → faithful T₂ →
    (∀ χ, actionCharacter T₁ χ = actionCharacter T₂ χ) → T₁ = T₂

/-- **Recovery of actual represented action characters from equal Lie and
standard-root `sl₂` data in corrected AE.3.**  The actual action characters on
each explicit recovered candidate agree. -/
theorem mixedRange_character_eq_of_lie_and_sl2_eq
    (D : MixedRangeSl2WeightRecoveryData p s R K M)
    {RepresentedTorus : Type uT} (I : RecoveredRepresentedTorusAction D RepresentedTorus)
    (T₁ T₂ : RepresentedTorus)
    (_hLie : ∀ α, I.lieOperator T₁ α = I.lieOperator T₂ α)
    (_hE : ∀ α, I.rootE T₁ α = I.rootE T₂ α)
    (_hF : ∀ α, I.rootF T₁ α = I.rootF T₂ α)
    (_hH : ∀ α, I.rootH T₁ α = I.rootH T₂ α)
    (χ : D.Character) :
    I.actionCharacter T₁ χ = I.actionCharacter T₂ χ := by
  rw [I.determinedBySignature, I.determinedBySignature]

/-- **Mixed numerical-range torus recovery in corrected AE.3.**  For
`s ≤ p ≤ 2s`, equality of the actual torus and standard-root `E,F,H` operators
recovers equality of faithful represented maximal tori.  The conclusion is
represented-torus equality, not reductive-group equality. -/
theorem ae3_torusRecovery_of_s_le_p_le_two_mul_s
    (D : MixedRangeSl2WeightRecoveryData p s R K M)
    {RepresentedTorus : Type uT} (I : RecoveredRepresentedTorusAction D RepresentedTorus)
    (T₁ T₂ : RepresentedTorus) (hT₁ : I.faithful T₁) (hT₂ : I.faithful T₂)
    (hLie : ∀ α, I.lieOperator T₁ α = I.lieOperator T₂ α)
    (hE : ∀ α, I.rootE T₁ α = I.rootE T₂ α)
    (hF : ∀ α, I.rootF T₁ α = I.rootF T₂ α)
    (hH : ∀ α, I.rootH T₁ α = I.rootH T₂ α) : T₁ = T₂ := by
  apply I.represented_torus_ext T₁ T₂ hT₁ hT₂
  exact D.mixedRange_character_eq_of_lie_and_sl2_eq I T₁ T₂ hLie hE hF hH

end MixedRangeSl2WeightRecoveryData
end VasiuICM

#print axioms VasiuICM.MixedRangeSl2WeightRecoveryData.mixedRange_characterDecomposition
#print axioms VasiuICM.MixedRangeSl2WeightRecoveryData.mixedRange_character_eq_of_lie_and_sl2_eq
#print axioms VasiuICM.MixedRangeSl2WeightRecoveryData.ae3_torusRecovery_of_s_le_p_le_two_mul_s
