import RequestProject.Conditional.TwoTierMixedTensorFamily

/-!
# Separated admissible and locus-defining Hodge tensor data

This module formalizes the distinction in §3.1 of
`Vasiu_integral_models_streamlined.tex`: low-degree admissible tensors control
integral reductivity, while a possibly larger rational family defines the
Hodge locus and recovers its target Lie algebra.
-/

universe uK uH uM uI uJ
-- Mathlib v4.31: the commutator Lie ring on an associative ring is no longer a global instance.
attribute [local instance 100] LieRing.ofAssociativeRing

namespace VasiuICM

variable {k : Type uK} {H : Type uH} {M : Type uM}
variable [Field k] [LieRing H] [LieAlgebra k H]
variable [AddCommGroup M] [Module k M]

/-- **Separated two-tier tensor data — §3.1.**  The target Lie algebra is only
assumed to fix each tensor tier.  The substantive no-extra-symmetries input is
a reverse inclusion for their full disjoint union; exact recovery is not a
field. -/
structure SeparatedHodgeTensorData
    (A : AmbientLieRepresentation k H M) where
  AdmissibleIndex : Type uI
  ExtraIndex : Type uJ
  admissibleFintype : Fintype AdmissibleIndex
  extraFintype : Fintype ExtraIndex
  admissibleFamily :
    let _ := admissibleFintype
    MixedTensorFamily k M AdmissibleIndex
  extraLocusFamily :
    let _ := extraFintype
    MixedTensorFamily k M ExtraIndex
  targetLie : LieSubalgebra k H
  admissibleTensorInvariant :
    let _ := admissibleFintype
    targetLie ≤ admissibleFamily.infinitesimalStabilizerLie A
  extraTensorInvariant :
    let _ := extraFintype
    targetLie ≤ extraLocusFamily.infinitesimalStabilizerLie A
  locusNoExtraInfinitesimalSymmetries :
    let _ := admissibleFintype
    let _ := extraFintype
    (admissibleFamily.sum extraLocusFamily).infinitesimalStabilizerLie A ≤ targetLie

namespace SeparatedHodgeTensorData

variable {A : AmbientLieRepresentation k H M}

attribute [local instance] SeparatedHodgeTensorData.admissibleFintype
attribute [local instance] SeparatedHodgeTensorData.extraFintype

/-- **Full rational locus family — §§3.1 and 5.**  This is the disjoint union
of the admissible family and the additional locus-defining tensors. -/
noncomputable def locusFamily (D : SeparatedHodgeTensorData A) :=
  letI := D.admissibleFintype
  letI := D.extraFintype
  D.admissibleFamily.sum D.extraLocusFamily

/-- **Forward full-locus invariance — §3.1.**  Since the target Lie algebra
fixes each tier, it fixes their full disjoint union. -/
theorem targetLie_le_locusStabilizerLie (D : SeparatedHodgeTensorData A) :
    D.targetLie ≤ D.locusFamily.infinitesimalStabilizerLie A := by
  rw [locusFamily, MixedTensorFamily.infinitesimalStabilizerLie_sum]
  exact le_inf D.admissibleTensorInvariant D.extraTensorInvariant

/-- **Derived full-locus Lie recovery — §§3.1 and 5.**  Equality follows by
antisymmetry from tierwise invariance and the source-specific assertion that
the full locus family has no extra infinitesimal symmetries. -/
theorem locusLieRecovery (D : SeparatedHodgeTensorData A) :
    D.locusFamily.infinitesimalStabilizerLie A = D.targetLie := by
  apply le_antisymm
  · simpa [locusFamily] using! D.locusNoExtraInfinitesimalSymmetries
  · exact D.targetLie_le_locusStabilizerLie

/-- **Underlying-module full-locus recovery — Lemma `lem:tangent`.**  This is
the module equality used to transport the slice and tangent package. -/
theorem locusLieRecovery_toSubmodule (D : SeparatedHodgeTensorData A) :
    D.locusFamily.infinitesimalStabilizer A.toAmbientLinearRepresentation =
      D.targetLie.toSubmodule :=
  congrArg LieSubalgebra.toSubmodule D.locusLieRecovery

/-- **Full-locus membership criterion — §5.**  Membership in the raw common
stabilizer is equivalent to membership in the recovered target Lie algebra. -/
theorem mem_locusStabilizer_iff_mem_targetLie
    (D : SeparatedHodgeTensorData A) (X : H) :
    X ∈ D.locusFamily.infinitesimalStabilizer A.toAmbientLinearRepresentation ↔
      X ∈ D.targetLie := by
  rw [D.locusLieRecovery_toSubmodule]
  rfl

/-- **Reverse full-locus membership criterion — §5.**  This is the symmetric
orientation of `mem_locusStabilizer_iff_mem_targetLie`. -/
theorem mem_targetLie_iff_mem_locusStabilizer
    (D : SeparatedHodgeTensorData A) (X : H) :
    X ∈ D.targetLie ↔
      X ∈ D.locusFamily.infinitesimalStabilizer A.toAmbientLinearRepresentation :=
  (D.mem_locusStabilizer_iff_mem_targetLie X).symm

/-- **Admissibility belongs only to the low-degree tier — §3.1.**
`IntegrallyReductiveG` remains the source-specific geometric reductivity
property; it is not inferred from exact Lie recovery.  No degree condition is
placed on the extra or full locus family. -/
structure AdmissibilityData (D : SeparatedHodgeTensorData A)
    (p : ℕ) (IntegrallyReductiveG SelfDualLattice : Prop) : Prop where
  admissibleAtP :
    let _ := D.admissibleFintype
    AdmissibleAtP p IntegrallyReductiveG SelfDualLattice
      D.admissibleFamily.degree

/-- **Admissible-family degree bound — Definition `def:admissible-tensors`,
§3.1.**  The Faltings bound applies to the admissible tier alone and says
nothing about degrees in the complete locus family. -/
theorem admissible_family_degree_bound (D : SeparatedHodgeTensorData A)
    {p : ℕ} {IntegrallyReductiveG SelfDualLattice : Prop}
    (h : D.AdmissibilityData p IntegrallyReductiveG SelfDualLattice) :
    D.admissibleFamily.degree ≤ 2 * (p - 2) :=
  h.admissibleAtP.2.2

/-- **Compatibility constructor from the strong special case — §§3.1 and 5.**
A package in which the admissible family already has exact stabilizer yields
the separated package; the old derived full-locus equality supplies the
required reverse inclusion.  There is intentionally no converse. -/
noncomputable def ofStrongTwoTier (D : TwoTierHodgeTensorData A) :
    SeparatedHodgeTensorData A where
  AdmissibleIndex := D.AdmissibleIndex
  ExtraIndex := D.ExtraIndex
  admissibleFintype := D.admissibleFintype
  extraFintype := D.extraFintype
  admissibleFamily := D.admissibleFamily
  extraLocusFamily := D.extraLocusFamily
  targetLie := D.targetLie
  admissibleTensorInvariant := D.admissibleLieRecovery.symm.le
  extraTensorInvariant := D.extraTensorInvariant
  locusNoExtraInfinitesimalSymmetries := D.locusLieRecovery.le

/-- **Strong-package recovery regression — §§3.1 and 5.**  Conversion to the
separated interface derives the same full-locus recovery equality as the old
strong package. -/
theorem ofStrongTwoTier_locusLieRecovery (D : TwoTierHodgeTensorData A) :
    (ofStrongTwoTier D).locusFamily.infinitesimalStabilizerLie A = D.targetLie :=
  (ofStrongTwoTier D).locusLieRecovery

/-- **Logical separation example — §3.1.**  In the one-dimensional abelian Lie
algebra over `ℚ`, the zero target Lie algebra is contained in the full
admissible stabilizer, but they are not equal.  This only documents that
invariance does not imply recovery; it is not a claim about Vasiu's special
saturated construction. -/
theorem admissible_invariance_does_not_force_recovery :
    (⊥ : LieSubalgebra ℚ ℚ) ≤ ⊤ ∧
      (⊤ : LieSubalgebra ℚ ℚ) ≠ ⊥ := by
  constructor
  · exact bot_le
  · intro h
    have hmem : (1 : ℚ) ∈ (⊥ : LieSubalgebra ℚ ℚ) := by
      rw [← h]
      trivial
    simp at hmem

end SeparatedHodgeTensorData
end VasiuICM
