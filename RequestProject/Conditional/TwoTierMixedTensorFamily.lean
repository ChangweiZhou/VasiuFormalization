import RequestProject.Conditional.MixedTensorLieStabilizer
import RequestProject.Verified.DerivedToricTensorDegrees

/-!
# Admissible and locus-defining mixed-tensor families

This formalizes the source-faithful distinction in §§3 and 5 of
`Vasiu_integral_models_streamlined.tex`: a bounded-degree admissible family is
used for reductivity, while its disjoint union with independent extra tensors
cuts out the full Hodge locus.
-/

universe uK uH uM uI uJ
namespace VasiuICM

variable {k : Type uK} {H : Type uH} {M : Type uM}
variable {ι : Type uI} {κ : Type uJ}
variable [Field k] [LieRing H] [LieAlgebra k H]
variable [AddCommGroup M] [Module k M]
variable [Fintype ι] [Fintype κ]

namespace MixedTensorFamily

/-- **Stabilizer of a disjoint union — §§3 and 5.**  The common annihilator of
the admissible and extra families is the intersection of their stabilizers. -/
theorem infinitesimalStabilizer_sum
    (T : MixedTensorFamily k M ι) (U : MixedTensorFamily k M κ)
    (A : AmbientLinearRepresentation k H M) :
    (T.sum U).infinitesimalStabilizer A =
      T.infinitesimalStabilizer A ⊓ U.infinitesimalStabilizer A := by
  ext X
  simp only [mem_infinitesimalStabilizer_iff, Submodule.mem_inf]
  constructor
  · intro h
    exact ⟨fun i => h (Sum.inl i), fun j => h (Sum.inr j)⟩
  · rintro ⟨hT, hU⟩ i
    cases i with
    | inl i => exact hT i
    | inr j => exact hU j

/-- The full locus stabilizer is contained in the admissible stabilizer. -/
theorem infinitesimalStabilizer_sum_le_left
    (T : MixedTensorFamily k M ι) (U : MixedTensorFamily k M κ)
    (A : AmbientLinearRepresentation k H M) :
    (T.sum U).infinitesimalStabilizer A ≤ T.infinitesimalStabilizer A := by
  rw [infinitesimalStabilizer_sum]
  exact inf_le_left

/-- The full locus stabilizer is contained in the extra-family stabilizer. -/
theorem infinitesimalStabilizer_sum_le_right
    (T : MixedTensorFamily k M ι) (U : MixedTensorFamily k M κ)
    (A : AmbientLinearRepresentation k H M) :
    (T.sum U).infinitesimalStabilizer A ≤ U.infinitesimalStabilizer A := by
  rw [infinitesimalStabilizer_sum]
  exact inf_le_right

/-- **Lie stabilizer of a disjoint union — §§3 and 5.**  At Lie-subalgebra
level the full stabilizer is likewise the intersection. -/
theorem infinitesimalStabilizerLie_sum
    (T : MixedTensorFamily k M ι) (U : MixedTensorFamily k M κ)
    (A : AmbientLieRepresentation k H M) :
    (T.sum U).infinitesimalStabilizerLie A =
      T.infinitesimalStabilizerLie A ⊓ U.infinitesimalStabilizerLie A := by
  ext X
  simp only [mem_infinitesimalStabilizerLie_iff, LieSubalgebra.mem_inf]
  constructor
  · intro h
    exact ⟨fun i => h (Sum.inl i), fun j => h (Sum.inr j)⟩
  · rintro ⟨hT, hU⟩ i
    cases i with
    | inl i => exact hT i
    | inr j => exact hU j

end MixedTensorFamily

/-- **Strong special-case two-tier Hodge tensor data — §§3 and 5.**  This is
the stronger compatibility case in which the admissible family already
recovers the target Lie algebra exactly.  The general source does not require
this; use `SeparatedHodgeTensorData` for the source-faithful boundary.  Locus
recovery remains derived rather than stored. -/
structure TwoTierHodgeTensorData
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
  admissibleLieRecovery :
    let _ := admissibleFintype
    admissibleFamily.infinitesimalStabilizerLie A = targetLie
  extraTensorInvariant :
    let _ := extraFintype
    targetLie ≤ extraLocusFamily.infinitesimalStabilizerLie A

namespace TwoTierHodgeTensorData

variable {A : AmbientLieRepresentation k H M}

attribute [local instance] TwoTierHodgeTensorData.admissibleFintype
attribute [local instance] TwoTierHodgeTensorData.extraFintype

/-- **Full locus family — §5.**  This is the disjoint union of the low-degree
admissible tensors and the independent extra locus-defining tensors. -/
noncomputable def locusFamily (D : TwoTierHodgeTensorData A) :=
  letI := D.admissibleFintype
  letI := D.extraFintype
  D.admissibleFamily.sum D.extraLocusFamily

/-- **Derived full-locus Lie recovery — §§3 and 5.**  Recovery follows from
intersection, admissible recovery, and invariance of every extra tensor; it is
not primitive data. -/
theorem locusLieRecovery (D : TwoTierHodgeTensorData A) :
    D.locusFamily.infinitesimalStabilizerLie A = D.targetLie := by
  rw [locusFamily, MixedTensorFamily.infinitesimalStabilizerLie_sum,
    D.admissibleLieRecovery]
  exact inf_eq_left.mpr D.extraTensorInvariant

/-- **Underlying-module form of full-locus Lie recovery — §§3 and 5.**
The common kernel defining the tangent equations has precisely the underlying
module of the target Lie algebra.  This is derived from `locusLieRecovery`, not
stored as additional recovery data. -/
theorem locusLieRecovery_toSubmodule (D : TwoTierHodgeTensorData A) :
    D.locusFamily.infinitesimalStabilizer
        A.toAmbientLinearRepresentation =
      D.targetLie.toSubmodule := by
  exact congrArg LieSubalgebra.toSubmodule D.locusLieRecovery

/-- Membership in the raw full-locus stabilizer is equivalent to membership in
the recovered target Lie algebra. -/
theorem mem_locusStabilizer_iff_mem_targetLie (D : TwoTierHodgeTensorData A)
    (X : H) :
    X ∈ D.locusFamily.infinitesimalStabilizer
        A.toAmbientLinearRepresentation ↔ X ∈ D.targetLie := by
  rw [D.locusLieRecovery_toSubmodule]
  rfl

/-- Membership in the recovered target Lie algebra is equivalent to membership
in the raw full-locus stabilizer. -/
theorem mem_targetLie_iff_mem_locusStabilizer (D : TwoTierHodgeTensorData A)
    (X : H) :
    X ∈ D.targetLie ↔
      X ∈ D.locusFamily.infinitesimalStabilizer
        A.toAmbientLinearRepresentation :=
  (D.mem_locusStabilizer_iff_mem_targetLie X).symm

/-- **Admissibility certificate for only the low-degree family — §3.1.**
No degree condition is imposed on the extra or full locus family. -/
structure AdmissibilityData (D : TwoTierHodgeTensorData A)
    (p : ℕ) (IntegrallyReductiveG SelfDualLattice : Prop) : Prop where
  admissibleAtP :
    let _ := D.admissibleFintype
    AdmissibleAtP p IntegrallyReductiveG SelfDualLattice
      D.admissibleFamily.degree

/-- **Admissible-family degree bound — Definition `def:admissible-tensors`,
§3.1.**  Only the low-degree family inherits the Faltings bound. -/
theorem admissible_family_degree_bound (D : TwoTierHodgeTensorData A)
    {p : ℕ} {IntegrallyReductiveG SelfDualLattice : Prop}
    (h : D.AdmissibilityData p IntegrallyReductiveG SelfDualLattice) :
    D.admissibleFamily.degree ≤ 2 * (p - 2) :=
  h.admissibleAtP.2.2

/-- **Degree-four admissible-family constructor — §3.3.**  The explicit
projector/Killing/toric family occupies the admissible tier, while the supplied
extra locus family remains independent and may have larger degree. -/
noncomputable def ofExplicitDegreeFourAdmissible
    (A : AmbientLieRepresentation k H M)
    (projector killing inverseKilling : MixedTensorComponent k M 2 2)
    (idempotents : ι → MixedTensorComponent k M 1 1)
    (extra : MixedTensorFamily k M κ) (target : LieSubalgebra k H)
    (hrecover : ((derivedTensorFamily projector killing inverseKilling).sum
      (toricTensorFamily idempotents)).infinitesimalStabilizerLie A = target)
    (hextra : target ≤ extra.infinitesimalStabilizerLie A) :
    TwoTierHodgeTensorData A where
  AdmissibleIndex := Fin 3 ⊕ ι
  ExtraIndex := κ
  admissibleFintype := inferInstance
  extraFintype := inferInstance
  admissibleFamily := (derivedTensorFamily projector killing inverseKilling).sum
    (toricTensorFamily idempotents)
  extraLocusFamily := extra
  targetLie := target
  admissibleLieRecovery := hrecover
  extraTensorInvariant := hextra

end TwoTierHodgeTensorData
end VasiuICM
