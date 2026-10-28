import RequestProject.Vasiu.EmbeddingSameRangeClopenEffectivity
import RequestProject.Vasiu.LocalCompletionPointFamilyFibreRange
import Mathlib.Topology.Connected.Clopen

/-! Actual original and localized-completion closed fibres are homeomorphic
through the SAME original zeroth thickening. No scheme residue-field
identification, completion locality, or geometric connectedness is assumed. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
namespace VasiuICM
variable (B : Type u) [CommRing B] [IsLocalRing B]

theorem localOriginalPowerZeroSpec_range :
    Set.range (idealPowerCoefficientStructure (IsLocalRing.maximalIdeal B) 0) =
      {IsLocalRing.closedPoint B} := by
  change Set.range (PrimeSpectrum.comap
    (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal B) ^ (0+1)))) = _
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
    Ideal.mk_ker, pow_one]
  ext x
  rw [PrimeSpectrum.mem_zeroLocus, Set.mem_singleton_iff]
  change IsLocalRing.maximalIdeal B ≤ x.asIdeal ↔ _
  constructor
  · intro hx
    exact PrimeSpectrum.ext
      (((IsLocalRing.maximalIdeal.isMaximal B).eq_of_le x.isPrime.ne_top hx).symm)
  · intro hx
    subst x
    exact le_rfl

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of B))

def localOriginalPowerZeroFibreHomeomorph :
    idealPowerFamily (IsLocalRing.maximalIdeal B) p 0 ≃ₜ
      p.fiber (IsLocalRing.closedPoint B) := by
  let a := idealPowerCoefficientStructure (IsLocalRing.maximalIdeal B) 0
  letI : IsClosedImmersion a := IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal B) ^ (0+1))))
    Ideal.Quotient.mk_surjective
  exact embeddingSameRangeHomeomorph (pullback.fst p a)
    (p.fiberι (IsLocalRing.closedPoint B)) (pullback.fst p a).isEmbedding
    (p.fiberι _).isEmbedding (by
      rw [Scheme.Pullback.range_fst, localOriginalPowerZeroSpec_range,
        Scheme.Hom.range_fiberι])

def localCompletionClosedFibreOriginalHomeomorph :
    let q := pullback.snd p (localCompletionPointSpecMap B ≫
      coefficientCompletedBaseStructure (IsLocalRing.maximalIdeal B))
    q.fiber (IsLocalRing.closedPoint (LocalCompletionPointRing B)) ≃ₜ
      p.fiber (IsLocalRing.closedPoint B) := by
  let q := pullback.snd p (localCompletionPointSpecMap B ≫
    coefficientCompletedBaseStructure (IsLocalRing.maximalIdeal B))
  let j := localCompletionPointFamilyPowerZeroRestriction B p
  let e := embeddingSameRangeHomeomorph j
    (q.fiberι (IsLocalRing.closedPoint (LocalCompletionPointRing B)))
    j.isEmbedding (q.fiberι _).isEmbedding
    (localCompletionPointFamilyPowerZeroRestriction_fibre_range B p)
  exact e.symm.trans (localOriginalPowerZeroFibreHomeomorph B p)

theorem original_closedFibre_preconnected_of_localCompletion
    (h : PreconnectedSpace
      ((pullback.snd p (localCompletionPointSpecMap B ≫
        coefficientCompletedBaseStructure (IsLocalRing.maximalIdeal B))).fiber
          (IsLocalRing.closedPoint (LocalCompletionPointRing B)))) :
    PreconnectedSpace (p.fiber (IsLocalRing.closedPoint B)) := by
  letI := h
  let e := localCompletionClosedFibreOriginalHomeomorph B p
  exact e.surjective.denseRange.preconnectedSpace e.continuous

end VasiuICM
#print axioms VasiuICM.localOriginalPowerZeroSpec_range
#print axioms VasiuICM.localOriginalPowerZeroFibreHomeomorph
#print axioms VasiuICM.localCompletionClosedFibreOriginalHomeomorph
#print axioms VasiuICM.original_closedFibre_preconnected_of_localCompletion
