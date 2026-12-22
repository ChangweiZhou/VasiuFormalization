import RequestProject.Vasiu.StandardModularFiniteAdeleLevel

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-!
# Integral finite adeles away from `p`

The product of the local integer rings over finite places different from `p`
embeds as a compact-open subset of the away-from-`p` restricted product.
-/

open scoped RestrictedProduct
open IsDedekindDomain

namespace VasiuICM

noncomputable abbrev RationalAwayFromPIntegralProduct
    (p : ℕ) : Type :=
  (v : RationalAwayFromPPlaces p) → v.1.adicCompletionIntegers ℚ

noncomputable instance rationalAwayFromPIntegralProductCompactSpace
    (p : ℕ) :
    CompactSpace (RationalAwayFromPIntegralProduct p) := by
  infer_instance

noncomputable def rationalAwayFromPIntegralMap
    (p : ℕ) (hp : p.Prime) :
    RationalAwayFromPIntegralProduct p → RationalAwayFromPAdeleRing p hp :=
  RestrictedProduct.structureMap
    (fun v : RationalAwayFromPPlaces p => v.1.adicCompletion ℚ)
    (fun v : RationalAwayFromPPlaces p => v.1.adicCompletionIntegers ℚ)
    Filter.cofinite

theorem rationalAwayFromPIntegralMap_isOpenEmbedding
    (p : ℕ) (hp : p.Prime) :
    Topology.IsOpenEmbedding (rationalAwayFromPIntegralMap p hp) :=
  RestrictedProduct.isOpenEmbedding_structureMap
    (R := fun v : RationalAwayFromPPlaces p => v.1.adicCompletion ℚ)
    (A := fun v : RationalAwayFromPPlaces p =>
      v.1.adicCompletionIntegers ℚ)
    (hAopen := fun _ => Valued.isOpen_valuationSubring _)

theorem rationalAwayFromPIntegralMap_injective
    (p : ℕ) (hp : p.Prime) :
    Function.Injective (rationalAwayFromPIntegralMap p hp) :=
  (rationalAwayFromPIntegralMap_isOpenEmbedding p hp).injective

theorem mem_rationalAwayFromPIntegralRange_iff
    (p : ℕ) (hp : p.Prime) (x : RationalAwayFromPAdeleRing p hp) :
    x ∈ Set.range (rationalAwayFromPIntegralMap p hp) ↔
      ∀ v : RationalAwayFromPPlaces p,
        x v ∈ v.1.adicCompletionIntegers ℚ := by
  change x ∈ Set.range (RestrictedProduct.structureMap
      (fun v : RationalAwayFromPPlaces p => v.1.adicCompletion ℚ)
      (fun v : RationalAwayFromPPlaces p =>
        v.1.adicCompletionIntegers ℚ)
      Filter.cofinite) ↔ _
  rw [RestrictedProduct.range_structureMap]
  rfl

noncomputable def rationalAwayFromPIntegralSet
    (p : ℕ) (hp : p.Prime) :
    Set (RationalAwayFromPAdeleRing p hp) :=
  Set.range (rationalAwayFromPIntegralMap p hp)

theorem rationalAwayFromPIntegralSet_isCompact
    (p : ℕ) (hp : p.Prime) :
    IsCompact (rationalAwayFromPIntegralSet p hp) := by
  change IsCompact (Set.range (rationalAwayFromPIntegralMap p hp))
  simpa only [Set.image_univ] using!
    (isCompact_univ.image
      (rationalAwayFromPIntegralMap_isOpenEmbedding p hp).continuous)

theorem rationalAwayFromPIntegralSet_isOpen
    (p : ℕ) (hp : p.Prime) :
    IsOpen (rationalAwayFromPIntegralSet p hp) :=
  (rationalAwayFromPIntegralMap_isOpenEmbedding p hp).isOpen_range

theorem rationalAwayFromPIntegralSet_isCompactOpen
    (p : ℕ) (hp : p.Prime) :
    IsCompact (rationalAwayFromPIntegralSet p hp) ∧
      IsOpen (rationalAwayFromPIntegralSet p hp) :=
  ⟨rationalAwayFromPIntegralSet_isCompact p hp,
    rationalAwayFromPIntegralSet_isOpen p hp⟩

end VasiuICM
