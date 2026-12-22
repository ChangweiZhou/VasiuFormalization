import RequestProject.Concrete.AdelicLevel
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Sheaves.SheafCondition.Sites

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-!
# The first actual finite-adelic level carrier

This module starts the finite-adelic half of the M1 level construction at the
ring-theoretic boundary supplied by Mathlib.  Mathlib defines the finite adele
ring of `Q` as the restricted product of the local completions over the height
one primes of `Z`, with respect to the local integer rings.  The product of
those integer rings maps into the restricted product by the standard structure
map, and Mathlib proves that this map is an open embedding.

The height-one completion integer rings of `Q` are homeomorphic to p-adic
integer rings.  Their compactness and Tychonoff's theorem therefore make the
integral product compact; continuity of the structure map makes its image a
compact-open subset of `A_f`.
-/

open scoped RestrictedProduct
open IsDedekindDomain

namespace VasiuICM

/-- The product of all local integer rings inside the local completions of
`Q`.  This is the ring-level integral factor whose image is the standard
integral subset of `A_f`. -/
noncomputable abbrev RationalFiniteAdeleIntegralProduct : Type :=
  (v : HeightOneSpectrum ℤ) → v.adicCompletionIntegers ℚ

/-- Every local completion-integer ring of `Q` is compact, by its continuous
algebra equivalence with the corresponding p-adic integer ring. -/
noncomputable instance rationalAdicCompletionIntegersCompactSpace
    (v : HeightOneSpectrum ℤ) :
    CompactSpace (v.adicCompletionIntegers ℚ) := by
  letI : Algebra ℤ (v.adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
  exact
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).symm.compactSpace

/-- The product of all local completion-integer rings is compact by
Tychonoff's theorem. -/
noncomputable instance rationalFiniteAdeleIntegralProductCompactSpace :
    CompactSpace RationalFiniteAdeleIntegralProduct := by
  infer_instance

/-- The canonical map from the product of local integer rings into the finite
adele ring. -/
noncomputable def rationalFiniteAdeleIntegralMap :
    RationalFiniteAdeleIntegralProduct → RationalFiniteAdeleRing :=
  RestrictedProduct.structureMap
    (fun v : HeightOneSpectrum ℤ => v.adicCompletion ℚ)
    (fun v : HeightOneSpectrum ℤ => v.adicCompletionIntegers ℚ)
    Filter.cofinite

/-- The integral product embeds injectively into the finite adele ring. -/
theorem rationalFiniteAdeleIntegralMap_injective :
    Function.Injective rationalFiniteAdeleIntegralMap :=
  (RestrictedProduct.isEmbedding_structureMap
    (R := fun v : HeightOneSpectrum ℤ => v.adicCompletion ℚ)
    (A := fun v : HeightOneSpectrum ℤ => v.adicCompletionIntegers ℚ)
    (𝓕 := Filter.cofinite)).injective

/-- The integral product is an open subspace of the finite adele ring under the
canonical restricted-product structure map. -/
theorem rationalFiniteAdeleIntegralMap_isOpenEmbedding :
    Topology.IsOpenEmbedding rationalFiniteAdeleIntegralMap :=
  RestrictedProduct.isOpenEmbedding_structureMap
    (R := fun v : HeightOneSpectrum ℤ => v.adicCompletion ℚ)
    (A := fun v : HeightOneSpectrum ℤ => v.adicCompletionIntegers ℚ)
    (hAopen := fun _ => Valued.isOpen_valuationSubring _)

/-- The image of the integral product is open in the finite adele ring. -/
theorem rationalFiniteAdeleIntegralRange_isOpen :
    IsOpen (Set.range rationalFiniteAdeleIntegralMap) :=
  rationalFiniteAdeleIntegralMap_isOpenEmbedding.isOpen_range

/-- Membership in the integral finite-adele range is exactly integrality at
every finite place. -/
theorem mem_rationalFiniteAdeleIntegralRange_iff
    (x : RationalFiniteAdeleRing) :
    x ∈ Set.range rationalFiniteAdeleIntegralMap ↔
      ∀ v : HeightOneSpectrum ℤ, x v ∈ v.adicCompletionIntegers ℚ := by
  change x ∈ Set.range (RestrictedProduct.structureMap
      (fun v : HeightOneSpectrum ℤ => v.adicCompletion ℚ)
      (fun v : HeightOneSpectrum ℤ => v.adicCompletionIntegers ℚ)
      Filter.cofinite) ↔ _
  rw [RestrictedProduct.range_structureMap]
  rfl

/-- The ring-level integral finite-adele subset.  This is the object to be
transported through the standard represented groups when their point spaces
are topologized. -/
noncomputable def rationalFiniteAdeleIntegralSet :
    Set RationalFiniteAdeleRing :=
  Set.range rationalFiniteAdeleIntegralMap

theorem rationalFiniteAdeleIntegralSet_isOpen :
    IsOpen rationalFiniteAdeleIntegralSet :=
  rationalFiniteAdeleIntegralRange_isOpen

/-- The integral finite-adele locus is compact as the continuous image of the
compact product of all local completion-integer rings. -/
theorem rationalFiniteAdeleIntegralSet_isCompact :
    IsCompact rationalFiniteAdeleIntegralSet := by
  change IsCompact (Set.range rationalFiniteAdeleIntegralMap)
  simpa only [Set.image_univ] using!
    (isCompact_univ.image
      rationalFiniteAdeleIntegralMap_isOpenEmbedding.continuous)

/-- The ring-level integral locus is compact open in the finite adele ring. -/
theorem rationalFiniteAdeleIntegralSet_isCompactOpen :
    IsCompact rationalFiniteAdeleIntegralSet ∧
      IsOpen rationalFiniteAdeleIntegralSet :=
  ⟨rationalFiniteAdeleIntegralSet_isCompact,
    rationalFiniteAdeleIntegralSet_isOpen⟩

end VasiuICM
