import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-!
# The finite adele ring of `ℚ` is locally compact

Informal source reference: `Va3_src/Va3_2003.tex`, §2.1, where the ambient
finite-adelic group of a Shimura pair is a **locally compact** totally
disconnected topological group.

Pinned Mathlib has no `LocallyCompactSpace` instance for
`IsDedekindDomain.FiniteAdeleRing`.  The argument reproduced here is the one
used for the adelic Haar measure in the authorized external donor
`anthropics/fermats-last-theorem`, commit
`aa2d8b34692b16c70f699536de0d8e75b9a3e9ef`, file
`Definitions/Def_NumberField_AdelicHaar.lean` (instance
`NumberField.AdelicHaar.locallyCompactSpace_finiteAdeleRing`): the finite adele
ring *is* the restricted product of the adic completions with respect to their
rings of integers, so Mathlib's restricted-product criterion
`RestrictedProduct.locallyCompactSpace_of_addGroup` applies once each ring of
integers is shown to be compact open.  Only that smallest dependency closure is
reproduced, specialized to `R = ℤ`, `K = ℚ`; no Haar-measure material is
ported.  See `FLT_REUSE_LEDGER.md`.

* `compactSpace_adicCompletionIntegers_rat` — `ℤ_v ≅ ℤ_p` is compact;
* `locallyCompactSpace_adicCompletion_rat` — hence `ℚ_v` is locally compact,
  having a compact open additive subgroup;
* `locallyCompactSpace_finiteAdeleRing_rat` — hence so is `𝔸_f`;
* `t1Space_finiteAdeleRing_rat`, `t2Space_finiteAdeleRing_rat` — separation,
  needed to make the unit groups of `𝔸_f` locally compact downstream.
-/

namespace VasiuICM

open IsDedekindDomain

open scoped RestrictedProduct Pointwise

set_option synthInstance.maxHeartbeats 1000000

/-- **The `v`-adic integers of `ℚ` are compact.**  Under the continuous
`ℤ`-algebra isomorphism `v.adicCompletionIntegers ℚ ≃A[ℤ] ℤ_[p]` of Mathlib's
`Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv`, this is the
compactness of the `p`-adic integers.  (Upstream FLT proves the corresponding
statement for a general Dedekind domain that is free and finite over `ℤ`.) -/
theorem compactSpace_adicCompletionIntegers_rat (v : HeightOneSpectrum ℤ) :
    CompactSpace (v.adicCompletionIntegers ℚ) := by
  haveI : Fact (Nat.Prime (Rat.HeightOneSpectrum.primesEquiv (R := ℤ) v : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv (R := ℤ) v).2⟩
  letI : Algebra ℤ ↥(v.adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
  exact (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv
    (R := ℤ) v).toHomeomorph.symm.compactSpace

/-- **Each adic completion of `ℚ` is locally compact**: its ring of integers is
a compact open additive subgroup, so every point has the compact neighbourhood
obtained by translating it. -/
theorem locallyCompactSpace_adicCompletion_rat (v : HeightOneSpectrum ℤ) :
    LocallyCompactSpace (v.adicCompletion ℚ) := by
  haveI := compactSpace_adicCompletionIntegers_rat v
  have hO : IsOpen (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)) :=
    Valued.isOpen_valuationSubring _
  have hC : IsCompact (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)) :=
    isCompact_iff_compactSpace.mpr inferInstance
  haveI : WeaklyLocallyCompactSpace (v.adicCompletion ℚ) := by
    refine ⟨fun x =>
      ⟨x +ᵥ (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)), hC.vadd x, ?_⟩⟩
    refine (hO.vadd x).mem_nhds ?_
    simpa using! Set.vadd_mem_vadd_set (a := x) (zero_mem (v.adicCompletionIntegers ℚ))
  infer_instance

/-- **The finite adele ring of `ℚ` is locally compact.**  This is the ported
conclusion of the donor instance
`NumberField.AdelicHaar.locallyCompactSpace_finiteAdeleRing`: the finite adele
ring is the restricted product of the locally compact adic completions with
respect to their compact open rings of integers. -/
theorem locallyCompactSpace_finiteAdeleRing_rat :
    LocallyCompactSpace (FiniteAdeleRing ℤ ℚ) := by
  haveI : Fact (∀ v : HeightOneSpectrum ℤ,
      IsOpen (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ))) :=
    ⟨fun _ ↦ Valued.isOpen_valuationSubring _⟩
  haveI := locallyCompactSpace_adicCompletion_rat
  haveI := compactSpace_adicCompletionIntegers_rat
  exact inferInstanceAs (LocallyCompactSpace
    (Πʳ v : HeightOneSpectrum ℤ, [v.adicCompletion ℚ, v.adicCompletionIntegers ℚ]))

/-- The finite adele ring of `ℚ` is a T₁ space, being a restricted product of
T₁ spaces. -/
theorem t1Space_finiteAdeleRing_rat : T1Space (FiniteAdeleRing ℤ ℚ) :=
  inferInstanceAs <| T1Space <|
    Πʳ v : HeightOneSpectrum ℤ, [v.adicCompletion ℚ, v.adicCompletionIntegers ℚ]

/-- The finite adele ring of `ℚ` is Hausdorff: it is a T₁ topological group. -/
theorem t2Space_finiteAdeleRing_rat : T2Space (FiniteAdeleRing ℤ ℚ) := by
  haveI := t1Space_finiteAdeleRing_rat
  infer_instance

end VasiuICM

/-! ## Soundness check -/

#print axioms VasiuICM.compactSpace_adicCompletionIntegers_rat
#print axioms VasiuICM.locallyCompactSpace_finiteAdeleRing_rat
