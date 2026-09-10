import RequestProject.Vasiu.CyclotomicThreeBaseChangeSplit

/-!
# Negative regression: splitting a base does not preserve connected components

This module records, as an actual theorem, the reason why the repaired
`Va3GenericComponentComparison` contract must *not* demand that a connected
component over the base stay one connected component after an arbitrary
splitting extension.

Va3, Lemma 6.2.3 (`Va3_src/Va3_2003.tex`, line 4712) says:

> The extension of `m`, viewed as an `E(G₂,X₂)`-morphism, to `K₀` identifies
> each connected component of `Sh_{H₁}(G₁,X₁) ×_{E(G₂,X₂)} K₀` with a
> connected component of `Sh_{H₂}(G₂,X₂)_{K₀}`, … and the fact that each
> connected component of `Sh_{H₁}(G₁,X₁)_{E(G₂,X₂)} K₀` is geometrically
> connected over `K₀` (as `Sh_p(G₁,X₁,H₁)` exists).

Two things are worth reading off.  First, the geometric-connectedness clause
is an *extra* input, deduced from the existence of the source integral
canonical model; it is not a consequence of the components matching over the
smaller base.  Second, it is asserted at `K₀`, not at the reflex-generated
finite Galois base `E_(p)` carrying the descent datum.

The theorem below is the counterexample that makes the first point precise, at
exactly the field where it bites in the modular specialization.  Let
`Cyc = ℚ(ζ₃) = ℚ[X]/(X²+X+1)` be the component field of the fine level-three
modular curve.  Then:

* `spec_connected` — `Spec Cyc` is connected (it is a one-point space); as a
  `ℚ`-scheme it is a single connected component;
* `not_preconnected_selfBaseChange` — `Spec (Cyc ⊗_ℚ Cyc)`, the base change of
  that one connected component along the splitting extension `ℚ → Cyc`, is
  *not* connected.

So "one connected component over the base" does not imply "one connected
component after base change to a splitting extension": the base change of a
connected component can and does break up.  Geometric connectedness over the
extension is strictly more than component matching over the base, and Va3
supplies it from a separate hypothesis.  Demanding it of the reflex-generated
Galois base `E`, which at the modular indices is the identity cover, would be
unfillable; the contract therefore carries a separate
`Va3GeometricComparisonBase` (`K₀`) and states the clause there.

The general ring-theoretic lemma
`not_preconnectedSpace_of_nontrivial_idempotent` is proved for an arbitrary
commutative ring and is what turns a nontrivial idempotent into an actual
disconnection.
-/

noncomputable section

open TensorProduct Polynomial

namespace VasiuICM
namespace Va3ComponentSplittingRegression

/-- **A nontrivial idempotent disconnects the prime spectrum.**  The basic open
of an idempotent `e` is clopen, and `e ↦ basicOpen e` is injective on
idempotents, so `basicOpen e` is neither empty nor everything. -/
theorem not_preconnectedSpace_of_nontrivial_idempotent {R : Type*} [CommRing R]
    {e : R} (he : IsIdempotentElem e) (h0 : e ≠ 0) (h1 : e ≠ 1) :
    ¬ PreconnectedSpace (PrimeSpectrum R) := by
  intro hconn
  have hclopen : IsClopen (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum R)) :=
    PrimeSpectrum.isClopen_basicOpen_of_mul_add e (1 - e)
      (by rw [mul_sub, mul_one, he]; ring) (by ring)
  rcases isClopen_iff.mp hclopen with hempty | huniv
  · apply h0
    refine PrimeSpectrum.basicOpen_injOn_isIdempotentElem he
      (IsIdempotentElem.zero) ?_
    apply SetLike.ext'
    rw [hempty]
    simp
  · apply h1
    refine PrimeSpectrum.basicOpen_injOn_isIdempotentElem he
      (IsIdempotentElem.one) ?_
    apply SetLike.ext'
    rw [huniv]
    simp

/-- Va3's component-splitting field at level three: `ℚ(ζ₃) = ℚ[X]/(X²+X+1)`. -/
abbrev Cyc : Type := CyclotomicThreeSplit.Cyc

/-- **`Spec ℚ(ζ₃)` is connected**: the spectrum of a field is a one-point
space.  Over `ℚ` this is one connected component. -/
instance spec_connected : ConnectedSpace (PrimeSpectrum Cyc) := by
  infer_instance

/-- **That one connected component breaks up over the splitting extension.**

`ℚ(ζ₃) ⊗_ℚ ℚ(ζ₃) ≅ ℚ(ζ₃) × ℚ(ζ₃)` carries a nontrivial idempotent, so its
prime spectrum — the base change of the connected `Spec ℚ(ζ₃)` along the
splitting extension `ℚ → ℚ(ζ₃)` — is disconnected.

This is the precise sense in which "a connected component over the base
remains one connected component after an arbitrary splitting extension" is
*not* a theorem, and hence is not the clause that Va3 6.2.3 supplies. -/
theorem not_preconnected_selfBaseChange :
    ¬ PreconnectedSpace (PrimeSpectrum (Cyc ⊗[ℚ] Cyc)) := by
  obtain ⟨e, he, h0, h1⟩ :=
    CyclotomicThreeSplit.exists_nontrivial_idempotent
      (R := Cyc) CyclotomicThreeSplit.zeta3 CyclotomicThreeSplit.zeta3_cyclotomic
  exact not_preconnectedSpace_of_nontrivial_idempotent he h0 h1

/-- The same statement in the form used when reading the contract: the base
change is not connected either. -/
theorem not_connected_selfBaseChange :
    ¬ ConnectedSpace (PrimeSpectrum (Cyc ⊗[ℚ] Cyc)) :=
  fun h => not_preconnected_selfBaseChange h.toPreconnectedSpace

end Va3ComponentSplittingRegression
end VasiuICM
