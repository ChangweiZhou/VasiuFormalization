import RequestProject.Foundations.FiniteAdeleLocallyCompact
import RequestProject.Foundations.FiniteAdeleTotallyDisconnected
import RequestProject.Concrete.AdelicLevel

set_option maxHeartbeats 1000000

/-!
# The finite adeles of `ℚ` away from `p` are locally compact, Hausdorff, totally disconnected

Va3 §2.1: `G(𝔸_f^{(p)})` is a locally compact totally disconnected group. These are the three
properties of the coefficient ring `𝔸_f^{(p)}` (`RationalAwayFromPAdeleRing`), proved as for the full
finite adeles (`FiniteAdeleLocallyCompact`, `FiniteAdeleTotallyDisconnected`).
-/

namespace VasiuICM

open IsDedekindDomain

open scoped RestrictedProduct Pointwise

set_option synthInstance.maxHeartbeats 1000000

theorem locallyCompactSpace_rationalAwayFromPAdeleRing (p : ℕ) (hp : p.Prime) :
    LocallyCompactSpace (RationalAwayFromPAdeleRing p hp) := by
  haveI : Fact (∀ v : RationalAwayFromPPlaces p,
      IsOpen (v.1.adicCompletionIntegers ℚ : Set (v.1.adicCompletion ℚ))) :=
    ⟨fun _ ↦ Valued.isOpen_valuationSubring _⟩
  haveI := fun v : RationalAwayFromPPlaces p => locallyCompactSpace_adicCompletion_rat v.1
  haveI := fun v : RationalAwayFromPPlaces p => compactSpace_adicCompletionIntegers_rat v.1
  exact inferInstanceAs (LocallyCompactSpace
    (Πʳ v : RationalAwayFromPPlaces p, [v.1.adicCompletion ℚ, v.1.adicCompletionIntegers ℚ]))

theorem t2Space_rationalAwayFromPAdeleRing (p : ℕ) (hp : p.Prime) :
    T2Space (RationalAwayFromPAdeleRing p hp) :=
  inferInstanceAs <| T2Space <|
    Πʳ v : RationalAwayFromPPlaces p, [v.1.adicCompletion ℚ, v.1.adicCompletionIntegers ℚ]

theorem totallyDisconnectedSpace_rationalAwayFromPAdeleRing (p : ℕ) (hp : p.Prime) :
    TotallyDisconnectedSpace (RationalAwayFromPAdeleRing p hp) := by
  haveI : ∀ v : RationalAwayFromPPlaces p,
      TotallyDisconnectedSpace (HeightOneSpectrum.adicCompletion ℚ v.1) :=
    fun v => totallyDisconnectedSpace_adicCompletion ℤ ℚ v.1
  exact totallyDisconnectedSpace_of_continuous_injective
    (X := Πʳ v : RationalAwayFromPPlaces p, [v.1.adicCompletion ℚ, v.1.adicCompletionIntegers ℚ])
    (Y := ∀ v : RationalAwayFromPPlaces p, HeightOneSpectrum.adicCompletion ℚ v.1)
    (f := DFunLike.coe) RestrictedProduct.continuous_coe DFunLike.coe_injective

end VasiuICM
