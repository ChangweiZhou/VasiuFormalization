import Mathlib.RingTheory.Invariant.Profinite

/-!
# Equal invariants give equal orbits on primes (step (3c) towards Va3 3.2.15 / 6.2.3)

Let `K` be a profinite group acting continuously on a (discrete) ring `B` with invariant ring `A`
(`Algebra.IsInvariant A B K`), and let `L` be any group acting on `B` fixing `A` pointwise. Then
every `l ∈ L` moves each prime of `B` inside its `K`-orbit: `l • P = k • P` for some `k ∈ K`.

Applied with `K = φ(K₁)` and `L` the stabiliser of `U` in `K₂'`, when the two invariant rings
agree (from the generic isomorphism and normality), it shows that `L` and `K₁` have the same orbits
on the points of `U`.
-/

open scoped Pointwise

namespace VasiuICM.InvariantsOrbit

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  {K : Type*} [Group K] [MulSemiringAction K B] [SMulCommClass K A B]
  [TopologicalSpace K] [CompactSpace K] [TotallyDisconnectedSpace K] [IsTopologicalGroup K]
  [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul K B] [Algebra.IsInvariant A B K]
  {L : Type*} [Group L] [MulSemiringAction L B] [SMulCommClass L A B]

include A K in
theorem exists_smul_eq (l : L) (P : Ideal B) [P.IsPrime] : ∃ k : K, l • P = k • P := by
  have h : P.under A = (l • P).under A := (Ideal.under_smul A P l).symm
  exact Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (G := K) P (l • P) h

end VasiuICM.InvariantsOrbit
