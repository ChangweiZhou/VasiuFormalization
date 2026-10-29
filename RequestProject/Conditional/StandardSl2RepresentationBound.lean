import RequestProject.Conditional.IntegralChevalleyRootStrings
import RequestProject.Conditional.PLieRecoverableTorus
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Basic
import Lean.Elab.Tactic.Omega

/-!
# Standard `SL₂` representation bounds in AE.3

This file separates the elementary numerical consequences of Vasiu's invariant
`s(H',M)` from the representation-theoretic construction of the actual
standard subtori.  It proves the finite maximum, the root-string exponent
bound, and the easy-range nondivisibility estimate.
-/

namespace VasiuICM

open scoped BigOperators

universe uI uJ uR uN

/-- **Finite standard-`SL₂` summand dimensions defining `s(H',M)` in the
corrected semisimple case of AE.3.** -/
structure StandardSl2RepresentationBoundData where
  Root : Type uI
  rootFintype : Fintype Root
  rootDecidableEq : DecidableEq Root
  Summand : Root → Type uJ
  summandFintype : ∀ α, Fintype (Summand α)
  summandDecidableEq : ∀ α, DecidableEq (Summand α)
  dimension : ∀ α, Summand α → ℕ

attribute [instance] StandardSl2RepresentationBoundData.rootFintype
attribute [instance] StandardSl2RepresentationBoundData.rootDecidableEq
attribute [instance] StandardSl2RepresentationBoundData.summandFintype
attribute [instance] StandardSl2RepresentationBoundData.summandDecidableEq

namespace StandardSl2RepresentationBoundData

/-- **The source invariant `s(H',M)`: maximum dimension of a standard
`SL₂` indecomposable summand.** -/
noncomputable def s (D : StandardSl2RepresentationBoundData) : ℕ :=
  Finset.univ.sup fun α => Finset.univ.sup (D.dimension α)

/-- **Every standard `SL₂` summand dimension is at most `s(H',M)`.** -/
theorem dimension_le_s (D : StandardSl2RepresentationBoundData)
    (α : D.Root) (j : D.Summand α) : D.dimension α j ≤ D.s := by
  classical
  exact le_trans (Finset.le_sup (s := Finset.univ) (f := D.dimension α)
    (Finset.mem_univ j))
    (Finset.le_sup (s := Finset.univ)
      (f := fun α => Finset.univ.sup (D.dimension α)) (Finset.mem_univ α))

end StandardSl2RepresentationBoundData

/-- **Numerical root-string degree bound in the corrected fourth step of
AE.3.**  A string of dimension at most `s`, with `s ≤ p`, has maximal exponent
`dimension-1 < p`. -/
theorem rootString_degree_lt_prime_of_dimension_le_s
    {dimension s p : ℕ} (hpositive : 0 < dimension)
    (hdim : dimension ≤ s) (hsp : s ≤ p) : dimension - 1 < p := by
  omega

/-- **Prompt-1 coordinate degree theorem instantiated by Vasiu's bound
`p ≥ s(H',M)`.** -/
theorem chevalleyCoordinatePolynomial_degree_lt_of_dimension_le_s
    {R : Type uR} [CommRing R]
    {n : Type uN} [Fintype n] [DecidableEq n]
    {D : IntegralChevalleyRootStringData R n}
    (F : ChevalleyRootHomomorphismFormulaData D)
    {s p : ℕ} (hdim : ∀ σ, D.stringDimension σ ≤ s) (hsp : s ≤ p)
    (i j : n) : (F.chevalleyCoordinatePolynomial i j).degree < p :=
  F.chevalleyCoordinatePolynomial_degree_lt hdim hsp i j

/-- **Easy-range integer estimate for standard one-dimensional subtori in
AE.3.**  A nonzero occurring weight difference whose absolute value is below
`p` cannot be divisible by `p`. -/
theorem standardSubtorus_nondivisible_of_natAbs_lt_p
    {p : ℕ} {z : ℤ} (hz : z ≠ 0) (habs : z.natAbs < p) :
    ¬ (p : ℤ) ∣ z := by
  intro hdvd
  have hnat : p ∣ z.natAbs := by
    obtain ⟨k, rfl⟩ := hdvd
    simp [Int.natAbs_mul]
  have hle : p ≤ z.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hnat
  omega

/-- **The `p > 2s` nondivisibility implication in AE.3.**  Once standard
`SL₂` theory supplies `|m-n| ≤ 2(s-1)`, every nonzero difference is
nondivisible by `p`. -/
theorem standardSubtorus_nondivisible_of_two_mul_s_lt_p
    {p s : ℕ} {m n : ℤ} (hps : 2 * s < p) (hne : m ≠ n)
    (hbound : (m - n).natAbs ≤ 2 * s) : ¬ (p : ℤ) ∣ m - n := by
  apply standardSubtorus_nondivisible_of_natAbs_lt_p
  · exact sub_ne_zero.mpr hne
  · omega

end VasiuICM

#print axioms VasiuICM.StandardSl2RepresentationBoundData.dimension_le_s
#print axioms VasiuICM.rootString_degree_lt_prime_of_dimension_le_s
#print axioms VasiuICM.standardSubtorus_nondivisible_of_two_mul_s_lt_p
