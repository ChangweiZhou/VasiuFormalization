import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.ComputeDegree

/-! A genuine transcendence receiver for a rational coordinate with a monic
cubic relation. No constant-field or degree-of-map assumption is supplied. -/
namespace VasiuICM
open Polynomial
variable {K L : Type*} [Field K] [CommRing L] [IsDomain L] [Algebra K L]

theorem transcendental_of_cubic_coordinate_relation (x t : L) (c₁ c₀ : K)
    (hx : Transcendental K x)
    (hrel : x ^ 3 - t * x ^ 2 + algebraMap K L c₁ * x + algebraMap K L c₀ = 0) :
    Transcendental K t := by
  intro ht
  let S := Subalgebra.algebraicClosure K L
  let tt : S := ⟨t, ht⟩
  letI : Algebra.IsAlgebraic K S := inferInstanceAs
    (Algebra.IsAlgebraic K (Subalgebra.algebraicClosure K L))
  let p : Polynomial S := X ^ 3 - C tt * X ^ 2 + C (algebraMap K S c₁) * X + C (algebraMap K S c₀)
  have hp : p.Monic := by
    dsimp only [p]
    monicity!
  have hi : IsIntegral S x := by
    refine ⟨p, hp, ?_⟩
    simp only [p, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    change x ^ 3 - t * x ^ 2 + algebraMap K L c₁ * x + algebraMap K L c₀ = 0
    exact hrel
  have hax : IsAlgebraic K x := IsIntegral.trans_isAlgebraic (R := K) (S := S) (A := L) hi
  exact hx hax

#print axioms transcendental_of_cubic_coordinate_relation
end VasiuICM
