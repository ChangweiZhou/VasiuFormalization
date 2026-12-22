import RequestProject.Foundations.PolyNormalForm

/-!
# Uniform trisection: normal forms and kernel-checked identities

Iteration 3, track B (`docs/ITERATION_03_LOG.md`).  The trisection of an **arbitrary** point `R`
of a curve `y² + a₁xy + a₃y = x³` with `f³ = a₁³ - 27a₃` and `ω` available is written in the
one-parameter scaled model (`α = a₁/f`, scaling `λ = 3/f`):

* `C : T³ = U³ + 3αUT + (α³ - 1)` (the cube-root curve; `R = (UT, U³)` in scaled coordinates);
* `V³ = -ω L_ω² L_{ω²}` with `L_ζ = T - ζU - αζ²` (the second cube root);
* `P' = (X, Y)` below; every identity is checked by kernel evaluation in the tower
  `ℤ[α] → ω → U → T → V` of `PolyNormalForm` and transported to any commutative ring.
-/

set_option linter.unusedSimpArgs false

namespace VasiuICM
namespace UniformTrisection

open PolyNormalForm

noncomputable section

/-- `ℤ[α]`. -/
def o1 : Ops (List Int) := polyOps intOps
/-- `ℤ[α][ω]/(ω² + ω + 1)`. -/
def o2 : Ops (List (List Int)) := extOps o1 2 [[-1], [-1]]
/-- Polynomials in `U`. -/
def o3 : Ops (List (List (List Int))) := polyOps o2
/-- The relation `T³ = U³ + (α³ - 1) + 3αU T`. -/
def relT : List (List (List (List Int))) := [[[[-1,0,0,1],[]],[[],[]],[[],[]],[[1],[]]],[[[],[]],[[0,3],[]]]]
/-- `… [T]/(T³ - …)`. -/
def o4 : Ops (List (List (List (List Int)))) := extOps o3 3 relT
/-- The relation `V³ = -ω L_ω² L_{ω²}`. -/
def relV : List (List (List (List (List Int)))) := [[[[[0,0,0,1],[1,0,0,-1]],[[0,0,-2],[0,0,-1]],[[0,2],[0,1]],[[-1],[-2]]],[[[0,0,1],[0,0,-1]],[[],[0,-3]],[[-1],[-2]]],[[[0,1],[0,-1]],[[-1],[-2]]]]]
/-- `… [V]/(V³ - …)`. -/
def o5 : Ops (List (List (List (List (List Int))))) := extOps o4 3 relV

variable {S : Type*} [CommRing S]

/-- Evaluations. -/
def ev1 (a : S) : List Int → S := peval Int.cast a
def ev2 (a w : S) : List (List Int) → S := peval (ev1 a) w
def ev3 (a w u : S) : List (List (List Int)) → S := peval (ev2 a w) u
def ev4 (a w u t : S) : List (List (List (List Int))) → S := peval (ev3 a w u) t
def ev5 (a w u t v : S) : List (List (List (List (List Int)))) → S := peval (ev4 a w u t) v

theorem sound1 (a : S) : Sound o1 (ev1 a) := polySound (intSound S) a
theorem sound2 (a : S) {w : S} (hw : w ^ 2 + w + 1 = 0) : Sound o2 (ev2 a w) :=
  extSound (sound1 a) (by simp [ev1, peval]; linear_combination hw)
theorem sound3 (a : S) {w : S} (hw : w ^ 2 + w + 1 = 0) (u : S) : Sound o3 (ev3 a w u) :=
  polySound (sound2 a hw) u
theorem sound4 (a : S) {w : S} (hw : w ^ 2 + w + 1 = 0) (u : S) {t : S}
    (ht : t ^ 3 = u ^ 3 + 3 * a * u * t + (a ^ 3 - 1)) : Sound o4 (ev4 a w u t) :=
  extSound (sound3 a hw u) (by
    simp only [relT, ev3, ev2, ev1, peval, Int.cast_zero, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat]
    linear_combination ht)

theorem sound5 (a : S) {w : S} (hw : w ^ 2 + w + 1 = 0) (u : S) {t : S}
    (ht : t ^ 3 = u ^ 3 + 3 * a * u * t + (a ^ 3 - 1)) {v : S}
    (hv : v ^ 3 = ev4 a w u t (relV.headD [])) : Sound o5 (ev5 a w u t v) :=
  extSound (sound4 a hw u ht) (by simpa [relV, ev5, peval] using! hv)

/-- An `α`-polynomial as a constant of the tower. -/
def k5 (p : List Int) : List (List (List (List (List Int)))) := [[[[p, []]]]]

def sub5 (x y : List (List (List (List (List Int))))) := o5.add x (o5.neg y)

abbrev E5 := List (List (List (List (List Int))))

/-- `X(P')`. -/
def Xp : List (List (List (List (List Int)))) := [[[[[],[]],[[0,-1],[]],[[1],[]]],[[[0,1],[]],[[1],[]]],[[[1],[]]]],[[[[],[]],[[],[-1]]],[[[-1],[-1]]]],[[[[-1,0,0,1],[]],[[0,0,1],[0,0,1]],[[],[0,1]]],[[[],[0,0,1]],[[0,1],[]]],[[[0,-1],[0,-1]]]]]
/-- `Y(P')`. -/
def Yp : List (List (List (List (List Int)))) := [[[[[-1,0,0,1],[]],[[0,0,3],[]],[[0,-3],[]],[[3],[]]],[[[],[]],[[0,3],[]],[[3],[]]],[[[],[]],[[3],[]]]],[[[[],[]],[[],[0,3]],[[-1],[-2]]],[[[],[]],[[-1],[-2]]],[[[-1],[-2]]]],[[[[0,2,0,0,-2],[0,1,0,0,-1]],[[-2,0,0,-1],[-1,0,0,-2]],[[0,0,1],[0,0,-1]]],[[[-1,0,0,1],[1,0,0,-1]],[[0,0,-2],[0,0,-1]]],[[[0,0,1],[0,0,2]]]]]
/-- `X(R) = UT`. -/
def XR : List (List (List (List (List Int)))) := [[[],[[[],[]],[[1],[]]]]]
/-- `Y(R) = U³`. -/
def YR : List (List (List (List (List Int)))) := [[[[[],[]],[[],[]],[[],[]],[[1],[]]]]]
/-- `A₁ = 3α`. -/
def A1 : List (List (List (List (List Int)))) := k5 [0, 3]
/-- `A₃ = α³ - 1`. -/
def A3 : List (List (List (List (List Int)))) := k5 [-1, 0, 0, 1]

theorem check_onCurve :
    o5.isZero (sub5 (o5.add (o5.add (o5.mul Yp Yp) (o5.mul (o5.mul A1 Xp) Yp)) (o5.mul A3 Yp))
      (o5.mul (o5.mul Xp Xp) Xp)) = true := by
  decide +kernel

end

end UniformTrisection
end VasiuICM
