import RequestProject.Foundations.PolyNormalForm

/-!
# Multiplication by three on `y² + a₁xy + a₃y = x³`: kernel-checked identities

Iteration 3, track B (`docs/ITERATION_03_LOG.md`).  For the curve `y² + a₁xy + a₃y = x³` over a
field and a nonsingular point `(x, y) = (X/λ², Y/λ³)` (`A₁ = λa₁`, `A₃ = λ³a₃`) with
`D = 2Y + A₁X + A₃ ≠ 0` and `ψ₃(X) ≠ 0`,

`3 • (X/λ², Y/λ³) = (N(X)/(λ² ψ₃(X)²), Ω(X, Y)/(λ³ ψ₃(X)³))`
(`TripleFormula.three_nsmul_scaled`, in `Foundations/TripleFormula.lean`),

where `ψ₃`, `N` are the classical division polynomials and `Ω` the matching `y`-numerator.  The
three polynomial identities behind it (`x(2P) - x = -ψ₃/D²` and the two chord identities) are
checked once by kernel evaluation in `ℤ[a₃][a₁][x][y]/(y² + a₁xy + a₃y - x³)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace VasiuICM
namespace TripleFormula

open PolyNormalForm

noncomputable section

/-- `ℤ[a₃]`, `ℤ[a₃][a₁]`, `ℤ[a₃][a₁][x]`. -/
def o1 : Ops (List Int) := polyOps intOps
def o2 : Ops (List (List Int)) := polyOps o1
def o3 : Ops (List (List (List Int))) := polyOps o2
/-- `y² = x³ - (a₁x + a₃) y`. -/
def relY : List (List (List (List Int))) := [[[], [], [], [[1]]], [[[0, -1]], [[], [-1]]]]
def o4 : Ops (List (List (List (List Int)))) := extOps o3 2 relY

abbrev E4 := List (List (List (List Int)))

def cX : E4 := [[[], [[1]]]]
def cY : E4 := [[], [[[1]]]]
def cA1 : E4 := [[[[], [1]]]]
def cA3 : E4 := [[[[0, 1]]]]
def cn (n : Int) : E4 := [[[[n]]]]
/-- `ψ₃`. -/
def PSI3 : E4 := [[[],[[0,0,3]],[[],[0,3]],[[],[],[1]],[[3]]]]
/-- `N = xψ₃² - ψ₂²χ₄`. -/
def NPOLY : E4 := [[[[0,0,0,0,0,0,1]],[[],[0,0,0,0,0,3]],[[],[],[0,0,0,0,3]],[[0,0,0,0,3],[],[],[0,0,0,1]],[[],[0,0,0,-3]],[[],[],[0,0,-6]],[[0,0,-24],[],[],[0,-1]],[[],[0,-6]],[],[[1]]]]
/-- `Ω`, the numerator of `y(3P)`. -/
def OMEGA : E4 := [[[[0,0,0,0,0,0,0,0,0,-1]],[[],[0,0,0,0,0,0,0,0,-6]],[[],[],[0,0,0,0,0,0,0,-15]],[[0,0,0,0,0,0,0,-16],[],[],[0,0,0,0,0,0,-20]],[[],[0,0,0,0,0,0,-64],[],[],[0,0,0,0,0,-15]],[[],[],[0,0,0,0,0,-93],[],[],[0,0,0,0,-6]],[[0,0,0,0,0,-96],[],[],[0,0,0,0,-59],[],[],[0,0,0,-1]],[[],[0,0,0,0,-138],[],[],[0,0,0,-14]],[[],[],[0,0,0,-51]],[[0,0,0,-13],[],[],[0,0,3]],[[],[0,0,27]],[],[[0,-13]],[[],[-1]]],[[[0,0,0,0,0,0,0,0,-2]],[[],[0,0,0,0,0,0,0,-7]],[[],[],[0,0,0,0,0,0,-11]],[[0,0,0,0,0,0,-5],[],[],[0,0,0,0,0,-10]],[[],[0,0,0,0,0,-30],[],[],[0,0,0,0,-5]],[[],[],[0,0,0,0,-39],[],[],[0,0,0,-1]],[[0,0,0,0,-111],[],[],[0,0,0,-13]],[[],[0,0,0,-66]],[],[[0,0,55]],[[],[0,11]],[[],[],[1]],[[1]]]]

local infixl:65 " +' " => o4.add
local infixl:70 " *' " => o4.mul
local prefix:max "-'" => o4.neg

def gD : E4 := cn 2 *' cY +' cA1 *' cX +' cA3
def gM1 : E4 := cn 3 *' cX *' cX +' -'(cA1 *' cY)
def gX2 : E4 := gM1 *' gM1 +' cA1 *' gM1 *' gD +' -'(cn 2 *' cX *' gD *' gD)
def gY2 : E4 := gM1 *' PSI3 +' -'(cY *' gD *' gD *' gD) +' -'(cA1 *' gX2 *' gD) +'
  -'(cA3 *' gD *' gD *' gD)
def gMn : E4 := -'(gY2 +' -'(cY *' gD *' gD *' gD))

theorem check_G1 : o4.isZero (gX2 +' -'(cX *' gD *' gD) +' PSI3) = true := by decide +kernel

theorem check_G2 : o4.isZero (gMn *' gMn +' cA1 *' gMn *' gD *' PSI3 +'
    -'((gX2 +' cX *' gD *' gD) *' PSI3 *' PSI3) +' -'(NPOLY *' gD *' gD)) = true := by
  decide +kernel

theorem check_G3 : o4.isZero (-'(gMn *' (NPOLY *' gD *' gD +' -'(gX2 *' PSI3 *' PSI3))) +'
    -'(gY2 *' PSI3 *' PSI3 *' PSI3) +' -'(cA1 *' NPOLY *' gD *' gD *' gD *' PSI3) +'
    -'(cA3 *' gD *' gD *' gD *' PSI3 *' PSI3 *' PSI3) +' -'(OMEGA *' gD *' gD *' gD)) = true := by
  decide +kernel

/-! ## Evaluation -/

section Eval

variable {S : Type*} [CommRing S]

def ev1 (a3 : S) : List Int → S := peval Int.cast a3
def ev2 (a3 a1 : S) : List (List Int) → S := peval (ev1 a3) a1
def ev3 (a3 a1 x : S) : List (List (List Int)) → S := peval (ev2 a3 a1) x
def ev4 (a3 a1 x y : S) : E4 → S := peval (ev3 a3 a1 x) y

theorem sound4 (a3 a1 x : S) {y : S} (hy : y ^ 2 + a1 * x * y + a3 * y = x ^ 3) :
    Sound o4 (ev4 a3 a1 x y) :=
  extSound (polySound (polySound (polySound (intSound S) a3) a1) x) (by
    simp only [relY, ev3, ev2, ev1, peval, Int.cast_zero, Int.cast_one, Int.cast_neg]
    linear_combination hy)

/-- The `3`-division polynomial `ψ₃(x) = 3x⁴ + b₂x³ + 3b₄x² + 3b₆x` (`b₂ = a₁²`, `b₄ = a₁a₃`,
`b₆ = a₃²`). -/
def psi3 (a1 a3 x : S) : S := 3 * x ^ 4 + a1 ^ 2 * x ^ 3 + 3 * a1 * a3 * x ^ 2 + 3 * a3 ^ 2 * x
/-- `N(x) = xψ₃² - ψ₂²χ₄`, the numerator of `x(3P)`. -/
def npoly (a1 a3 x : S) : S :=
  x * psi3 a1 a3 x ^ 2 - (4 * x ^ 3 + a1 ^ 2 * x ^ 2 + 2 * a1 * a3 * x + a3 ^ 2) *
    (2 * x ^ 6 + a1 ^ 2 * x ^ 5 + 5 * a1 * a3 * x ^ 4 + 10 * a3 ^ 2 * x ^ 3 - a1 * a3 ^ 3 * x -
      a3 ^ 4)
/-- `Ω(x, y)`, the numerator of `y(3P)`. -/
def omegaPoly (a1 a3 x y : S) : S := ev4 a3 a1 x y OMEGA

theorem ev4_OMEGA (a1 a3 x y : S) : ev4 a3 a1 x y OMEGA = omegaPoly a1 a3 x y := rfl
theorem ev4_PSI3 (a1 a3 x y : S) : ev4 a3 a1 x y PSI3 = psi3 a1 a3 x := by
  simp [ev4, ev3, ev2, ev1, psi3, PSI3, peval]; ring
theorem ev4_NPOLY (a1 a3 x y : S) : ev4 a3 a1 x y NPOLY = npoly a1 a3 x := by
  simp [ev4, ev3, ev2, ev1, npoly, psi3, NPOLY, peval]; ring

variable {a1 a3 x y : S} (hy : y ^ 2 + a1 * x * y + a3 * y = x ^ 3)
include hy

theorem ev_atoms : ev4 a3 a1 x y cX = x ∧ ev4 a3 a1 x y cY = y ∧ ev4 a3 a1 x y cA1 = a1 ∧
    ev4 a3 a1 x y cA3 = a3 ∧ ∀ n : Int, ev4 a3 a1 x y (cn n) = n := by
  refine ⟨?_, ?_, ?_, ?_, fun n => ?_⟩ <;> simp [ev4, ev3, ev2, ev1, peval, cX, cY, cA1, cA3, cn]

theorem G1 : let d := 2 * y + a1 * x + a3
    let M1 := 3 * x * x - a1 * y
    let X2 := M1 * M1 + a1 * M1 * d - 2 * x * d * d
    X2 - x * d * d + psi3 a1 a3 x = 0 := by
  have s := sound4 a3 a1 x hy
  have h := s.isZero _ check_G1
  obtain ⟨hx, hyy, ha1, ha3, hn⟩ := ev_atoms hy
  simp only [gX2, gM1, gD, s.add, s.mul, s.neg, hx, hyy, ha1, ha3, hn, ev4_PSI3] at h
  intro d M1 X2
  push_cast at h
  linear_combination h

theorem G2 : let d := 2 * y + a1 * x + a3
    let M1 := 3 * x * x - a1 * y
    let X2 := M1 * M1 + a1 * M1 * d - 2 * x * d * d
    let Y2 := M1 * psi3 a1 a3 x - y * d * d * d - a1 * X2 * d - a3 * d * d * d
    let Mn := -(Y2 - y * d * d * d)
    Mn * Mn + a1 * Mn * d * psi3 a1 a3 x - (X2 + x * d * d) * psi3 a1 a3 x * psi3 a1 a3 x -
      npoly a1 a3 x * d * d = 0 := by
  have s := sound4 a3 a1 x hy
  have h := s.isZero _ check_G2
  obtain ⟨hx, hyy, ha1, ha3, hn⟩ := ev_atoms hy
  simp only [gMn, gY2, gX2, gM1, gD, s.add, s.mul, s.neg, hx, hyy, ha1, ha3, hn, ev4_PSI3,
    ev4_NPOLY] at h
  intro d M1 X2 Y2 Mn
  push_cast at h
  linear_combination h

theorem G3 : let d := 2 * y + a1 * x + a3
    let M1 := 3 * x * x - a1 * y
    let X2 := M1 * M1 + a1 * M1 * d - 2 * x * d * d
    let Y2 := M1 * psi3 a1 a3 x - y * d * d * d - a1 * X2 * d - a3 * d * d * d
    let Mn := -(Y2 - y * d * d * d)
    Mn * (npoly a1 a3 x * d * d - X2 * psi3 a1 a3 x * psi3 a1 a3 x) +
      Y2 * psi3 a1 a3 x ^ 3 + a1 * npoly a1 a3 x * d ^ 3 * psi3 a1 a3 x +
      a3 * d ^ 3 * psi3 a1 a3 x ^ 3 + omegaPoly a1 a3 x y * d ^ 3 = 0 := by
  have s := sound4 a3 a1 x hy
  have h := s.isZero _ check_G3
  obtain ⟨hx, hyy, ha1, ha3, hn⟩ := ev_atoms hy
  simp only [gMn, gY2, gX2, gM1, gD, s.add, s.mul, s.neg, hx, hyy, ha1, ha3, hn, ev4_PSI3,
    ev4_NPOLY, ev4_OMEGA] at h
  intro d M1 X2 Y2 Mn
  push_cast at h
  linear_combination (-1 : S) * h

end Eval

end

end TripleFormula
end VasiuICM
