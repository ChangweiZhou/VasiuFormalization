import Mathlib.Algebra.MvPolynomial.CommRing
import RequestProject.Foundations.TripleFormulaChecks
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Fin.VecNotation

/-! # Degree-nine homogeneous coordinates for tripling

The affine numerators are reduced using the monic equation in `x`, then
homogenized to degree nine. In particular the coordinates are defined at the
point at infinity. All identities below hold over an arbitrary commutative ring.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic.Tripling

open MvPolynomial PolyNormalForm TripleFormula

universe u
variable {A : Type u} [CommRing A]

/-- The degree-nine X coordinate, evaluated in a commutative ring. -/
def hx (a1 a3 x y z : A) : A :=
    ((12 * a1) * (x ^ 2 * y ^ 7 * z ^ 0)) +
    (((21 * (a1 ^ 4)) + (21 * a1 * a3)) * (x ^ 2 * y ^ 6 * z ^ 1)) +
    (((a1 ^ 7) + (-216 * a1 * (a3 ^ 2)) + (-60 * a3 * (a1 ^ 4))) * (x ^ 2 * y ^ 5 * z ^ 2)) +
    (((-546 * a1 * (a3 ^ 3)) + (-366 * (a1 ^ 4) * (a3 ^ 2)) + (-12 * a3 * (a1 ^ 7))) * (x ^ 2 * y ^ 4 * z ^ 3)) +
    (((-546 * a1 * (a3 ^ 4)) + (-366 * (a1 ^ 4) * (a3 ^ 3)) + (-12 * (a1 ^ 7) * (a3 ^ 2))) * (x ^ 2 * y ^ 3 * z ^ 4)) +
    ((((a1 ^ 7) * (a3 ^ 3)) + (-216 * a1 * (a3 ^ 5)) + (-60 * (a1 ^ 4) * (a3 ^ 4))) * (x ^ 2 * y ^ 2 * z ^ 5)) +
    (((21 * a1 * (a3 ^ 6)) + (21 * (a1 ^ 4) * (a3 ^ 5))) * (x ^ 2 * y ^ 1 * z ^ 6)) +
    ((12 * a1 * (a3 ^ 7)) * (x ^ 2 * y ^ 0 * z ^ 7)) +
    (3 * (x ^ 1 * y ^ 8 * z ^ 0)) +
    (((12 * a3) + (34 * (a1 ^ 3))) * (x ^ 1 * y ^ 7 * z ^ 1)) +
    (((-51 * (a3 ^ 2)) + (8 * (a1 ^ 6)) + (-27 * a3 * (a1 ^ 3))) * (x ^ 1 * y ^ 6 * z ^ 2)) +
    (((-195 * (a3 ^ 3)) + (-621 * (a1 ^ 3) * (a3 ^ 2)) + (-49 * a3 * (a1 ^ 6))) * (x ^ 1 * y ^ 5 * z ^ 3)) +
    (((-267 * (a3 ^ 4)) + (-1 * a3 * (a1 ^ 9)) + (-1067 * (a1 ^ 3) * (a3 ^ 3)) + (-129 * (a1 ^ 6) * (a3 ^ 2))) * (x ^ 1 * y ^ 4 * z ^ 4)) +
    (((-195 * (a3 ^ 5)) + (-621 * (a1 ^ 3) * (a3 ^ 4)) + (-49 * (a1 ^ 6) * (a3 ^ 3))) * (x ^ 1 * y ^ 3 * z ^ 5)) +
    (((-51 * (a3 ^ 6)) + (-27 * (a1 ^ 3) * (a3 ^ 5)) + (8 * (a1 ^ 6) * (a3 ^ 4))) * (x ^ 1 * y ^ 2 * z ^ 6)) +
    (((12 * (a3 ^ 7)) + (34 * (a1 ^ 3) * (a3 ^ 6))) * (x ^ 1 * y ^ 1 * z ^ 7)) +
    ((3 * (a3 ^ 8)) * (x ^ 1 * y ^ 0 * z ^ 8)) +
    ((19 * (a1 ^ 2)) * (x ^ 0 * y ^ 8 * z ^ 1)) +
    (((7 * (a1 ^ 5)) + (13 * a3 * (a1 ^ 2))) * (x ^ 0 * y ^ 7 * z ^ 2)) +
    (((-342 * (a1 ^ 2) * (a3 ^ 2)) + (-32 * a3 * (a1 ^ 5))) * (x ^ 0 * y ^ 6 * z ^ 3)) +
    (((-1 * a3 * (a1 ^ 8)) + (-905 * (a1 ^ 2) * (a3 ^ 3)) + (-146 * (a1 ^ 5) * (a3 ^ 2))) * (x ^ 0 * y ^ 5 * z ^ 4)) +
    (((-1 * (a1 ^ 8) * (a3 ^ 2)) + (-905 * (a1 ^ 2) * (a3 ^ 4)) + (-146 * (a1 ^ 5) * (a3 ^ 3))) * (x ^ 0 * y ^ 4 * z ^ 5)) +
    (((-342 * (a1 ^ 2) * (a3 ^ 5)) + (-32 * (a1 ^ 5) * (a3 ^ 4))) * (x ^ 0 * y ^ 3 * z ^ 6)) +
    (((7 * (a1 ^ 5) * (a3 ^ 5)) + (13 * (a1 ^ 2) * (a3 ^ 6))) * (x ^ 0 * y ^ 2 * z ^ 7)) +
    ((19 * (a1 ^ 2) * (a3 ^ 7)) * (x ^ 0 * y ^ 1 * z ^ 8))

/-- The degree-nine Y coordinate, evaluated in a commutative ring. -/
def hy (a1 a3 x y z : A) : A :=
    ((3 * (a1 ^ 2)) * (x ^ 2 * y ^ 7 * z ^ 0)) +
    ((-42 * a3 * (a1 ^ 2)) * (x ^ 2 * y ^ 6 * z ^ 1)) +
    (((-3 * a3 * (a1 ^ 5)) + (153 * (a1 ^ 2) * (a3 ^ 2))) * (x ^ 2 * y ^ 5 * z ^ 2)) +
    (((36 * (a1 ^ 5) * (a3 ^ 2)) + (57 * (a1 ^ 2) * (a3 ^ 3))) * (x ^ 2 * y ^ 4 * z ^ 3)) +
    (((-618 * (a1 ^ 2) * (a3 ^ 4)) + (-84 * (a1 ^ 5) * (a3 ^ 3))) * (x ^ 2 * y ^ 3 * z ^ 4)) +
    (((-1 * (a1 ^ 8) * (a3 ^ 3)) + (-585 * (a1 ^ 2) * (a3 ^ 5)) + (-99 * (a1 ^ 5) * (a3 ^ 4))) * (x ^ 2 * y ^ 2 * z ^ 5)) +
    (((-168 * (a1 ^ 2) * (a3 ^ 6)) + (-21 * (a1 ^ 5) * (a3 ^ 5))) * (x ^ 2 * y ^ 1 * z ^ 6)) +
    ((-15 * (a1 ^ 2) * (a3 ^ 7)) * (x ^ 2 * y ^ 0 * z ^ 7)) +
    ((3 * a1) * (x ^ 1 * y ^ 8 * z ^ 0)) +
    (((a1 ^ 4) + (-33 * a1 * a3)) * (x ^ 1 * y ^ 7 * z ^ 1)) +
    (((-24 * a3 * (a1 ^ 4)) + (75 * a1 * (a3 ^ 2))) * (x ^ 1 * y ^ 6 * z ^ 2)) +
    (((147 * (a1 ^ 4) * (a3 ^ 2)) + (183 * a1 * (a3 ^ 3))) * (x ^ 1 * y ^ 5 * z ^ 3)) +
    (((-366 * a1 * (a3 ^ 4)) + (-146 * (a1 ^ 4) * (a3 ^ 3)) + (3 * (a1 ^ 7) * (a3 ^ 2))) * (x ^ 1 * y ^ 4 * z ^ 4)) +
    (((-798 * a1 * (a3 ^ 5)) + (-498 * (a1 ^ 4) * (a3 ^ 4)) + (-17 * (a1 ^ 7) * (a3 ^ 3))) * (x ^ 1 * y ^ 3 * z ^ 5)) +
    (((-429 * a1 * (a3 ^ 6)) + (-255 * (a1 ^ 4) * (a3 ^ 5)) + (-8 * (a1 ^ 7) * (a3 ^ 4))) * (x ^ 1 * y ^ 2 * z ^ 6)) +
    (((-87 * a1 * (a3 ^ 7)) + (-35 * (a1 ^ 4) * (a3 ^ 6))) * (x ^ 1 * y ^ 1 * z ^ 7)) +
    ((-6 * a1 * (a3 ^ 8)) * (x ^ 1 * y ^ 0 * z ^ 8)) +
    (1 * (x ^ 0 * y ^ 9 * z ^ 0)) +
    (((a1 ^ 3) + (-9 * a3)) * (x ^ 0 * y ^ 8 * z ^ 1)) +
    (((9 * (a3 ^ 2)) + (-20 * a3 * (a1 ^ 3))) * (x ^ 0 * y ^ 7 * z ^ 2)) +
    (((78 * (a3 ^ 3)) + (96 * (a1 ^ 3) * (a3 ^ 2))) * (x ^ 0 * y ^ 6 * z ^ 3)) +
    (((-36 * (a3 ^ 4)) + (3 * (a1 ^ 6) * (a3 ^ 2)) + (10 * (a1 ^ 3) * (a3 ^ 3))) * (x ^ 0 * y ^ 5 * z ^ 4)) +
    (((-315 * (a3 ^ 5)) + (-455 * (a1 ^ 3) * (a3 ^ 4)) + (-13 * (a1 ^ 6) * (a3 ^ 3))) * (x ^ 0 * y ^ 4 * z ^ 5)) +
    (((-321 * (a3 ^ 6)) + (-510 * (a1 ^ 3) * (a3 ^ 5)) + (-23 * (a1 ^ 6) * (a3 ^ 4))) * (x ^ 0 * y ^ 3 * z ^ 6)) +
    (((-117 * (a3 ^ 7)) + (-182 * (a1 ^ 3) * (a3 ^ 6)) + (-7 * (a1 ^ 6) * (a3 ^ 5))) * (x ^ 0 * y ^ 2 * z ^ 7)) +
    (((-18 * (a3 ^ 8)) + (-20 * (a1 ^ 3) * (a3 ^ 7))) * (x ^ 0 * y ^ 1 * z ^ 8)) +
    ((-1 * (a3 ^ 9)) * (x ^ 0 * y ^ 0 * z ^ 9))

/-- The degree-nine Z coordinate, evaluated in a commutative ring. -/
def hz (a1 a3 x y z : A) : A :=
    ((189 * (a1 ^ 2)) * (x ^ 2 * y ^ 6 * z ^ 1)) +
    (((162 * (a1 ^ 5)) + (648 * a3 * (a1 ^ 2))) * (x ^ 2 * y ^ 5 * z ^ 2)) +
    (((12 * (a1 ^ 8)) + (414 * a3 * (a1 ^ 5)) + (1107 * (a1 ^ 2) * (a3 ^ 2))) * (x ^ 2 * y ^ 4 * z ^ 3)) +
    (((12 * a3 * (a1 ^ 8)) + (414 * (a1 ^ 5) * (a3 ^ 2)) + (1107 * (a1 ^ 2) * (a3 ^ 3))) * (x ^ 2 * y ^ 3 * z ^ 4)) +
    (((162 * (a1 ^ 5) * (a3 ^ 3)) + (648 * (a1 ^ 2) * (a3 ^ 4))) * (x ^ 2 * y ^ 2 * z ^ 5)) +
    ((189 * (a1 ^ 2) * (a3 ^ 5)) * (x ^ 2 * y ^ 1 * z ^ 6)) +
    ((108 * a1) * (x ^ 1 * y ^ 7 * z ^ 1)) +
    (((306 * (a1 ^ 4)) + (405 * a1 * a3)) * (x ^ 1 * y ^ 6 * z ^ 2)) +
    (((66 * (a1 ^ 7)) + (810 * a1 * (a3 ^ 2)) + (972 * a3 * (a1 ^ 4))) * (x ^ 1 * y ^ 5 * z ^ 3)) +
    (((a1 ^ 10) + (123 * a3 * (a1 ^ 7)) + (999 * a1 * (a3 ^ 3)) + (1359 * (a1 ^ 4) * (a3 ^ 2))) * (x ^ 1 * y ^ 4 * z ^ 4)) +
    (((66 * (a1 ^ 7) * (a3 ^ 2)) + (810 * a1 * (a3 ^ 4)) + (972 * (a1 ^ 4) * (a3 ^ 3))) * (x ^ 1 * y ^ 3 * z ^ 5)) +
    (((306 * (a1 ^ 4) * (a3 ^ 4)) + (405 * a1 * (a3 ^ 5))) * (x ^ 1 * y ^ 2 * z ^ 6)) +
    ((108 * a1 * (a3 ^ 6)) * (x ^ 1 * y ^ 1 * z ^ 7)) +
    (27 * (x ^ 0 * y ^ 8 * z ^ 1)) +
    (((108 * a3) + (189 * (a1 ^ 3))) * (x ^ 0 * y ^ 7 * z ^ 2)) +
    (((55 * (a1 ^ 6)) + (243 * (a3 ^ 2)) + (756 * a3 * (a1 ^ 3))) * (x ^ 0 * y ^ 6 * z ^ 3)) +
    (((a1 ^ 9) + (351 * (a3 ^ 3)) + (156 * a3 * (a1 ^ 6)) + (1350 * (a1 ^ 3) * (a3 ^ 2))) * (x ^ 0 * y ^ 5 * z ^ 4)) +
    (((351 * (a3 ^ 4)) + (a3 * (a1 ^ 9)) + (156 * (a1 ^ 6) * (a3 ^ 2)) + (1350 * (a1 ^ 3) * (a3 ^ 3))) * (x ^ 0 * y ^ 4 * z ^ 5)) +
    (((243 * (a3 ^ 5)) + (55 * (a1 ^ 6) * (a3 ^ 3)) + (756 * (a1 ^ 3) * (a3 ^ 4))) * (x ^ 0 * y ^ 3 * z ^ 6)) +
    (((108 * (a3 ^ 6)) + (189 * (a1 ^ 3) * (a3 ^ 5))) * (x ^ 0 * y ^ 2 * z ^ 7)) +
    ((27 * (a3 ^ 7)) * (x ^ 0 * y ^ 1 * z ^ 8))

private def polyTerm (r : A) (i j k : ℕ) : MvPolynomial (Fin 3) A :=
  C r * (X 0 ^ i * X 1 ^ j * X 2 ^ k)

/-- The actual homogeneous coordinate polynomial. -/
def HX (a1 a3 : A) : MvPolynomial (Fin 3) A :=
    polyTerm (12 * a1) 2 7 0 +
    polyTerm ((21 * (a1 ^ 4)) + (21 * a1 * a3)) 2 6 1 +
    polyTerm ((a1 ^ 7) + ((-216) * a1 * (a3 ^ 2)) + ((-60) * a3 * (a1 ^ 4))) 2 5 2 +
    polyTerm (((-546) * a1 * (a3 ^ 3)) + ((-366) * (a1 ^ 4) * (a3 ^ 2)) + ((-12) * a3 * (a1 ^ 7))) 2 4 3 +
    polyTerm (((-546) * a1 * (a3 ^ 4)) + ((-366) * (a1 ^ 4) * (a3 ^ 3)) + ((-12) * (a1 ^ 7) * (a3 ^ 2))) 2 3 4 +
    polyTerm (((a1 ^ 7) * (a3 ^ 3)) + ((-216) * a1 * (a3 ^ 5)) + ((-60) * (a1 ^ 4) * (a3 ^ 4))) 2 2 5 +
    polyTerm ((21 * a1 * (a3 ^ 6)) + (21 * (a1 ^ 4) * (a3 ^ 5))) 2 1 6 +
    polyTerm (12 * a1 * (a3 ^ 7)) 2 0 7 +
    polyTerm 3 1 8 0 +
    polyTerm ((12 * a3) + (34 * (a1 ^ 3))) 1 7 1 +
    polyTerm (((-51) * (a3 ^ 2)) + (8 * (a1 ^ 6)) + ((-27) * a3 * (a1 ^ 3))) 1 6 2 +
    polyTerm (((-195) * (a3 ^ 3)) + ((-621) * (a1 ^ 3) * (a3 ^ 2)) + ((-49) * a3 * (a1 ^ 6))) 1 5 3 +
    polyTerm (((-267) * (a3 ^ 4)) + ((-1) * a3 * (a1 ^ 9)) + ((-1067) * (a1 ^ 3) * (a3 ^ 3)) + ((-129) * (a1 ^ 6) * (a3 ^ 2))) 1 4 4 +
    polyTerm (((-195) * (a3 ^ 5)) + ((-621) * (a1 ^ 3) * (a3 ^ 4)) + ((-49) * (a1 ^ 6) * (a3 ^ 3))) 1 3 5 +
    polyTerm (((-51) * (a3 ^ 6)) + ((-27) * (a1 ^ 3) * (a3 ^ 5)) + (8 * (a1 ^ 6) * (a3 ^ 4))) 1 2 6 +
    polyTerm ((12 * (a3 ^ 7)) + (34 * (a1 ^ 3) * (a3 ^ 6))) 1 1 7 +
    polyTerm (3 * (a3 ^ 8)) 1 0 8 +
    polyTerm (19 * (a1 ^ 2)) 0 8 1 +
    polyTerm ((7 * (a1 ^ 5)) + (13 * a3 * (a1 ^ 2))) 0 7 2 +
    polyTerm (((-342) * (a1 ^ 2) * (a3 ^ 2)) + ((-32) * a3 * (a1 ^ 5))) 0 6 3 +
    polyTerm (((-1) * a3 * (a1 ^ 8)) + ((-905) * (a1 ^ 2) * (a3 ^ 3)) + ((-146) * (a1 ^ 5) * (a3 ^ 2))) 0 5 4 +
    polyTerm (((-1) * (a1 ^ 8) * (a3 ^ 2)) + ((-905) * (a1 ^ 2) * (a3 ^ 4)) + ((-146) * (a1 ^ 5) * (a3 ^ 3))) 0 4 5 +
    polyTerm (((-342) * (a1 ^ 2) * (a3 ^ 5)) + ((-32) * (a1 ^ 5) * (a3 ^ 4))) 0 3 6 +
    polyTerm ((7 * (a1 ^ 5) * (a3 ^ 5)) + (13 * (a1 ^ 2) * (a3 ^ 6))) 0 2 7 +
    polyTerm (19 * (a1 ^ 2) * (a3 ^ 7)) 0 1 8

/-- The actual homogeneous coordinate polynomial. -/
def HY (a1 a3 : A) : MvPolynomial (Fin 3) A :=
    polyTerm (3 * (a1 ^ 2)) 2 7 0 +
    polyTerm ((-42) * a3 * (a1 ^ 2)) 2 6 1 +
    polyTerm (((-3) * a3 * (a1 ^ 5)) + (153 * (a1 ^ 2) * (a3 ^ 2))) 2 5 2 +
    polyTerm ((36 * (a1 ^ 5) * (a3 ^ 2)) + (57 * (a1 ^ 2) * (a3 ^ 3))) 2 4 3 +
    polyTerm (((-618) * (a1 ^ 2) * (a3 ^ 4)) + ((-84) * (a1 ^ 5) * (a3 ^ 3))) 2 3 4 +
    polyTerm (((-1) * (a1 ^ 8) * (a3 ^ 3)) + ((-585) * (a1 ^ 2) * (a3 ^ 5)) + ((-99) * (a1 ^ 5) * (a3 ^ 4))) 2 2 5 +
    polyTerm (((-168) * (a1 ^ 2) * (a3 ^ 6)) + ((-21) * (a1 ^ 5) * (a3 ^ 5))) 2 1 6 +
    polyTerm ((-15) * (a1 ^ 2) * (a3 ^ 7)) 2 0 7 +
    polyTerm (3 * a1) 1 8 0 +
    polyTerm ((a1 ^ 4) + ((-33) * a1 * a3)) 1 7 1 +
    polyTerm (((-24) * a3 * (a1 ^ 4)) + (75 * a1 * (a3 ^ 2))) 1 6 2 +
    polyTerm ((147 * (a1 ^ 4) * (a3 ^ 2)) + (183 * a1 * (a3 ^ 3))) 1 5 3 +
    polyTerm (((-366) * a1 * (a3 ^ 4)) + ((-146) * (a1 ^ 4) * (a3 ^ 3)) + (3 * (a1 ^ 7) * (a3 ^ 2))) 1 4 4 +
    polyTerm (((-798) * a1 * (a3 ^ 5)) + ((-498) * (a1 ^ 4) * (a3 ^ 4)) + ((-17) * (a1 ^ 7) * (a3 ^ 3))) 1 3 5 +
    polyTerm (((-429) * a1 * (a3 ^ 6)) + ((-255) * (a1 ^ 4) * (a3 ^ 5)) + ((-8) * (a1 ^ 7) * (a3 ^ 4))) 1 2 6 +
    polyTerm (((-87) * a1 * (a3 ^ 7)) + ((-35) * (a1 ^ 4) * (a3 ^ 6))) 1 1 7 +
    polyTerm ((-6) * a1 * (a3 ^ 8)) 1 0 8 +
    polyTerm 1 0 9 0 +
    polyTerm ((a1 ^ 3) + ((-9) * a3)) 0 8 1 +
    polyTerm ((9 * (a3 ^ 2)) + ((-20) * a3 * (a1 ^ 3))) 0 7 2 +
    polyTerm ((78 * (a3 ^ 3)) + (96 * (a1 ^ 3) * (a3 ^ 2))) 0 6 3 +
    polyTerm (((-36) * (a3 ^ 4)) + (3 * (a1 ^ 6) * (a3 ^ 2)) + (10 * (a1 ^ 3) * (a3 ^ 3))) 0 5 4 +
    polyTerm (((-315) * (a3 ^ 5)) + ((-455) * (a1 ^ 3) * (a3 ^ 4)) + ((-13) * (a1 ^ 6) * (a3 ^ 3))) 0 4 5 +
    polyTerm (((-321) * (a3 ^ 6)) + ((-510) * (a1 ^ 3) * (a3 ^ 5)) + ((-23) * (a1 ^ 6) * (a3 ^ 4))) 0 3 6 +
    polyTerm (((-117) * (a3 ^ 7)) + ((-182) * (a1 ^ 3) * (a3 ^ 6)) + ((-7) * (a1 ^ 6) * (a3 ^ 5))) 0 2 7 +
    polyTerm (((-18) * (a3 ^ 8)) + ((-20) * (a1 ^ 3) * (a3 ^ 7))) 0 1 8 +
    polyTerm ((-1) * (a3 ^ 9)) 0 0 9

/-- The actual homogeneous coordinate polynomial. -/
def HZ (a1 a3 : A) : MvPolynomial (Fin 3) A :=
    polyTerm (189 * (a1 ^ 2)) 2 6 1 +
    polyTerm ((162 * (a1 ^ 5)) + (648 * a3 * (a1 ^ 2))) 2 5 2 +
    polyTerm ((12 * (a1 ^ 8)) + (414 * a3 * (a1 ^ 5)) + (1107 * (a1 ^ 2) * (a3 ^ 2))) 2 4 3 +
    polyTerm ((12 * a3 * (a1 ^ 8)) + (414 * (a1 ^ 5) * (a3 ^ 2)) + (1107 * (a1 ^ 2) * (a3 ^ 3))) 2 3 4 +
    polyTerm ((162 * (a1 ^ 5) * (a3 ^ 3)) + (648 * (a1 ^ 2) * (a3 ^ 4))) 2 2 5 +
    polyTerm (189 * (a1 ^ 2) * (a3 ^ 5)) 2 1 6 +
    polyTerm (108 * a1) 1 7 1 +
    polyTerm ((306 * (a1 ^ 4)) + (405 * a1 * a3)) 1 6 2 +
    polyTerm ((66 * (a1 ^ 7)) + (810 * a1 * (a3 ^ 2)) + (972 * a3 * (a1 ^ 4))) 1 5 3 +
    polyTerm ((a1 ^ 10) + (123 * a3 * (a1 ^ 7)) + (999 * a1 * (a3 ^ 3)) + (1359 * (a1 ^ 4) * (a3 ^ 2))) 1 4 4 +
    polyTerm ((66 * (a1 ^ 7) * (a3 ^ 2)) + (810 * a1 * (a3 ^ 4)) + (972 * (a1 ^ 4) * (a3 ^ 3))) 1 3 5 +
    polyTerm ((306 * (a1 ^ 4) * (a3 ^ 4)) + (405 * a1 * (a3 ^ 5))) 1 2 6 +
    polyTerm (108 * a1 * (a3 ^ 6)) 1 1 7 +
    polyTerm 27 0 8 1 +
    polyTerm ((108 * a3) + (189 * (a1 ^ 3))) 0 7 2 +
    polyTerm ((55 * (a1 ^ 6)) + (243 * (a3 ^ 2)) + (756 * a3 * (a1 ^ 3))) 0 6 3 +
    polyTerm ((a1 ^ 9) + (351 * (a3 ^ 3)) + (156 * a3 * (a1 ^ 6)) + (1350 * (a1 ^ 3) * (a3 ^ 2))) 0 5 4 +
    polyTerm ((351 * (a3 ^ 4)) + (a3 * (a1 ^ 9)) + (156 * (a1 ^ 6) * (a3 ^ 2)) + (1350 * (a1 ^ 3) * (a3 ^ 3))) 0 4 5 +
    polyTerm ((243 * (a3 ^ 5)) + (55 * (a1 ^ 6) * (a3 ^ 3)) + (756 * (a1 ^ 3) * (a3 ^ 4))) 0 3 6 +
    polyTerm ((108 * (a3 ^ 6)) + (189 * (a1 ^ 3) * (a3 ^ 5))) 0 2 7 +
    polyTerm (27 * (a3 ^ 7)) 0 1 8

private theorem monomial_homogeneous (r : A) (i j k : ℕ) (h : i + j + k = 9) :
    (C r * (X (0 : Fin 3) ^ i * X 1 ^ j * X 2 ^ k)).IsHomogeneous 9 := by
  simpa only [h] using! (((isHomogeneous_X_pow (R := A) (0 : Fin 3) i).mul
    (isHomogeneous_X_pow (1 : Fin 3) j)).mul
    (isHomogeneous_X_pow (2 : Fin 3) k)).C_mul r

theorem HX_homogeneous (a1 a3 : A) : (HX a1 a3).IsHomogeneous 9 := by
  unfold HX polyTerm
  exact (((((((((((((((((((((((((monomial_homogeneous (12 * a1) 2 7 0 rfl).add (monomial_homogeneous ((21 * (a1 ^ 4)) + (21 * a1 * a3)) 2 6 1 rfl)).add (monomial_homogeneous ((a1 ^ 7) + (-216 * a1 * (a3 ^ 2)) + (-60 * a3 * (a1 ^ 4))) 2 5 2 rfl)).add (monomial_homogeneous ((-546 * a1 * (a3 ^ 3)) + (-366 * (a1 ^ 4) * (a3 ^ 2)) + (-12 * a3 * (a1 ^ 7))) 2 4 3 rfl)).add (monomial_homogeneous ((-546 * a1 * (a3 ^ 4)) + (-366 * (a1 ^ 4) * (a3 ^ 3)) + (-12 * (a1 ^ 7) * (a3 ^ 2))) 2 3 4 rfl)).add (monomial_homogeneous (((a1 ^ 7) * (a3 ^ 3)) + (-216 * a1 * (a3 ^ 5)) + (-60 * (a1 ^ 4) * (a3 ^ 4))) 2 2 5 rfl)).add (monomial_homogeneous ((21 * a1 * (a3 ^ 6)) + (21 * (a1 ^ 4) * (a3 ^ 5))) 2 1 6 rfl)).add (monomial_homogeneous (12 * a1 * (a3 ^ 7)) 2 0 7 rfl)).add (monomial_homogeneous 3 1 8 0 rfl)).add (monomial_homogeneous ((12 * a3) + (34 * (a1 ^ 3))) 1 7 1 rfl)).add (monomial_homogeneous ((-51 * (a3 ^ 2)) + (8 * (a1 ^ 6)) + (-27 * a3 * (a1 ^ 3))) 1 6 2 rfl)).add (monomial_homogeneous ((-195 * (a3 ^ 3)) + (-621 * (a1 ^ 3) * (a3 ^ 2)) + (-49 * a3 * (a1 ^ 6))) 1 5 3 rfl)).add (monomial_homogeneous ((-267 * (a3 ^ 4)) + (-1 * a3 * (a1 ^ 9)) + (-1067 * (a1 ^ 3) * (a3 ^ 3)) + (-129 * (a1 ^ 6) * (a3 ^ 2))) 1 4 4 rfl)).add (monomial_homogeneous ((-195 * (a3 ^ 5)) + (-621 * (a1 ^ 3) * (a3 ^ 4)) + (-49 * (a1 ^ 6) * (a3 ^ 3))) 1 3 5 rfl)).add (monomial_homogeneous ((-51 * (a3 ^ 6)) + (-27 * (a1 ^ 3) * (a3 ^ 5)) + (8 * (a1 ^ 6) * (a3 ^ 4))) 1 2 6 rfl)).add (monomial_homogeneous ((12 * (a3 ^ 7)) + (34 * (a1 ^ 3) * (a3 ^ 6))) 1 1 7 rfl)).add (monomial_homogeneous (3 * (a3 ^ 8)) 1 0 8 rfl)).add (monomial_homogeneous (19 * (a1 ^ 2)) 0 8 1 rfl)).add (monomial_homogeneous ((7 * (a1 ^ 5)) + (13 * a3 * (a1 ^ 2))) 0 7 2 rfl)).add (monomial_homogeneous ((-342 * (a1 ^ 2) * (a3 ^ 2)) + (-32 * a3 * (a1 ^ 5))) 0 6 3 rfl)).add (monomial_homogeneous ((-1 * a3 * (a1 ^ 8)) + (-905 * (a1 ^ 2) * (a3 ^ 3)) + (-146 * (a1 ^ 5) * (a3 ^ 2))) 0 5 4 rfl)).add (monomial_homogeneous ((-1 * (a1 ^ 8) * (a3 ^ 2)) + (-905 * (a1 ^ 2) * (a3 ^ 4)) + (-146 * (a1 ^ 5) * (a3 ^ 3))) 0 4 5 rfl)).add (monomial_homogeneous ((-342 * (a1 ^ 2) * (a3 ^ 5)) + (-32 * (a1 ^ 5) * (a3 ^ 4))) 0 3 6 rfl)).add (monomial_homogeneous ((7 * (a1 ^ 5) * (a3 ^ 5)) + (13 * (a1 ^ 2) * (a3 ^ 6))) 0 2 7 rfl)).add (monomial_homogeneous (19 * (a1 ^ 2) * (a3 ^ 7)) 0 1 8 rfl))

theorem HY_homogeneous (a1 a3 : A) : (HY a1 a3).IsHomogeneous 9 := by
  unfold HY polyTerm
  exact (((((((((((((((((((((((((((monomial_homogeneous (3 * (a1 ^ 2)) 2 7 0 rfl).add (monomial_homogeneous (-42 * a3 * (a1 ^ 2)) 2 6 1 rfl)).add (monomial_homogeneous ((-3 * a3 * (a1 ^ 5)) + (153 * (a1 ^ 2) * (a3 ^ 2))) 2 5 2 rfl)).add (monomial_homogeneous ((36 * (a1 ^ 5) * (a3 ^ 2)) + (57 * (a1 ^ 2) * (a3 ^ 3))) 2 4 3 rfl)).add (monomial_homogeneous ((-618 * (a1 ^ 2) * (a3 ^ 4)) + (-84 * (a1 ^ 5) * (a3 ^ 3))) 2 3 4 rfl)).add (monomial_homogeneous ((-1 * (a1 ^ 8) * (a3 ^ 3)) + (-585 * (a1 ^ 2) * (a3 ^ 5)) + (-99 * (a1 ^ 5) * (a3 ^ 4))) 2 2 5 rfl)).add (monomial_homogeneous ((-168 * (a1 ^ 2) * (a3 ^ 6)) + (-21 * (a1 ^ 5) * (a3 ^ 5))) 2 1 6 rfl)).add (monomial_homogeneous (-15 * (a1 ^ 2) * (a3 ^ 7)) 2 0 7 rfl)).add (monomial_homogeneous (3 * a1) 1 8 0 rfl)).add (monomial_homogeneous ((a1 ^ 4) + (-33 * a1 * a3)) 1 7 1 rfl)).add (monomial_homogeneous ((-24 * a3 * (a1 ^ 4)) + (75 * a1 * (a3 ^ 2))) 1 6 2 rfl)).add (monomial_homogeneous ((147 * (a1 ^ 4) * (a3 ^ 2)) + (183 * a1 * (a3 ^ 3))) 1 5 3 rfl)).add (monomial_homogeneous ((-366 * a1 * (a3 ^ 4)) + (-146 * (a1 ^ 4) * (a3 ^ 3)) + (3 * (a1 ^ 7) * (a3 ^ 2))) 1 4 4 rfl)).add (monomial_homogeneous ((-798 * a1 * (a3 ^ 5)) + (-498 * (a1 ^ 4) * (a3 ^ 4)) + (-17 * (a1 ^ 7) * (a3 ^ 3))) 1 3 5 rfl)).add (monomial_homogeneous ((-429 * a1 * (a3 ^ 6)) + (-255 * (a1 ^ 4) * (a3 ^ 5)) + (-8 * (a1 ^ 7) * (a3 ^ 4))) 1 2 6 rfl)).add (monomial_homogeneous ((-87 * a1 * (a3 ^ 7)) + (-35 * (a1 ^ 4) * (a3 ^ 6))) 1 1 7 rfl)).add (monomial_homogeneous (-6 * a1 * (a3 ^ 8)) 1 0 8 rfl)).add (monomial_homogeneous 1 0 9 0 rfl)).add (monomial_homogeneous ((a1 ^ 3) + (-9 * a3)) 0 8 1 rfl)).add (monomial_homogeneous ((9 * (a3 ^ 2)) + (-20 * a3 * (a1 ^ 3))) 0 7 2 rfl)).add (monomial_homogeneous ((78 * (a3 ^ 3)) + (96 * (a1 ^ 3) * (a3 ^ 2))) 0 6 3 rfl)).add (monomial_homogeneous ((-36 * (a3 ^ 4)) + (3 * (a1 ^ 6) * (a3 ^ 2)) + (10 * (a1 ^ 3) * (a3 ^ 3))) 0 5 4 rfl)).add (monomial_homogeneous ((-315 * (a3 ^ 5)) + (-455 * (a1 ^ 3) * (a3 ^ 4)) + (-13 * (a1 ^ 6) * (a3 ^ 3))) 0 4 5 rfl)).add (monomial_homogeneous ((-321 * (a3 ^ 6)) + (-510 * (a1 ^ 3) * (a3 ^ 5)) + (-23 * (a1 ^ 6) * (a3 ^ 4))) 0 3 6 rfl)).add (monomial_homogeneous ((-117 * (a3 ^ 7)) + (-182 * (a1 ^ 3) * (a3 ^ 6)) + (-7 * (a1 ^ 6) * (a3 ^ 5))) 0 2 7 rfl)).add (monomial_homogeneous ((-18 * (a3 ^ 8)) + (-20 * (a1 ^ 3) * (a3 ^ 7))) 0 1 8 rfl)).add (monomial_homogeneous (-1 * (a3 ^ 9)) 0 0 9 rfl))

theorem HZ_homogeneous (a1 a3 : A) : (HZ a1 a3).IsHomogeneous 9 := by
  unfold HZ polyTerm
  exact (((((((((((((((((((((monomial_homogeneous (189 * (a1 ^ 2)) 2 6 1 rfl).add (monomial_homogeneous ((162 * (a1 ^ 5)) + (648 * a3 * (a1 ^ 2))) 2 5 2 rfl)).add (monomial_homogeneous ((12 * (a1 ^ 8)) + (414 * a3 * (a1 ^ 5)) + (1107 * (a1 ^ 2) * (a3 ^ 2))) 2 4 3 rfl)).add (monomial_homogeneous ((12 * a3 * (a1 ^ 8)) + (414 * (a1 ^ 5) * (a3 ^ 2)) + (1107 * (a1 ^ 2) * (a3 ^ 3))) 2 3 4 rfl)).add (monomial_homogeneous ((162 * (a1 ^ 5) * (a3 ^ 3)) + (648 * (a1 ^ 2) * (a3 ^ 4))) 2 2 5 rfl)).add (monomial_homogeneous (189 * (a1 ^ 2) * (a3 ^ 5)) 2 1 6 rfl)).add (monomial_homogeneous (108 * a1) 1 7 1 rfl)).add (monomial_homogeneous ((306 * (a1 ^ 4)) + (405 * a1 * a3)) 1 6 2 rfl)).add (monomial_homogeneous ((66 * (a1 ^ 7)) + (810 * a1 * (a3 ^ 2)) + (972 * a3 * (a1 ^ 4))) 1 5 3 rfl)).add (monomial_homogeneous ((a1 ^ 10) + (123 * a3 * (a1 ^ 7)) + (999 * a1 * (a3 ^ 3)) + (1359 * (a1 ^ 4) * (a3 ^ 2))) 1 4 4 rfl)).add (monomial_homogeneous ((66 * (a1 ^ 7) * (a3 ^ 2)) + (810 * a1 * (a3 ^ 4)) + (972 * (a1 ^ 4) * (a3 ^ 3))) 1 3 5 rfl)).add (monomial_homogeneous ((306 * (a1 ^ 4) * (a3 ^ 4)) + (405 * a1 * (a3 ^ 5))) 1 2 6 rfl)).add (monomial_homogeneous (108 * a1 * (a3 ^ 6)) 1 1 7 rfl)).add (monomial_homogeneous 27 0 8 1 rfl)).add (monomial_homogeneous ((108 * a3) + (189 * (a1 ^ 3))) 0 7 2 rfl)).add (monomial_homogeneous ((55 * (a1 ^ 6)) + (243 * (a3 ^ 2)) + (756 * a3 * (a1 ^ 3))) 0 6 3 rfl)).add (monomial_homogeneous ((a1 ^ 9) + (351 * (a3 ^ 3)) + (156 * a3 * (a1 ^ 6)) + (1350 * (a1 ^ 3) * (a3 ^ 2))) 0 5 4 rfl)).add (monomial_homogeneous ((351 * (a3 ^ 4)) + (a3 * (a1 ^ 9)) + (156 * (a1 ^ 6) * (a3 ^ 2)) + (1350 * (a1 ^ 3) * (a3 ^ 3))) 0 4 5 rfl)).add (monomial_homogeneous ((243 * (a3 ^ 5)) + (55 * (a1 ^ 6) * (a3 ^ 3)) + (756 * (a1 ^ 3) * (a3 ^ 4))) 0 3 6 rfl)).add (monomial_homogeneous ((108 * (a3 ^ 6)) + (189 * (a1 ^ 3) * (a3 ^ 5))) 0 2 7 rfl)).add (monomial_homogeneous (27 * (a3 ^ 7)) 0 1 8 rfl))

@[simp] theorem eval_HX (a1 a3 x y z : A) :
    MvPolynomial.eval ![x, y, z] (HX a1 a3) = hx a1 a3 x y z := by
  simp [HX, polyTerm, hx, map_ofNat, MvPolynomial.eval₂_neg]

@[simp] theorem eval_HY (a1 a3 x y z : A) :
    MvPolynomial.eval ![x, y, z] (HY a1 a3) = hy a1 a3 x y z := by
  simp [HY, polyTerm, hy, map_ofNat, MvPolynomial.eval₂_neg]

@[simp] theorem eval_HZ (a1 a3 x y z : A) :
    MvPolynomial.eval ![x, y, z] (HZ a1 a3) = hz a1 a3 x y z := by
  simp [HZ, polyTerm, hz, map_ofNat, MvPolynomial.eval₂_neg]

@[simp] theorem map_hx {B : Type*} [CommRing B] (f : A →+* B)
    (a1 a3 x y z : A) :
    f (hx a1 a3 x y z) = hx (f a1) (f a3) (f x) (f y) (f z) := by
  simp [hx, map_ofNat]

@[simp] theorem eval₂_HX {B : Type*} [CommRing B] (f : A →+* B)
    (v : Fin 3 → B) (a1 a3 : A) :
    MvPolynomial.eval₂ f v (HX a1 a3) = hx (f a1) (f a3) (v 0) (v 1) (v 2) := by
  simp [HX, polyTerm, hx, map_ofNat, MvPolynomial.eval₂_neg]

@[simp] theorem map_hy {B : Type*} [CommRing B] (f : A →+* B)
    (a1 a3 x y z : A) :
    f (hy a1 a3 x y z) = hy (f a1) (f a3) (f x) (f y) (f z) := by
  simp [hy, map_ofNat]

@[simp] theorem eval₂_HY {B : Type*} [CommRing B] (f : A →+* B)
    (v : Fin 3 → B) (a1 a3 : A) :
    MvPolynomial.eval₂ f v (HY a1 a3) = hy (f a1) (f a3) (v 0) (v 1) (v 2) := by
  simp [HY, polyTerm, hy, map_ofNat, MvPolynomial.eval₂_neg]

@[simp] theorem map_hz {B : Type*} [CommRing B] (f : A →+* B)
    (a1 a3 x y z : A) :
    f (hz a1 a3 x y z) = hz (f a1) (f a3) (f x) (f y) (f z) := by
  simp [hz, map_ofNat]

@[simp] theorem eval₂_HZ {B : Type*} [CommRing B] (f : A →+* B)
    (v : Fin 3 → B) (a1 a3 : A) :
    MvPolynomial.eval₂ f v (HZ a1 a3) = hz (f a1) (f a3) (v 0) (v 1) (v 2) := by
  simp [HZ, polyTerm, hz, map_ofNat, MvPolynomial.eval₂_neg]

theorem hx_scale (a1 a3 x y z t : A) :
    hx a1 a3 (t * x) (t * y) (t * z) = t ^ 9 * hx a1 a3 x y z := by
  unfold hx
  ring

theorem hy_scale (a1 a3 x y z t : A) :
    hy a1 a3 (t * x) (t * y) (t * z) = t ^ 9 * hy a1 a3 x y z := by
  unfold hy
  ring

theorem hz_scale (a1 a3 x y z t : A) :
    hz a1 a3 (t * x) (t * y) (t * z) = t ^ 9 * hz a1 a3 x y z := by
  unfold hz
  ring

@[simp] theorem hx_at_z_zero (a1 a3 x y : A) :
    hx a1 a3 x y 0 = 3 * x * y ^ 7 * (4 * a1 * x + y) := by
  simp [hx]
  ring

@[simp] theorem hy_at_z_zero (a1 a3 x y : A) :
    hy a1 a3 x y 0 = y ^ 7 * (3 * a1 ^ 2 * x ^ 2 + 3 * a1 * x * y + y ^ 2) := by
  simp [hy]
  ring

@[simp] theorem hz_at_z_zero (a1 a3 x y : A) :
    hz a1 a3 x y 0 = 0 := by
  simp [hz]
  

@[simp] theorem hx_zero (a1 a3 : A) : hx a1 a3 0 1 0 = 0 := by simp
@[simp] theorem hy_zero (a1 a3 : A) : hy a1 a3 0 1 0 = 1 := by simp
@[simp] theorem hz_zero (a1 a3 : A) : hz a1 a3 0 1 0 = 0 := by simp

private def affineCertificateX (a1 a3 x y : A) : A :=
  ((3 * (x ^ 10)) + (x * ((3 * (y ^ 6)) + (12 * (a3 ^ 6)) + ((a1 ^ 6) * (y ^ 4)) + (-135 * (a3 ^ 3) * (y ^ 3)) + (-132 * (a3 ^ 4) * (y ^ 2)) + (-63 * y * (a3 ^ 5)) + (-60 * (a3 ^ 2) * (y ^ 4)) + (9 * a3 * (y ^ 5)) + (15 * (a1 ^ 3) * (a3 ^ 5)) + (15 * (a1 ^ 3) * (y ^ 5)) + (y * (a1 ^ 6) * (a3 ^ 3)) + (-249 * (a1 ^ 3) * (a3 ^ 2) * (y ^ 3)) + (-249 * (a1 ^ 3) * (a3 ^ 3) * (y ^ 2)) + (-36 * a3 * (a1 ^ 3) * (y ^ 4)) + (-36 * y * (a1 ^ 3) * (a3 ^ 4)) + (-11 * a3 * (a1 ^ 6) * (y ^ 3)) + (-11 * (a1 ^ 6) * (a3 ^ 2) * (y ^ 2)))) + ((a1 ^ 2) * (x ^ 9)) + ((x ^ 2) * ((6 * (a1 ^ 4) * (a3 ^ 4)) + (6 * (a1 ^ 4) * (y ^ 4)) + (9 * a1 * (a3 ^ 5)) + (9 * a1 * (y ^ 5)) + (-1 * a3 * (a1 ^ 7) * (y ^ 2)) + (-252 * a1 * (a3 ^ 3) * (y ^ 2)) + (-162 * a1 * y * (a3 ^ 4)) + (-159 * a1 * (a3 ^ 2) * (y ^ 3)) + (-87 * (a1 ^ 4) * (a3 ^ 2) * (y ^ 2)) + (-30 * a3 * (a1 ^ 4) * (y ^ 3)) + (-30 * y * (a1 ^ 4) * (a3 ^ 3)) + (3 * a1 * a3 * (y ^ 4)))) + ((x ^ 3) * (((a1 ^ 5) * (a3 ^ 3)) + ((a1 ^ 5) * (y ^ 3)) + (-15 * (a1 ^ 2) * (a3 ^ 4)) + (10 * (a1 ^ 2) * (y ^ 4)) + (-159 * y * (a1 ^ 2) * (a3 ^ 3)) + (-158 * (a1 ^ 2) * (a3 ^ 2) * (y ^ 2)) + (-19 * a3 * (a1 ^ 2) * (y ^ 3)) + (-10 * a3 * (a1 ^ 5) * (y ^ 2)) + (-10 * y * (a1 ^ 5) * (a3 ^ 2)))) + ((x ^ 4) * ((-63 * (a3 ^ 4)) + (3 * (y ^ 4)) + (-69 * y * (a3 ^ 3)) + (-66 * (a3 ^ 2) * (y ^ 2)) + (-21 * (a1 ^ 3) * (a3 ^ 3)) + (5 * (a1 ^ 3) * (y ^ 3)) + (6 * a3 * (y ^ 3)) + (-1 * a3 * y * (a1 ^ 6)) + (-69 * y * (a1 ^ 3) * (a3 ^ 2)) + (-22 * a3 * (a1 ^ 3) * (y ^ 2)))) + ((x ^ 5) * (((a1 ^ 4) * (y ^ 2)) + (-99 * a1 * (a3 ^ 3)) + (-9 * (a1 ^ 4) * (a3 ^ 2)) + (6 * a1 * (y ^ 3)) + (-84 * a1 * y * (a3 ^ 2)) + (-9 * a1 * a3 * (y ^ 2)) + (-9 * a3 * y * (a1 ^ 4)))) + ((x ^ 6) * ((-1 * a3 * (a1 ^ 5)) + (-60 * (a1 ^ 2) * (a3 ^ 2)) + (4 * (a1 ^ 2) * (y ^ 2)) + (-14 * a3 * y * (a1 ^ 2)))) + ((x ^ 7) * ((-69 * (a3 ^ 2)) + (3 * (y ^ 2)) + (y * (a1 ^ 3)) + (-9 * a3 * (a1 ^ 3)) + (3 * a3 * y))) + ((x ^ 8) * ((-15 * a1 * a3) + (3 * a1 * y))) + (7 * (a1 ^ 5) * (y ^ 5)) + (19 * (a1 ^ 2) * (a3 ^ 6)) + (19 * (a1 ^ 2) * (y ^ 6)) + (-1 * a3 * (a1 ^ 8) * (y ^ 3)) + (-569 * (a1 ^ 2) * (a3 ^ 3) * (y ^ 3)) + (-336 * (a1 ^ 2) * (a3 ^ 2) * (y ^ 4)) + (-336 * (a1 ^ 2) * (a3 ^ 4) * (y ^ 2)) + (-107 * (a1 ^ 5) * (a3 ^ 2) * (y ^ 3)) + (-39 * a3 * (a1 ^ 5) * (y ^ 4)) + (-39 * (a1 ^ 5) * (a3 ^ 3) * (y ^ 2)) + (-6 * a3 * (a1 ^ 2) * (y ^ 5)) + (-6 * y * (a1 ^ 2) * (a3 ^ 5)) + (7 * y * (a1 ^ 5) * (a3 ^ 4)))

private def affineCertificateY (a1 a3 x y : A) : A :=
  ((y ^ 7) + (-16 * (a3 ^ 7)) + (x * ((-64 * a1 * (a3 ^ 6)) + (-15 * (a1 ^ 4) * (a3 ^ 5)) + (2 * a1 * (y ^ 6)) + (-1 * y * (a1 ^ 7) * (a3 ^ 3)) + (-314 * a1 * (a3 ^ 4) * (y ^ 2)) + (-264 * a1 * y * (a3 ^ 5)) + (-78 * y * (a1 ^ 4) * (a3 ^ 4)) + (-72 * (a1 ^ 4) * (a3 ^ 3) * (y ^ 2)) + (-25 * a1 * a3 * (y ^ 5)) + (-3 * a3 * (a1 ^ 4) * (y ^ 4)) + (33 * (a1 ^ 4) * (a3 ^ 2) * (y ^ 3)) + (43 * a1 * (a3 ^ 3) * (y ^ 3)) + (81 * a1 * (a3 ^ 2) * (y ^ 4)))) + ((a1 ^ 3) * (y ^ 6)) + ((x ^ 2) * (((a1 ^ 2) * (y ^ 5)) + (-93 * (a1 ^ 2) * (a3 ^ 5)) + (-6 * (a1 ^ 5) * (a3 ^ 4)) + (-228 * y * (a1 ^ 2) * (a3 ^ 4)) + (-76 * (a1 ^ 2) * (a3 ^ 3) * (y ^ 2)) + (-18 * a3 * (a1 ^ 2) * (y ^ 4)) + (-15 * y * (a1 ^ 5) * (a3 ^ 3)) + (3 * (a1 ^ 5) * (a3 ^ 2) * (y ^ 2)) + (90 * (a1 ^ 2) * (a3 ^ 2) * (y ^ 3)))) + ((x ^ 3) * ((y ^ 5) + (-96 * (a3 ^ 5)) + (-1 * (a1 ^ 6) * (a3 ^ 3)) + (-124 * y * (a3 ^ 4)) + (-59 * (a1 ^ 3) * (a3 ^ 4)) + (-11 * a3 * (y ^ 4)) + (29 * (a3 ^ 3) * (y ^ 2)) + (30 * (a3 ^ 2) * (y ^ 3)) + (-61 * y * (a1 ^ 3) * (a3 ^ 3)) + (-3 * a3 * (a1 ^ 3) * (y ^ 3)) + (30 * (a1 ^ 3) * (a3 ^ 2) * (y ^ 2)))) + ((x ^ 4) * ((a1 * (y ^ 4)) + (-138 * a1 * (a3 ^ 4)) + (-14 * (a1 ^ 4) * (a3 ^ 3)) + (-52 * a1 * y * (a3 ^ 3)) + (-15 * a1 * a3 * (y ^ 3)) + (3 * y * (a1 ^ 4) * (a3 ^ 2)) + (66 * a1 * (a3 ^ 2) * (y ^ 2)))) + ((x ^ 5) * ((-51 * (a1 ^ 2) * (a3 ^ 3)) + (-3 * a3 * (a1 ^ 2) * (y ^ 2)) + (27 * y * (a1 ^ 2) * (a3 ^ 2)))) + ((x ^ 6) * ((y ^ 3) + (-13 * (a3 ^ 3)) + (-12 * a3 * (y ^ 2)) + (3 * (a1 ^ 3) * (a3 ^ 2)) + (42 * y * (a3 ^ 2)))) + ((x ^ 7) * ((27 * a1 * (a3 ^ 2)) + (-3 * a1 * a3 * y))) + ((x ^ 9) * (y + (-13 * a3))) + (-1 * a1 * (x ^ 10)) + (-220 * (a3 ^ 5) * (y ^ 2)) + (-101 * y * (a3 ^ 6)) + (-95 * (a3 ^ 4) * (y ^ 3)) + (-20 * (a1 ^ 3) * (a3 ^ 6)) + (-10 * a3 * (y ^ 6)) + (19 * (a3 ^ 2) * (y ^ 5)) + (59 * (a3 ^ 3) * (y ^ 4)) + (-348 * (a1 ^ 3) * (a3 ^ 4) * (y ^ 2)) + (-162 * y * (a1 ^ 3) * (a3 ^ 5)) + (-107 * (a1 ^ 3) * (a3 ^ 3) * (y ^ 3)) + (-21 * a3 * (a1 ^ 3) * (y ^ 5)) + (-16 * (a1 ^ 6) * (a3 ^ 3) * (y ^ 2)) + (-7 * y * (a1 ^ 6) * (a3 ^ 4)) + (3 * (a1 ^ 6) * (a3 ^ 2) * (y ^ 3)) + (117 * (a1 ^ 3) * (a3 ^ 2) * (y ^ 4)))

private def affineCertificateZ (a1 a3 x y : A) : A :=
  ((27 * (a3 ^ 6)) + (27 * (x ^ 9)) + (27 * (y ^ 6)) + (x * ((11 * (a1 ^ 7) * (y ^ 3)) + (81 * a1 * (a3 ^ 5)) + (81 * a1 * (y ^ 5)) + (117 * (a1 ^ 4) * (y ^ 4)) + (11 * a3 * (a1 ^ 7) * (y ^ 2)) + (117 * y * (a1 ^ 4) * (a3 ^ 3)) + (243 * a1 * a3 * (y ^ 4)) + (243 * a1 * y * (a3 ^ 4)) + (288 * a3 * (a1 ^ 4) * (y ^ 3)) + (288 * (a1 ^ 4) * (a3 ^ 2) * (y ^ 2)) + (405 * a1 * (a3 ^ 2) * (y ^ 3)) + (405 * a1 * (a3 ^ 3) * (y ^ 2)))) + ((a1 ^ 9) * (y ^ 3)) + ((x ^ 2) * (((a1 ^ 8) * (y ^ 2)) + (45 * (a1 ^ 5) * (y ^ 3)) + (108 * (a1 ^ 2) * (a3 ^ 4)) + (108 * (a1 ^ 2) * (y ^ 4)) + (45 * y * (a1 ^ 5) * (a3 ^ 2)) + (81 * a3 * (a1 ^ 5) * (y ^ 2)) + (297 * a3 * (a1 ^ 2) * (y ^ 3)) + (297 * y * (a1 ^ 2) * (a3 ^ 3)) + (405 * (a1 ^ 2) * (a3 ^ 2) * (y ^ 2)))) + ((x ^ 3) * ((27 * (y ^ 4)) + (81 * (a3 ^ 4)) + (10 * (a1 ^ 6) * (y ^ 2)) + (54 * a3 * (y ^ 3)) + (81 * y * (a3 ^ 3)) + (81 * (a1 ^ 3) * (a3 ^ 3)) + (81 * (a1 ^ 3) * (y ^ 3)) + (108 * (a3 ^ 2) * (y ^ 2)) + (10 * a3 * y * (a1 ^ 6)) + (189 * a3 * (a1 ^ 3) * (y ^ 2)) + (189 * y * (a1 ^ 3) * (a3 ^ 2)))) + ((x ^ 4) * ((y * (a1 ^ 7)) + (36 * (a1 ^ 4) * (a3 ^ 2)) + (36 * (a1 ^ 4) * (y ^ 2)) + (54 * a1 * (y ^ 3)) + (162 * a1 * (a3 ^ 3)) + (63 * a3 * y * (a1 ^ 4)) + (135 * a1 * a3 * (y ^ 2)) + (162 * a1 * y * (a3 ^ 2)))) + ((x ^ 5) * ((9 * a3 * (a1 ^ 5)) + (9 * y * (a1 ^ 5)) + (54 * (a1 ^ 2) * (y ^ 2)) + (135 * (a1 ^ 2) * (a3 ^ 2)) + (108 * a3 * y * (a1 ^ 2)))) + ((x ^ 6) * ((a1 ^ 6) + (27 * (y ^ 2)) + (81 * (a3 ^ 2)) + (27 * a3 * y) + (27 * y * (a1 ^ 3)) + (54 * a3 * (a1 ^ 3)))) + ((x ^ 7) * ((9 * (a1 ^ 4)) + (27 * a1 * y) + (81 * a1 * a3))) + (27 * (a1 ^ 2) * (x ^ 8)) + (55 * (a1 ^ 6) * (y ^ 4)) + (81 * a3 * (y ^ 5)) + (81 * y * (a3 ^ 5)) + (162 * (a3 ^ 2) * (y ^ 4)) + (162 * (a3 ^ 4) * (y ^ 2)) + (189 * (a1 ^ 3) * (y ^ 5)) + (189 * (a3 ^ 3) * (y ^ 3)) + (55 * (a1 ^ 6) * (a3 ^ 2) * (y ^ 2)) + (101 * a3 * (a1 ^ 6) * (y ^ 3)) + (189 * y * (a1 ^ 3) * (a3 ^ 4)) + (567 * a3 * (a1 ^ 3) * (y ^ 4)) + (567 * (a1 ^ 3) * (a3 ^ 3) * (y ^ 2)) + (783 * (a1 ^ 3) * (a3 ^ 2) * (y ^ 3)))

theorem hx_affine (a1 a3 x y : A)
    (h : y ^ 2 + a1 * x * y + a3 * y = x ^ 3) :
    hx a1 a3 x y 1 = npoly a1 a3 x * psi3 a1 a3 x := by
  simp only [hx, npoly, psi3, one_pow, mul_one]
  linear_combination (norm := skip) (affineCertificateX a1 a3 x y) * h
  unfold affineCertificateX
  ring

theorem hy_affine (a1 a3 x y : A)
    (h : y ^ 2 + a1 * x * y + a3 * y = x ^ 3) :
    hy a1 a3 x y 1 = omegaPoly a1 a3 x y := by
  simp only [hy, omegaPoly, TripleFormula.ev4, TripleFormula.ev3, TripleFormula.ev2, TripleFormula.ev1, OMEGA, peval, Int.cast_neg, Int.cast_ofNat, one_pow, mul_one]
  linear_combination (norm := skip) (affineCertificateY a1 a3 x y) * h
  unfold affineCertificateY
  ring

theorem hz_affine (a1 a3 x y : A)
    (h : y ^ 2 + a1 * x * y + a3 * y = x ^ 3) :
    hz a1 a3 x y 1 = psi3 a1 a3 x ^ 3 := by
  simp only [hz, psi3, one_pow, mul_one]
  linear_combination (norm := skip) (affineCertificateZ a1 a3 x y) * h
  unfold affineCertificateZ
  ring

private def omega0 (a1 a3 x : A) : A :=
  (((-1) * (a3 ^ 9)) + ((x ^ 3) * (((-16) * (a3 ^ 7)) + ((-20) * (a1 ^ 3) * (a3 ^ 6)))) + ((x ^ 4) * (((-64) * a1 * (a3 ^ 6)) + ((-15) * (a1 ^ 4) * (a3 ^ 5)))) + ((x ^ 5) * (((-93) * (a1 ^ 2) * (a3 ^ 5)) + ((-6) * (a1 ^ 5) * (a3 ^ 4)))) + ((x ^ 6) * (((-96) * (a3 ^ 5)) + ((-1) * (a1 ^ 6) * (a3 ^ 3)) + ((-59) * (a1 ^ 3) * (a3 ^ 4)))) + ((x ^ 7) * (((-138) * a1 * (a3 ^ 4)) + ((-14) * (a1 ^ 4) * (a3 ^ 3)))) + ((x ^ 9) * (((-13) * (a3 ^ 3)) + (3 * (a1 ^ 3) * (a3 ^ 2)))) + ((-1) * a1 * (x ^ 13)) + ((-13) * a3 * (x ^ 12)) + ((-51) * (a1 ^ 2) * (a3 ^ 3) * (x ^ 8)) + ((-15) * (a1 ^ 2) * (a3 ^ 7) * (x ^ 2)) + ((-6) * a1 * x * (a3 ^ 8)) + (27 * a1 * (a3 ^ 2) * (x ^ 10)))

private def omega1 (a1 a3 x : A) : A :=
  ((x ^ 12) + ((-2) * (a3 ^ 8)) + ((a1 ^ 2) * (x ^ 11)) + ((x ^ 3) * (((-5) * (a3 ^ 6)) + ((-10) * (a1 ^ 3) * (a3 ^ 5)))) + ((x ^ 4) * (((-30) * a1 * (a3 ^ 5)) + ((-5) * (a1 ^ 4) * (a3 ^ 4)))) + ((x ^ 5) * (((-1) * (a1 ^ 5) * (a3 ^ 3)) + ((-39) * (a1 ^ 2) * (a3 ^ 4)))) + ((x ^ 6) * (((-111) * (a3 ^ 4)) + ((-13) * (a1 ^ 3) * (a3 ^ 3)))) + (55 * (a3 ^ 2) * (x ^ 9)) + ((-66) * a1 * (a3 ^ 3) * (x ^ 7)) + ((-11) * (a1 ^ 2) * (a3 ^ 6) * (x ^ 2)) + ((-7) * a1 * x * (a3 ^ 7)) + (11 * a1 * a3 * (x ^ 10)))

private theorem omega_decompose (a1 a3 x y : A) :
    omegaPoly a1 a3 x y = omega0 a1 a3 x + y * omega1 a1 a3 x := by
  simp only [omegaPoly, TripleFormula.ev4, TripleFormula.ev3, TripleFormula.ev2,
    TripleFormula.ev1, OMEGA, peval, Int.cast_neg, Int.cast_ofNat, omega0, omega1]
  ring

private theorem omega_linear (a1 a3 x : A) :
    2 * omega0 a1 a3 x + a1 * npoly a1 a3 x * psi3 a1 a3 x + a3 * psi3 a1 a3 x ^ 3 =
      (a1 * x + a3) * omega1 a1 a3 x := by
  simp only [omega0, omega1, npoly, psi3]
  ring

private theorem omega_constant (a1 a3 x : A) :
    omega0 a1 a3 x ^ 2 + a1 * npoly a1 a3 x * psi3 a1 a3 x * omega0 a1 a3 x +
      a3 * psi3 a1 a3 x ^ 3 * omega0 a1 a3 x + x ^ 3 * omega1 a1 a3 x ^ 2 =
        npoly a1 a3 x ^ 3 := by
  simp only [omega0, omega1, npoly, psi3]
  ring

/-- The affine division-polynomial relation, before multiplication by `ψ₃³`. -/
theorem affine_cubic_relation (a1 a3 x y : A)
    (h : y ^ 2 + a1 * x * y + a3 * y = x ^ 3) :
    omegaPoly a1 a3 x y ^ 2 +
      a1 * npoly a1 a3 x * psi3 a1 a3 x * omegaPoly a1 a3 x y +
      a3 * psi3 a1 a3 x ^ 3 * omegaPoly a1 a3 x y = npoly a1 a3 x ^ 3 := by
  simp only [omega_decompose]
  linear_combination omega1 a1 a3 x ^ 2 * h +
    y * omega1 a1 a3 x * omega_linear a1 a3 x + omega_constant a1 a3 x

end VasiuICM.WeierstrassCubic.Tripling

#print axioms VasiuICM.WeierstrassCubic.Tripling.affine_cubic_relation
#print axioms VasiuICM.WeierstrassCubic.Tripling.HY_homogeneous
