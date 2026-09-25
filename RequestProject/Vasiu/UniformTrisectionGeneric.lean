import RequestProject.Foundations.TripleFormula

/-!
# Uniform trisection: `[3]` through the `3`-isogeny with kernel `⟨(0,0)⟩`

Iteration 3, track B (`docs/ITERATION_03_LOG.md`).  On `E_α : y² + 3αxy + (α³ - 1)y = x³`
(the scaled model of any level-three curve, `α = a₁/f`, `f³ = a₁³ - 27a₃`) the Vélu isogeny
`φ : E_α → E'_α` with kernel `⟨(0,0)⟩` is

`x(φ P) = m(x)/x²`, `m(x) = x³ + A₁A₃x + A₃²`, `y(φ P) = Yₙ(x, y)/x³`,

and the dual `φ̂` (kernel `⟨φ(T₁)⟩`, `x(T₁) = -(α² + α + 1)`, followed by the isomorphism
`u = 3`, `r = 6α²`, `s = 3α`, `t = 4α³ - 13` back to `E_α`) satisfies `φ̂ ∘ φ = [3]`.  In
polynomial form (`A₁ = 3α`, `A₃ = α³ - 1`):

* `ψ₃(x) = 3x (m(x) + 3α²x²)`                         (`psi3_eq`);
* `N(x) = Ñ(x) - 6α²x² (m(x) + 3α²x²)²`               (`npoly_eq`);
* `Ω(x, y) = H̃(x, y)`                                  (`omega_eq`),

where `Ñ`, `H̃` are the homogenised numerators of `x(φ̂ ∘ φ)` and `y(φ̂ ∘ φ)` written through
`m(x)` and `Yₙ(x, y)`.  All three are ring identities (no curve relation is needed).
-/

namespace VasiuICM
namespace UniformTrisection

open TripleFormula

variable {S : Type*} [CommRing S] (al : S)

/-- `m(x) = x³ + A₁A₃x + A₃²`, the numerator of `x ∘ φ`. -/
def mX (x : S) : S := x ^ 3 + 3 * al * (al ^ 3 - 1) * x + (al ^ 3 - 1) ^ 2

/-- `Yₙ(x, y)`, the numerator of `y ∘ φ`. -/
def ynum (x y : S) : S :=
  y * x ^ 3 + (-9 * al ^ 5 + 9 * al ^ 2) * x ^ 2 +
    ((-3 * al ^ 4 + 3 * al) * y + (-6 * al ^ 7 + 12 * al ^ 4 - 6 * al)) * x +
    ((-2 * al ^ 6 + 4 * al ^ 3 - 2) * y + (-al ^ 9 + 3 * al ^ 6 - 3 * al ^ 3 + 1))

/-- The numerator of `x ∘ φ̂` on `E'_α`. -/
def n2 (x : S) : S :=
  x ^ 3 + 6 * al ^ 2 * x ^ 2 + (9 * al ^ 4 + 27 * al) * x + (81 * al ^ 3 - 27)

/-- The numerator of `y ∘ φ̂` on `E'_α`, followed by the isomorphism back to `E_α`
(`y = Hy/(27 (x' + 3α²)³)`). -/
def hy (x y : S) : S :=
  (y * x ^ 3 + (9 * al ^ 2 * y - 81 * al ^ 2) * x ^ 2 +
      ((27 * al ^ 4 - 27 * al) * y + (-378 * al ^ 4 + 135 * al)) * x +
      ((27 * al ^ 6 - 81 * al ^ 3 + 54) * y + (-405 * al ^ 6 + 189 * al ^ 3 - 27))) -
    3 * al * (n2 al x - 6 * al ^ 2 * (x + 3 * al ^ 2) ^ 2) * (x + 3 * al ^ 2) -
    (4 * al ^ 3 - 13) * (x + 3 * al ^ 2) ^ 3

/-- `Ñ = x⁶ n₂(m/x²)`. -/
def ntil (x : S) : S :=
  mX al x ^ 3 + 6 * al ^ 2 * mX al x ^ 2 * x ^ 2 + (9 * al ^ 4 + 27 * al) * mX al x * x ^ 4 +
    (81 * al ^ 3 - 27) * x ^ 6

/-- `H̃ = x⁹ Hy(m/x², Yₙ/x³)`. -/
def htil (x y : S) : S :=
  ynum al x y * mX al x ^ 3 + 9 * al ^ 2 * ynum al x y * mX al x ^ 2 * x ^ 2 -
    81 * al ^ 2 * mX al x ^ 2 * x ^ 5 + (27 * al ^ 4 - 27 * al) * ynum al x y * mX al x * x ^ 4 +
    (-378 * al ^ 4 + 135 * al) * mX al x * x ^ 7 +
    (27 * al ^ 6 - 81 * al ^ 3 + 54) * ynum al x y * x ^ 6 +
    (-405 * al ^ 6 + 189 * al ^ 3 - 27) * x ^ 9 -
    3 * al * ntil al x * (mX al x + 3 * al ^ 2 * x ^ 2) * x +
    (14 * al ^ 3 + 13) * (mX al x + 3 * al ^ 2 * x ^ 2) ^ 3 * x ^ 3

theorem psi3_eq (x : S) :
    psi3 (3 * al) (al ^ 3 - 1) x = 3 * x * (mX al x + 3 * al ^ 2 * x ^ 2) := by
  simp only [psi3, mX]; ring

theorem npoly_eq (x : S) :
    npoly (3 * al) (al ^ 3 - 1) x =
      ntil al x - 6 * al ^ 2 * x ^ 2 * (mX al x + 3 * al ^ 2 * x ^ 2) ^ 2 := by
  simp only [npoly, psi3, ntil, mX]; ring

theorem omega_eq (x y : S) : omegaPoly (3 * al) (al ^ 3 - 1) x y = htil al x y := by
  simp only [omegaPoly, OMEGA, ev4, ev3, ev2, ev1, PolyNormalForm.peval, htil, ntil, ynum, mX]
  push_cast
  ring

/-- **Composition through the isogeny**: at a point with `m(X) = X² Xq` and `Yₙ(X, Y) = X³ Yq`,
the tripling numerators factor through `(Xq, Yq)`. -/
theorem ntil_of_phi {X Xq : S} (h : mX al X = X ^ 2 * Xq) : ntil al X = X ^ 6 * n2 al Xq := by
  simp only [ntil, n2, h]; ring

theorem htil_of_phi {X Y Xq Yq : S} (h : mX al X = X ^ 2 * Xq) (h' : ynum al X Y = X ^ 3 * Yq) :
    htil al X Y = X ^ 9 * hy al Xq Yq := by
  simp only [htil, ntil, hy, n2, h, h']; ring

end UniformTrisection
end VasiuICM
