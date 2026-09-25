import RequestProject.Foundations.KummerNormalForm

/-!
# Level nine over integral level three: explicit data and kernel-checked identities

Iteration 2, track B (`docs/ITERATION_02_LOG.md`): the explicit cover `Y(9) → Y(3)`.

## The setting

On the integral level-three model the universal curve is `E : y² + a₁xy + a₃y = x³` with
`a₁ = 3c - 1`, `a₃ = (ω - 1)c² + (ω + 2)c/3` (`ω` a primitive cube root of unity, `c` the
coordinate), and the level-three basis `T = (0, 0)`, `Q₀ = (c, (1 - ω)c/3)`.  The cusps are
`c = 0`, `e := 3c + ω² = 0`, `f := 3c - ω = 0` (and `c = ∞`); `3`, `c`, `e`, `f` are units.

The points `P` with `3P = T` form a torsor under `E[3] ≅ μ₃²`; by Kummer theory they are
rational over the cube roots `u`, `v` of

* `κ_u = (ω - 1)c²`, `κ_v = -9ωc²e²` (point `P`, target `T`),
* `κ_u = 9(ω + 2)c f`, `κ_v = 9(ω - 1)c` (point `Q`, target `Q₀`).

The coordinates were found with PARI/GP (Lagrange resolvents of the trisection field over the
Galois group `E[3]`) and are recorded here as literal normal forms, **scaled** by
`λ = 27 c e` so that all data are polynomial: `x = X/λ²`, `y = Y/λ³`.  `Xn`, `Dn`, `Zn`
are polynomial inverses of `X`, of the tangent denominator `D = 2Y + A₁X + A₃`, and of
`X - X(Q₀)`, up to the units `Kx`, `Kd`, `Kz` (monomials in `3, c, e, f`).

## What is checked here

Every identity is verified by kernel evaluation of normal forms (`decide +kernel`, via
`RequestProject/Foundations/KummerNormalForm.lean`) and then transported to an arbitrary
commutative ring in which `ω² + ω + 1 = 0`, `u³ = κ_u`, `v³ = κ_v` hold:

* `onCurve`: `Y² + A₁XY + A₃Y = X³` (with `A₁ = λa₁`, `A₃ = λ³a₃`);
* `xinv`, `tinv`, `zinv`: `X·Xn = Kx`, `D·Dn = Kd`, `(X - X(Q₀))·Zn = Kz`;
* `dblX`, `dblY`: the doubling of the point equals the chord sum `T - P` (resp. `Q₀ - Q`),
  i.e. `3P = T` (resp. `3Q = Q₀`), in cleared-denominator form;
* `eqTx`, `eqTy`, `eqQx`, `eqQy`: Galois equivariance, `P(ωu, v) = P + T` and
  `P(u, ωv) = P + Q₀` (same for `Q`), in cleared-denominator form.

The field-level group-law statements are derived from these in
`StandardModularLevelNineMarking`.
-/

set_option linter.unusedSimpArgs false

namespace VasiuICM
namespace StandardModularLevelNine

open KummerNormalForm

noncomputable section

/-! ## Constants -/

/-- An integer constant. -/
def zc (n : Int) : ZW := ⟨[n], []⟩
/-- `ω`. -/
def zW : ZW := ⟨[], [1]⟩
/-- `c`. -/
def zC : ZW := ⟨[0, 1], []⟩

/-- Powers. -/
def zpow (a : ZW) : Nat → ZW
  | 0 => zc 1
  | n + 1 => ZW.mul (zpow a n) a

/-- `e = 3c + ω²`. -/
def zE : ZW := ZW.add (ZW.mul (zc 3) zC) (ZW.mul zW zW)
/-- `f = 3c - ω`. -/
def zF : ZW := ZW.add (ZW.mul (zc 3) zC) (ZW.neg zW)

/-- The unit `3^k c^a e^b f^g`. -/
def unitMonomial (k a b g : Nat) : ZW :=
  ZW.mul (ZW.mul (ZW.mul (zpow (zc 3) k) (zpow zC a)) (zpow zE b)) (zpow zF g)

/-- The scaling factor `λ = 27 c e`. -/
def zLam : ZW := ZW.mul (ZW.mul (zc 27) zC) zE
/-- `λ³ / 3 = 3⁸ c³ e³`. -/
def zLam3d3 : ZW := ZW.mul (ZW.mul (zc 6561) (zpow zC 3)) (zpow zE 3)
/-- `A₁ = λ a₁ = λ (3c - 1)`. -/
def zA1 : ZW := ZW.mul zLam (ZW.add (ZW.mul (zc 3) zC) (zc (-1)))
/-- `A₃ = λ³ a₃ = λ³ (ω - 1) c² + (λ³/3)(ω + 2) c`. -/
def zA3 : ZW :=
  ZW.add (ZW.mul (zpow zLam 3) (ZW.mul (ZW.add zW (zc (-1))) (zpow zC 2)))
    (ZW.mul zLam3d3 (ZW.mul (ZW.add zW (zc 2)) zC))
/-- `X(Q₀) = λ² c`. -/
def zXq0 : ZW := ZW.mul (zpow zLam 2) zC
/-- `Y(Q₀) = λ³ (1 - ω) c / 3`. -/
def zYq0 : ZW := ZW.mul zLam3d3 (ZW.mul (ZW.add (zc 1) (ZW.neg zW)) zC)

/-- `κ_u = (ω - 1) c²` for the point `P`. -/
def kuP : ZW := ZW.mul (ZW.add zW (zc (-1))) (zpow zC 2)
/-- `κ_v = -9 ω c² e²` for the point `P`. -/
def kvP : ZW := ZW.mul (ZW.mul (ZW.mul (zc (-9)) zW) (zpow zC 2)) (zpow zE 2)
/-- `κ_u = 9 (ω + 2) c f` for the point `Q`. -/
def kuQ : ZW := ZW.mul (ZW.mul (ZW.mul (zc 9) (ZW.add zW (zc 2))) zC) zF
/-- `κ_v = 9 (ω - 1) c` for the point `Q`. -/
def kvQ : ZW := ZW.mul (ZW.mul (zc 9) (ZW.add zW (zc (-1)))) zC

theorem zc_eval {S : Type*} [CommRing S] (w x : S) (n : Int) : (zc n).eval w x = n := by
  simp [zc, ZW.eval]

/-! ## Literal normal forms -/

/-- Point `P`: `X = λ² x`. -/
def XP : KV :=
  ⟨⟨[], []⟩, ⟨[0, 0, 0, -1458, 2187], [0, 0, 243, -1458]⟩, ⟨[0, -27, 243, -486], [0, -54, 243, -243]⟩, ⟨[0, 0, 243, 0, -6561, 6561], [0, 0, 0, 2187, -6561]⟩, ⟨[0, 0, -486, 729], [0, 81, -486]⟩, ⟨[0, 0, -243], [0, 81, -243]⟩, ⟨[0, 81, 729, -4374, 2187], [0, -81, 1458, -2187, -2187]⟩, ⟨[0, 81, 486, -1458], [0, -81, 972, -729]⟩, ⟨[27, -162], [54, -81]⟩⟩

/-- Point `P`: `Y = λ³ y`. -/
def YP : KV :=
  ⟨⟨[0, 0, 0, 0, 13122, -78732, -354294, 1417176, -531441], [0, 0, 0, 0, 6561, 78732, -708588, 708588, 531441]⟩, ⟨[], []⟩, ⟨[], []⟩, ⟨[0, 0, 0, 6561, 0, -354294, 708588], [0, 0, 0, 0, 78732, -354294, 0, 531441]⟩, ⟨[0, 0, 0, 6561, 0, -177147, 177147], [0, 0, 0, 0, 59049, -177147]⟩, ⟨[0, 0, -2187, 0, 59049, -59049], [0, 0, 0, -19683, 59049]⟩, ⟨[0, 0, 0, -6561, 157464, -354294, -708588, 1062882], [0, 0, 0, -13122, 78732, 354294, -1417176, 531441]⟩, ⟨[0, 0, 4374, -19683, -59049, 118098], [0, 0, 2187, 19683, -118098, 59049]⟩, ⟨[0, -1458, 6561, 19683, -39366], [0, -729, -6561, 39366, -19683]⟩⟩

/-- Point `P`: `Xn` with `X · Xn = Kx`. -/
def XnP : KV :=
  ⟨⟨[0, 0, 3, -27, 54], [0, 0, 6, -27, 27]⟩, ⟨[], []⟩, ⟨[], []⟩, ⟨[0, 0, -9], [0, 0, 0, -27]⟩, ⟨[0, 3], [0, 0, 9]⟩, ⟨[], [1]⟩, ⟨[0, 6, -9], [0, 3, 9]⟩, ⟨[-2, 3], [-1, -3]⟩, ⟨[-2], [-1]⟩⟩

/-- Point `P`: `Dn` with `D · Dn = Kd`. -/
def DnP : KV :=
  ⟨⟨[0, 0, 0, 6, 0, -54], [0, 0, 0, 3, 27, -27]⟩, ⟨[0, 0, -3, 0, 27], [0, 0, 0, -9, 27]⟩, ⟨[], []⟩, ⟨[0, 0, -3, 27], [0, 0, -6, 9, 27]⟩, ⟨[], [0, 0, -3, -9]⟩, ⟨[0, 1, -3], [0, 1, 3]⟩, ⟨[0, 0, 3, 36, -81], [0, 0, -3, 45]⟩, ⟨[0, -1, -3], [0, 1, 3]⟩, ⟨[0, 2], [-1, 1]⟩⟩

/-- Point `P`: `Zn` with `(X - X(Q₀)) · Zn = Kz`. -/
def ZnP : KV :=
  ⟨⟨[0, 0, 6, 9, -27], [0, 0, 3, 18, 27]⟩, ⟨[], []⟩, ⟨[0, 1], [0, 2]⟩, ⟨[], []⟩, ⟨[0, 0, -9], [0, 3, -9]⟩, ⟨[1], [1]⟩, ⟨[], []⟩, ⟨[-1, -3], [1, -6]⟩, ⟨[1], [-1]⟩⟩

/-- Point `P`: the tangent slope numerator (`μ = Mμ/(λ Kμ)`). -/
def MmuP : KV :=
  ⟨⟨[0, 0, -9, 54, -81], [0, 0, -9, 27]⟩, ⟨[], []⟩, ⟨[0, -6], [0, -3]⟩, ⟨[0, 0, -18, 27], [0, 0, -9, -27]⟩, ⟨[0, 6, -9], [0, 3, 9]⟩, ⟨[-1], [1]⟩, ⟨[0, 0, 27], [0, -9, 27]⟩, ⟨[0, -9], [3, -9]⟩, ⟨[], [3]⟩⟩

/-- Point `P`: the chord slope numerator (`ℓ = Mℓ/(λ Kℓ)`). -/
def MellP : KV :=
  ⟨⟨[0, 0, -9, 54, -81], [0, 0, -9, 27]⟩, ⟨[], []⟩, ⟨[], []⟩, ⟨[0, 0, 9, -54], [0, 0, 18, -27]⟩, ⟨[0, -3, 18], [0, -6, 9]⟩, ⟨[2], [1]⟩, ⟨[0, 9, -27], [0, 9]⟩, ⟨[-3, 9], [-3]⟩, ⟨[-3], [-3]⟩⟩

/-- Point `P`: `λ² x(2P)`. -/
def XdblP : KV :=
  ⟨⟨[], []⟩, ⟨[0, 0, 0, -1458, 2187], [0, 0, 243, -1458]⟩, ⟨[0, -27, 243, -486], [0, -54, 243, -243]⟩, ⟨[0, 0, -243, 2187, 0, -6561], [0, 0, -243, 0, 6561, -6561]⟩, ⟨[0, 81, 0, -729], [0, 0, 486, -729]⟩, ⟨[0, 81], [0, 0, 243]⟩, ⟨[0, 81, -1458, 2187, 2187], [0, 162, -729, -2187, 4374]⟩, ⟨[0, 81, -972, 729], [0, 162, -486, -729]⟩, ⟨[-54, 81], [-27, -81]⟩⟩

/-- Point `P`: `λ³ ·` (the `negAddY` of the doubling). -/
def YdblP : KV :=
  ⟨⟨[0, 0, 0, 0, 13122, -78732, -354294, 1417176, -531441], [0, 0, 0, 0, 6561, 78732, -708588, 708588, 531441]⟩, ⟨[], []⟩, ⟨[], []⟩, ⟨[0, 0, 0, -6561, 78732, 0, -708588, 531441], [0, 0, 0, -6561, 0, 354294, -708588]⟩, ⟨[0, 0, 0, -6561, 59049, 0, -177147], [0, 0, 0, -6561, 0, 177147, -177147]⟩, ⟨[0, 0, 2187, -19683, 0, 59049], [0, 0, 2187, 0, -59049, 59049]⟩, ⟨[0, 0, 0, 13122, -78732, -354294, 1417176, -531441], [0, 0, 0, 6561, 78732, -708588, 708588, 531441]⟩, ⟨[0, 0, -2187, -19683, 118098, -59049], [0, 0, 2187, -39366, 59049, 59049]⟩, ⟨[0, 729, 6561, -39366, 19683], [0, -729, 13122, -19683, -19683]⟩⟩

/-- Point `P`: the unit `Kx = 3^8 c^5 e^4 f^0`. -/
def KxP : ZW := unitMonomial 8 5 4 0

/-- Point `P`: the unit `Kd = 3^11 c^7 e^5 f^1`. -/
def KdP : ZW := unitMonomial 11 7 5 1

/-- Point `P`: the unit `Kz = 3^8 c^5 e^3 f^1`. -/
def KzP : ZW := unitMonomial 8 5 3 1

/-- Point `P`: the unit `Kmu = 3^0 c^1 e^0 f^0`. -/
def KmuP : ZW := unitMonomial 0 1 0 0

/-- Point `P`: the unit `Kell = 3^0 c^1 e^0 f^0`. -/
def KellP : ZW := unitMonomial 0 1 0 0

/-- Point `Q`: `X = λ² x`. -/
def XQ : KV :=
  ⟨⟨[0, 0, 0, 0, -4374, 6561], [0, 0, 0, 729, -4374]⟩, ⟨[0, 0, 81, -486, -1458, 2187], [0, 0, 81, 243, -2187]⟩, ⟨[0, 0, 27, 324, -972, -729], [0, 0, -27, 405, 243, -1458]⟩, ⟨[0, 0, 0, -486, -729, 2187], [0, 0, 81, -243, -1458]⟩, ⟨[0, 0, 27, -324, 243], [0, 0, 54, -162, -243]⟩, ⟨[0, 0, 27, 0, -243], [0, 0, 0, 162, -243]⟩, ⟨[0, 0, 0, -486, 729], [0, 0, 81, -486]⟩, ⟨[0, 0, 27, -162], [0, 0, 27, 0, -243]⟩, ⟨[0, 6, -18, -27], [0, 3, 18, -54]⟩⟩

/-- Point `Q`: `Y = λ³ y`. -/
def YQ : KV :=
  ⟨⟨[0, 0, 0, 0, 13122, 157464, -885735, -177147, 1062882], [0, 0, 0, 0, -13122, 255879, -177147, -1417176, 531441]⟩, ⟨[0, 0, 0, 0, 19683, 0, 0, -531441], [0, 0, 0, -2187, 13122, 39366, 118098, -177147, -531441]⟩, ⟨[0, 0, 0, -2187, 19683, 59049, -236196], [0, 0, 0, -2187, -6561, 118098, -59049, -177147]⟩, ⟨[0, 0, 0, 2187, 6561, -59049, -118098, 177147], [0, 0, 0, 0, 19683, 0, -177147]⟩, ⟨[0, 0, 0, 0, 21870, -39366, -118098, 59049], [0, 0, 0, -2187, 17496, 39366, -118098, -59049]⟩, ⟨[0, 0, 0, -1458, 13122, 19683, -98415], [0, 0, 0, -1458, -2187, 59049, -39366, -59049]⟩, ⟨[0, 0, 0, 2187, 0, -59049, 59049], [0, 0, 0, 0, 19683, -59049]⟩, ⟨[0, 0, 0, 0, 13122, -39366], [0, 0, 0, -1458, 13122, 0, -39366]⟩, ⟨[0, 0, -81, 1215, 2187, -8748, -6561], [0, 0, -162, 243, 4374, 2187, -13122]⟩⟩

/-- Point `Q`: `Xn` with `X · Xn = Kx`. -/
def XnQ : KV :=
  ⟨⟨[0, -54, 162], [0, -27, 81]⟩, ⟨[], []⟩, ⟨[], []⟩, ⟨[], [0, -27]⟩, ⟨[0, -18], [0, -9]⟩, ⟨[-3], [-3]⟩, ⟨[], []⟩, ⟨[3], [3]⟩, ⟨[2], [1]⟩⟩

/-- Point `Q`: `Dn` with `D · Dn = Kd`. -/
def DnQ : KV :=
  ⟨⟨[0, -27, -243, 243], [0, 27, -243, -243]⟩, ⟨[0, 27, 162, -243], [0, 0, 243, 243]⟩, ⟨[-9, -36, 27], [0, -45, -27]⟩, ⟨[], []⟩, ⟨[9, 36, -27], [0, 45, 27]⟩, ⟨[-3, -18, 27], [0, -27, -27]⟩, ⟨[-9, -27], [0, -27, -81]⟩, ⟨[3, -9], []⟩, ⟨[-1, 3], [1, -3]⟩⟩

/-- Point `Q`: `Zn` with `(X - X(Q₀)) · Zn = Kz`. -/
def ZnQ : KV :=
  ⟨⟨[0, -27, -81], [0, 27, 81]⟩, ⟨[0, 27], []⟩, ⟨[0, -9], [0, 9]⟩, ⟨[], []⟩, ⟨[0, 9], [0, -9]⟩, ⟨[-3], []⟩, ⟨[], []⟩, ⟨[3], []⟩, ⟨[-1], [1]⟩⟩

/-- Point `Q`: the tangent slope numerator (`μ = Mμ/(λ Kμ)`). -/
def MmuQ : KV :=
  ⟨⟨[0, -54, 243, -243], [0, -54, 81]⟩, ⟨[0, -9, -27], [0, 9, -54]⟩, ⟨[0, -9], [0, 0, -27]⟩, ⟨[0, -27, 81], [0, -27]⟩, ⟨[0, 0, -27], [0, 9, -27]⟩, ⟨[-2, 3], [-1, -3]⟩, ⟨[], []⟩, ⟨[-1, -3], [1, -6]⟩, ⟨[-1], [0, -3]⟩⟩

/-- Point `Q`: the chord slope numerator (`ℓ = Mℓ/(λ Kℓ)`). -/
def MellQ : KV :=
  ⟨⟨[0, -54, 243, -243], [0, -54, 81]⟩, ⟨[0, 18, -27], [0, 9, 27]⟩, ⟨[0, 0, 27], [0, -9, 27]⟩, ⟨[], []⟩, ⟨[0, 9], [0, 0, 27]⟩, ⟨[1, 3], [-1, 6]⟩, ⟨[], []⟩, ⟨[2, -3], [1, 3]⟩, ⟨[0, 3], [-1, 3]⟩⟩

/-- Point `Q`: `λ² x(2P)`. -/
def XdblQ : KV :=
  ⟨⟨[0, 0, 0, 0, -4374, 6561], [0, 0, 0, 729, -4374]⟩, ⟨[0, 0, 0, 729, -729, -2187], [0, 0, -81, 486, 1458, -2187]⟩, ⟨[0, 0, 27, -405, -243, 1458], [0, 0, 54, -81, -1215, 729]⟩, ⟨[0, 0, 0, -486, -729, 2187], [0, 0, 81, -243, -1458]⟩, ⟨[0, 0, 27, 162, -486], [0, 0, -27, 324, -243]⟩, ⟨[0, 0, 0, -162, 243], [0, 0, 27, -162]⟩, ⟨[0, 0, 0, -486, 729], [0, 0, 81, -486]⟩, ⟨[0, 0, 0, 162, -243], [0, 0, -27, 162]⟩, ⟨[0, -3, -18, 54], [0, 3, -36, 27]⟩⟩

/-- Point `Q`: `λ³ ·` (the `negAddY` of the doubling). -/
def YdblQ : KV :=
  ⟨⟨[0, 0, 0, 0, 13122, 157464, -885735, -177147, 1062882], [0, 0, 0, 0, -13122, 255879, -177147, -1417176, 531441]⟩, ⟨[0, 0, 0, -2187, -6561, 39366, 118098, 354294, -531441], [0, 0, 0, 0, -19683, 0, 0, 531441]⟩, ⟨[0, 0, 0, 2187, 6561, -118098, 59049, 177147], [0, 0, 0, 0, 26244, -59049, -177147, 177147]⟩, ⟨[0, 0, 0, 2187, 6561, -59049, -118098, 177147], [0, 0, 0, 0, 19683, 0, -177147]⟩, ⟨[0, 0, 0, -2187, -4374, 78732, 0, -118098], [0, 0, 0, 0, -21870, 39366, 118098, -59049]⟩, ⟨[0, 0, 0, 1458, 2187, -59049, 39366, 59049], [0, 0, 0, 0, 15309, -39366, -59049, 59049]⟩, ⟨[0, 0, 0, 2187, 0, -59049, 59049], [0, 0, 0, 0, 19683, -59049]⟩, ⟨[0, 0, 0, -1458, 0, 39366, -39366], [0, 0, 0, 0, -13122, 39366]⟩, ⟨[0, 0, 162, -243, -4374, -2187, 13122], [0, 0, 81, 972, -2187, -10935, 6561]⟩⟩

/-- Point `Q`: the unit `Kx = 3^10 c^4 e^3 f^0`. -/
def KxQ : ZW := unitMonomial 10 4 3 0

/-- Point `Q`: the unit `Kd = 3^13 c^5 e^4 f^2`. -/
def KdQ : ZW := unitMonomial 13 5 4 2

/-- Point `Q`: the unit `Kz = 3^10 c^4 e^2 f^1`. -/
def KzQ : ZW := unitMonomial 10 4 2 1

/-- Point `Q`: the unit `Kmu = 3^1 c^0 e^0 f^0`. -/
def KmuQ : ZW := unitMonomial 1 0 0 0

/-- Point `Q`: the unit `Kell = 3^1 c^0 e^0 f^0`. -/
def KellQ : ZW := unitMonomial 1 0 0 0

end

end StandardModularLevelNine
end VasiuICM

/-! ## Soundness check -/

