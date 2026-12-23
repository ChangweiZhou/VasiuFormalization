import RequestProject.Vasiu.StandardModularToricTargetPrimeToPLevel

/-!
# The represented `𝔾ₘ`-points as honest units

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.2.7(3): the *toric-part replacement*, in which the
  target Shimura pair is enlarged by a torus factor `𝔾ₘ`; the toric factor
  contributes to the Shimura variety only through the idele class set
  `ℚ^× \ 𝔸_f^× / H^{tor}`.
* `Vasiu_integral_models_streamlined.tex`, §8.1: the same toric target.

The represented `A`-points of `𝔾ₘ` are the `ℚ`-algebra homomorphisms
`ℚ[T,T⁻¹] →ₐ A`, and the toric levels of the production are stated in terms of
the two coordinate values `g(T)` and `g(T⁻¹)`.  This module identifies that
data with the actual unit group `Aˣ`:

* `unitOfPoint` — the unit `g(T)` of `A` attached to a point, with inverse
  `g(T⁻¹)`, as an actual monoid homomorphism;
* `pointOfUnit` — the point attached to a unit;
* `unitOfPoint_pointOfUnit` — the two are mutually inverse in the direction
  needed by the class-set argument;
* `unitOfPoint_mapAlg` — naturality in the coefficient algebra, which is what
  transports a global unit to its finite-adelic and away-from-`p` coordinates.

Nothing here is specific to the adeles; the arithmetic input is in
`StandardModularIdeleFactorization` and `StandardModularToricClassSet`.
-/

noncomputable section

namespace VasiuICM
namespace StandardModularMultiplicativePoints

open AffineGroupHopf LaurentPolynomial

variable {A : Type} [CommRing A] [Algebra ℚ A]
variable {B : Type} [CommRing B] [Algebra ℚ B]

theorem point_T_mul_T_neg (g : (multiplicativeGroup ℚ).Points A) :
    g (T 1) * g (T (-1)) = 1 := by
  have h : (Points.toAlgHom g) (T 1 * T (-1)) =
      (Points.toAlgHom g) (T 1) * (Points.toAlgHom g) (T (-1)) := map_mul _ _ _
  have hT : (T 1 * T (-1) : LaurentPolynomial ℚ) = 1 := by
    rw [← T_add]
    norm_num
  rw [hT, map_one] at h
  exact h.symm

/-- **The unit attached to an `A`-point of `𝔾ₘ`**: its value at the coordinate
`T`, whose inverse is its value at `T⁻¹`. -/
def unitOfPoint (g : (multiplicativeGroup ℚ).Points A) : Aˣ where
  val := g (T 1)
  inv := g (T (-1))
  val_inv := point_T_mul_T_neg g
  inv_val := by rw [mul_comm]; exact point_T_mul_T_neg g

@[simp] theorem unitOfPoint_val (g : (multiplicativeGroup ℚ).Points A) :
    (unitOfPoint g : A) = g (T 1) := rfl

@[simp] theorem unitOfPoint_inv (g : (multiplicativeGroup ℚ).Points A) :
    (((unitOfPoint g)⁻¹ : Aˣ) : A) = g (T (-1)) := rfl

theorem unitOfPoint_mul (g h : (multiplicativeGroup ℚ).Points A) :
    unitOfPoint (g * h) = unitOfPoint g * unitOfPoint h := by
  apply Units.ext
  change (g * h) (T 1) = g (T 1) * h (T 1)
  rw [AffineGroupHopf.Points.mul_apply]
  erw [LaurentPolynomial.comul_T]
  rfl

theorem unitOfPoint_one :
    unitOfPoint (1 : (multiplicativeGroup ℚ).Points A) = 1 := by
  apply Units.ext
  change (1 : (multiplicativeGroup ℚ).Points A) (T 1) = 1
  rw [AffineGroupHopf.Points.one_apply]
  erw [LaurentPolynomial.counit_T]
  simp

/-- **The represented `𝔾ₘ`-points form the unit group of `A`**, as an actual
monoid homomorphism. -/
def unitOfPointHom : (multiplicativeGroup ℚ).Points A →* Aˣ where
  toFun := unitOfPoint
  map_one' := unitOfPoint_one
  map_mul' := unitOfPoint_mul

@[simp] theorem unitOfPointHom_apply (g : (multiplicativeGroup ℚ).Points A) :
    unitOfPointHom g = unitOfPoint g := rfl

theorem unitOfPoint_inv_point (g : (multiplicativeGroup ℚ).Points A) :
    unitOfPoint g⁻¹ = (unitOfPoint g)⁻¹ :=
  map_inv unitOfPointHom g

/-- **The `A`-point of `𝔾ₘ` attached to a unit of `A`.** -/
def pointOfUnit (u : Aˣ) : (multiplicativeGroup ℚ).Points A :=
  AffineGroupHopf.Points.ofAlgHom
    (AddMonoidAlgebra.lift ℚ A ℤ ((Units.coeHom A).comp (zpowersHom Aˣ u)))

theorem pointOfUnit_T (u : Aˣ) (n : ℤ) : pointOfUnit u (T n) = ((u ^ n : Aˣ) : A) := by
  change (AddMonoidAlgebra.lift ℚ A ℤ ((Units.coeHom A).comp (zpowersHom Aˣ u)))
    (AddMonoidAlgebra.single n (1 : ℚ)) = _
  rw [AddMonoidAlgebra.lift_single]
  simp

@[simp] theorem unitOfPoint_pointOfUnit (u : Aˣ) : unitOfPoint (pointOfUnit u) = u := by
  apply Units.ext
  change pointOfUnit u (T 1) = (u : A)
  rw [pointOfUnit_T]
  simp

/-- The unit attached to a point at the coordinate `T^n`. -/
def unitAtT (g : (multiplicativeGroup ℚ).Points A) (n : ℤ) : Aˣ where
  val := g (T n)
  inv := g (T (-n))
  val_inv := by
    have h : (Points.toAlgHom g) (T n * T (-n)) =
        (Points.toAlgHom g) (T n) * (Points.toAlgHom g) (T (-n)) := map_mul _ _ _
    have hT : (T n * T (-n) : LaurentPolynomial ℚ) = 1 := by
      rw [← T_add]
      simp
    rw [hT, map_one] at h
    exact h.symm
  inv_val := by
    have h : (Points.toAlgHom g) (T (-n) * T n) =
        (Points.toAlgHom g) (T (-n)) * (Points.toAlgHom g) (T n) := map_mul _ _ _
    have hT : (T (-n) * T n : LaurentPolynomial ℚ) = 1 := by
      rw [← T_add]
      simp
    rw [hT, map_one] at h
    exact h.symm

@[simp] theorem unitAtT_val (g : (multiplicativeGroup ℚ).Points A) (n : ℤ) :
    (unitAtT g n : A) = g (T n) := rfl

theorem unitAtT_one (g : (multiplicativeGroup ℚ).Points A) :
    unitAtT g 1 = unitOfPoint g := rfl

theorem unitAtT_eq_zpow (g : (multiplicativeGroup ℚ).Points A) (n : ℤ) :
    unitAtT g n = unitOfPoint g ^ n := by
  induction n using Int.induction_on with
  | zero =>
      apply Units.ext
      rw [zpow_zero]
      show g (T 0) = ((1 : Aˣ) : A)
      rw [show (T 0 : LaurentPolynomial ℚ) = 1 from T_zero]
      exact map_one (Points.toAlgHom g)
  | succ n ih =>
      apply Units.ext
      rw [zpow_add_one]
      have hmul : g (T (n : ℤ) * T 1) = g (T (n : ℤ)) * g (T 1) :=
        map_mul (Points.toAlgHom g) _ _
      have hstep : g (T (n : ℤ)) = ((unitOfPoint g ^ (n : ℤ) : Aˣ) : A) :=
        congrArg (fun u : Aˣ => (u : A)) ih
      show g (T ((n : ℤ) + 1)) =
        ((unitOfPoint g ^ (n : ℤ) : Aˣ) : A) * ((unitOfPoint g : Aˣ) : A)
      rw [show (T ((n : ℤ) + 1) : LaurentPolynomial ℚ) = T (n : ℤ) * T 1 from T_add _ _,
        hmul, hstep]
      rfl
  | pred n ih =>
      apply Units.ext
      rw [zpow_sub_one]
      have hmul : g (T (-(n : ℤ)) * T (-1)) = g (T (-(n : ℤ))) * g (T (-1)) :=
        map_mul (Points.toAlgHom g) _ _
      have hstep : g (T (-(n : ℤ))) = ((unitOfPoint g ^ (-(n : ℤ)) : Aˣ) : A) :=
        congrArg (fun u : Aˣ => (u : A)) ih
      show g (T (-(n : ℤ) - 1)) =
        ((unitOfPoint g ^ (-(n : ℤ)) : Aˣ) : A) * (((unitOfPoint g)⁻¹ : Aˣ) : A)
      rw [show (T (-(n : ℤ) - 1) : LaurentPolynomial ℚ) = T (-(n : ℤ)) * T (-1) by
          rw [← T_add]; ring_nf,
        hmul, hstep]
      rfl

theorem point_T_eq_zpow (g : (multiplicativeGroup ℚ).Points A) (n : ℤ) :
    g (T n) = ((unitOfPoint g ^ n : Aˣ) : A) :=
  congrArg (fun u : Aˣ => (u : A)) (unitAtT_eq_zpow g n)

/-- **A point of `𝔾ₘ` is determined by its unit.** -/
theorem unitOfPoint_injective :
    Function.Injective (unitOfPoint : (multiplicativeGroup ℚ).Points A → Aˣ) := by
  intro g h hgh
  apply AffineGroupHopf.Points.toAlgHom_injective
  refine AddMonoidAlgebra.algHom_ext ?_ (Subsingleton.elim _ _) -- Mathlib v4.34: base-ring part split off
  intro n
  show g (T n) = h (T n)
  rw [point_T_eq_zpow, point_T_eq_zpow, hgh]

/-- The represented point group of `𝔾ₘ` is commutative. -/
theorem points_mul_comm (g h : (multiplicativeGroup ℚ).Points A) : g * h = h * g := by
  apply unitOfPoint_injective
  rw [unitOfPoint_mul, unitOfPoint_mul, mul_comm]

/-- Naturality of the unit coordinate in the coefficient algebra: transporting
a point along `φ : A →ₐ[ℚ] B` transports its unit along `φ`. -/
theorem unitOfPoint_mapAlg (φ : A →ₐ[ℚ] B) (g : (multiplicativeGroup ℚ).Points A) :
    unitOfPoint (AffineGroupHopf.Points.mapAlg (multiplicativeGroup ℚ) φ g) =
      Units.map (φ : A →* B) (unitOfPoint g) := by
  apply Units.ext
  rfl

end StandardModularMultiplicativePoints
end VasiuICM
