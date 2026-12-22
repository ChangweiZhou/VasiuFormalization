import RequestProject.Vasiu.WeierstrassCubicTriplingPolynomials
import RequestProject.Vasiu.WeierstrassCubicZeroNegationChart

/-! # The actual degree-nine endomorphism of the homogeneous cubic ring

The displayed degree-nine polynomials define a coefficient-fixing algebra
endomorphism of the quotient by the literal equation
`Y²Z + a₁XYZ + a₃YZ² = X³`. The relation descends by the checked polynomial
identity, and the endomorphism sends degree `n` to degree `9 * n` and fixes
evaluation at `[0 : 1 : 0]`.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic.Tripling

open MvPolynomial

universe u
variable {A : Type u} [CommRing A]

/-- The literal Weierstrass equation to which the tripling formulas apply. -/
abbrev curve (a1 a3 : A) : WeierstrassCurve A := ⟨a1, 0, a3, 0, 0⟩

variable (a1 a3 : A)

/-- The actual homogeneous substitution in the three polynomial variables. -/
def triplingVariables : Fin 3 → PolynomialRing (A := A) :=
  ![HX a1 a3, HY a1 a3, HZ a1 a3]

/-- Substitution by the displayed degree-nine coordinate polynomials. -/
def triplingPolynomial : PolynomialRing (A := A) →ₐ[A] PolynomialRing (A := A) :=
  MvPolynomial.aeval (triplingVariables a1 a3)

@[simp] theorem triplingPolynomial_X (i : Fin 3) :
    triplingPolynomial a1 a3 (X i) = triplingVariables a1 a3 i :=
  MvPolynomial.aeval_X _ _

private theorem quotientMap_eq_aeval (W : WeierstrassCurve A) :
    quotientMap W = MvPolynomial.aeval (coord W) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [MvPolynomial.aeval_X, coord]

@[simp] theorem quotientMap_C (a : A) :
    quotientMap (curve a1 a3) (C a) =
      algebraMap A (CoordinateRing (curve a1 a3)) a :=
  (quotientMap (curve a1 a3)).commutes a

@[simp] theorem quotientMap_HX :
    quotientMap (curve a1 a3) (HX a1 a3) =
      hx (algebraMap A (CoordinateRing (curve a1 a3)) a1)
        (algebraMap A (CoordinateRing (curve a1 a3)) a3)
        (coord (curve a1 a3) 0) (coord (curve a1 a3) 1) (coord (curve a1 a3) 2) := by
  rw [quotientMap_eq_aeval]
  exact eval₂_HX _ _ _ _

@[simp] theorem quotientMap_HY :
    quotientMap (curve a1 a3) (HY a1 a3) =
      hy (algebraMap A (CoordinateRing (curve a1 a3)) a1)
        (algebraMap A (CoordinateRing (curve a1 a3)) a3)
        (coord (curve a1 a3) 0) (coord (curve a1 a3) 1) (coord (curve a1 a3) 2) := by
  rw [quotientMap_eq_aeval]
  exact eval₂_HY _ _ _ _

@[simp] theorem quotientMap_HZ :
    quotientMap (curve a1 a3) (HZ a1 a3) =
      hz (algebraMap A (CoordinateRing (curve a1 a3)) a1)
        (algebraMap A (CoordinateRing (curve a1 a3)) a3)
        (coord (curve a1 a3) 0) (coord (curve a1 a3) 1) (coord (curve a1 a3) 2) := by
  rw [quotientMap_eq_aeval]
  exact eval₂_HZ _ _ _ _

/-- The source cubic relation holds for the actual residue classes of its variables. -/
theorem coordinate_cubic_relation :
    coord (curve a1 a3) 1 ^ 2 * coord (curve a1 a3) 2 +
      algebraMap A (CoordinateRing (curve a1 a3)) a1 *
        coord (curve a1 a3) 0 * coord (curve a1 a3) 1 * coord (curve a1 a3) 2 +
      algebraMap A (CoordinateRing (curve a1 a3)) a3 *
        coord (curve a1 a3) 1 * coord (curve a1 a3) 2 ^ 2 =
      coord (curve a1 a3) 0 ^ 3 := by
  have h : quotientMap (curve a1 a3) (curve a1 a3).toProjective.polynomial = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  apply sub_eq_zero.mp
  simpa [WeierstrassCurve.Projective.polynomial, coord, curve] using! h

/-- The actual substitution kills the cubic in the actual quotient ring. -/
theorem triplingPolynomial_cubic :
    quotientMap (curve a1 a3)
      (triplingPolynomial a1 a3 (curve a1 a3).toProjective.polynomial) = 0 := by
  have h := cubic_relation
    (algebraMap A (CoordinateRing (curve a1 a3)) a1)
    (algebraMap A (CoordinateRing (curve a1 a3)) a3)
    (coord (curve a1 a3) 0) (coord (curve a1 a3) 1) (coord (curve a1 a3) 2)
    (coordinate_cubic_relation a1 a3)
  simpa [triplingPolynomial, triplingVariables,
    WeierstrassCurve.Projective.polynomial, curve] using sub_eq_zero.mpr h

/-- The induced, coefficient-fixing endomorphism of the homogeneous cubic ring. -/
def triplingCoordinateHom :
    CoordinateRing (curve a1 a3) →ₐ[A] CoordinateRing (curve a1 a3) :=
  Ideal.Quotient.liftₐ (cubicIdeal (curve a1 a3))
    ((quotientMap (curve a1 a3)).comp (triplingPolynomial a1 a3)) (by
      have h : cubicIdeal (curve a1 a3) ≤ RingHom.ker
          (((quotientMap (curve a1 a3)).comp (triplingPolynomial a1 a3)).toRingHom) := by
        change Ideal.span {(curve a1 a3).toProjective.polynomial} ≤ _
        rw [Ideal.span_le]
        intro p hp
        rcases Set.mem_singleton_iff.mp hp with rfl
        exact triplingPolynomial_cubic a1 a3
      exact fun _ hp => h hp)

@[simp] theorem triplingCoordinateHom_quotientMap (p : PolynomialRing (A := A)) :
    triplingCoordinateHom a1 a3 (quotientMap (curve a1 a3) p) =
      quotientMap (curve a1 a3) (triplingPolynomial a1 a3 p) := rfl

@[simp] theorem triplingCoordinateHom_coord (i : Fin 3) :
    triplingCoordinateHom a1 a3 (coord (curve a1 a3) i) =
      quotientMap (curve a1 a3) (triplingVariables a1 a3 i) := by
  simp only [coord, triplingCoordinateHom_quotientMap, triplingPolynomial_X]

@[simp] theorem triplingCoordinateHom_algebraMap (a : A) :
    triplingCoordinateHom a1 a3 (algebraMap A (CoordinateRing (curve a1 a3)) a) =
      algebraMap A (CoordinateRing (curve a1 a3)) a :=
  (triplingCoordinateHom a1 a3).commutes a

theorem triplingVariables_homogeneous (i : Fin 3) :
    (triplingVariables a1 a3 i).IsHomogeneous 9 := by
  fin_cases i
  · exact HX_homogeneous a1 a3
  · exact HY_homogeneous a1 a3
  · exact HZ_homogeneous a1 a3

/-- Polynomial substitution multiplies homogeneous degree by nine. -/
theorem triplingPolynomial_homogeneous {p : PolynomialRing (A := A)} {n : ℕ}
    (hp : p.IsHomogeneous n) :
    (triplingPolynomial a1 a3 p).IsHomogeneous (9 * n) :=
  hp.aeval (triplingVariables a1 a3) (triplingVariables_homogeneous a1 a3)

/-- The constructed quotient endomorphism has the degree scaling used on Proj charts. -/
theorem triplingCoordinate_mem_degree (n : ℕ) (a : CoordinateRing (curve a1 a3))
    (ha : a ∈ degree (curve a1 a3) n) :
    triplingCoordinateHom a1 a3 a ∈ degree (curve a1 a3) (9 * n) := by
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp ha
  exact Submodule.mem_map.mpr
    ⟨triplingPolynomial a1 a3 p, triplingPolynomial_homogeneous a1 a3 hp, rfl⟩

@[simp] theorem eval_zero_triplingVariables (i : Fin 3) :
    MvPolynomial.eval₂Hom (RingHom.id A) ![0, 1, 0]
      (triplingVariables a1 a3 i) = (![0, 1, 0] : Fin 3 → A) i := by
  fin_cases i <;> simp [triplingVariables, MvPolynomial.coe_eval₂Hom]

/-- Evaluation at the zero point is fixed already on the polynomial ring. -/
theorem eval_zero_comp_triplingPolynomial :
    (MvPolynomial.eval₂Hom (RingHom.id A) ![0, 1, 0]).comp
      (triplingPolynomial a1 a3).toRingHom =
      MvPolynomial.eval₂Hom (RingHom.id A) ![0, 1, 0] := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [triplingPolynomial]
  · intro i
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, triplingPolynomial_X, MvPolynomial.eval₂Hom_X']
    exact eval_zero_triplingVariables a1 a3 i

/-- The actual quotient map fixes the already constructed zero-point evaluator. -/
theorem zeroCoordinateEvaluation_triplingCoordinateHom (a : CoordinateRing (curve a1 a3)) :
    zeroCoordinateEvaluation (curve a1 a3) (triplingCoordinateHom a1 a3 a) =
      zeroCoordinateEvaluation (curve a1 a3) a := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  change zeroCoordinateEvaluation (curve a1 a3)
      (triplingCoordinateHom a1 a3 (quotientMap (curve a1 a3) p)) =
      zeroCoordinateEvaluation (curve a1 a3) (quotientMap (curve a1 a3) p)
  rw [triplingCoordinateHom_quotientMap, zeroCoordinateEvaluation_quotientMap,
    zeroCoordinateEvaluation_quotientMap]
  exact DFunLike.congr_fun (eval_zero_comp_triplingPolynomial a1 a3) p

theorem zeroCoordinateEvaluation_comp_triplingCoordinateHom :
    (zeroCoordinateEvaluation (curve a1 a3)).comp (triplingCoordinateHom a1 a3).toRingHom =
      zeroCoordinateEvaluation (curve a1 a3) := by
  apply RingHom.ext
  intro a
  exact zeroCoordinateEvaluation_triplingCoordinateHom a1 a3 a

/-- The literal input specializes definitionally to the existing universal curve. -/
theorem curve_universalCurve (R : Type) [CommRing R] :
    curve (StandardModularIntegralLevelThree.a1Coord R)
      (StandardModularIntegralLevelThree.a3Coord R) =
      StandardModularIntegralLevelThree.universalCurve R := rfl

end VasiuICM.WeierstrassCubic.Tripling

#print axioms VasiuICM.WeierstrassCubic.Tripling.triplingCoordinateHom
#print axioms VasiuICM.WeierstrassCubic.Tripling.triplingCoordinate_mem_degree
#print axioms VasiuICM.WeierstrassCubic.Tripling.zeroCoordinateEvaluation_comp_triplingCoordinateHom
