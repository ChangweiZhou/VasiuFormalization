import RequestProject.Vasiu.WeierstrassCubicBase
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Pure scaling of the actual homogeneous Weierstrass quotient

For the admissible change `(u,0,0,0)`, the substitution
`(X,Y,Z) ↦ (u² X,u³ Y,Z)` identifies the homogeneous coordinate rings of
the original and transformed equations. Both directions preserve every
homogeneous degree and fix the coefficient ring.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open MvPolynomial

universe u
variable {A : Type u} [CommRing A]

/-- The pure scaling admissible change of variables. -/
def scalingChange (u : Aˣ) : WeierstrassCurve.VariableChange A := ⟨u, 0, 0, 0⟩

/-- The actual scaled Weierstrass equation. -/
def scalingCurve (W : WeierstrassCurve A) (u : Aˣ) : WeierstrassCurve A :=
  scalingChange u • W

def scalingVariables (u : Aˣ) : Fin 3 → PolynomialRing (A := A) :=
  ![C ((u : A) ^ 2) * X 0, C ((u : A) ^ 3) * X 1, X 2]

def scalingPolynomial (u : Aˣ) :
    PolynomialRing (A := A) →ₐ[A] PolynomialRing (A := A) :=
  MvPolynomial.aeval (scalingVariables u)

theorem scalingPolynomial_mul (u v : Aˣ) :
    (scalingPolynomial u).comp (scalingPolynomial v) = scalingPolynomial (u * v) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [scalingPolynomial, scalingVariables, mul_pow] <;> ring

@[simp] theorem scalingPolynomial_one :
    scalingPolynomial (1 : Aˣ) = AlgHom.id A (PolynomialRing (A := A)) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [scalingPolynomial, scalingVariables]

/-- The ambient polynomial substitution, with the inverse scaling as inverse. -/
def scalingPolynomialEquiv (u : Aˣ) :
    PolynomialRing (A := A) ≃ₐ[A] PolynomialRing (A := A) where
  __ := scalingPolynomial u
  invFun := scalingPolynomial u⁻¹
  left_inv p := by
    have h := congrArg
      (fun f : PolynomialRing (A := A) →ₐ[A] PolynomialRing (A := A) => f p)
      (scalingPolynomial_mul u⁻¹ u)
    simpa using! h
  right_inv p := by
    have h := congrArg
      (fun f : PolynomialRing (A := A) →ₐ[A] PolynomialRing (A := A) => f p)
      (scalingPolynomial_mul u u⁻¹)
    simpa using! h

variable (W : WeierstrassCurve A) (u : Aˣ)

/-- The inverse substitution gives the transformed equation with its exact unit factor. -/
theorem scalingPolynomial_inv_cubic :
    scalingPolynomial u⁻¹ (scalingCurve W u).toProjective.polynomial =
      C ((↑u⁻¹ : A) ^ 6) * W.toProjective.polynomial := by
  simp [scalingPolynomial, scalingVariables, scalingCurve, scalingChange,
    WeierstrassCurve.Projective.polynomial, WeierstrassCurve.variableChange_def]
  ring

/-- The forward substitution has the exact factor `u⁶`. -/
theorem scalingPolynomial_cubic :
    scalingPolynomial u W.toProjective.polynomial =
      C ((u : A) ^ 6) * (scalingCurve W u).toProjective.polynomial := by
  have h := congrArg (scalingPolynomial u) (scalingPolynomial_inv_cubic W u)
  have hinv (p : PolynomialRing (A := A)) :
      scalingPolynomial u (scalingPolynomial u⁻¹ p) = p :=
    (scalingPolynomialEquiv u).apply_symm_apply p
  rw [hinv, map_mul] at h
  have hc : scalingPolynomial u (C ((↑u⁻¹ : A) ^ 6)) = C ((↑u⁻¹ : A) ^ 6) := by
    simp [scalingPolynomial]
  rw [hc] at h
  rw [h, ← mul_assoc, ← map_mul, ← mul_pow, Units.mul_inv, one_pow, map_one, one_mul]

private theorem scaling_cubicIdeal :
    cubicIdeal (scalingCurve W u) =
      (cubicIdeal W).map (scalingPolynomialEquiv u).toRingEquiv.toRingHom := by
  rw [cubicIdeal, cubicIdeal, Ideal.map_span, Set.image_singleton]
  change Ideal.span {(scalingCurve W u).toProjective.polynomial} =
    Ideal.span {scalingPolynomial u W.toProjective.polynomial}
  rw [scalingPolynomial_cubic]
  exact (Ideal.span_singleton_mul_left_unit
    ((u.isUnit.pow 6).map (C : A →+* PolynomialRing (A := A))) _).symm

/-- Scaling identifies the actual homogeneous quotients, not merely affine equations. -/
def scalingCoordinateEquiv : CoordinateRing W ≃ₐ[A] CoordinateRing (scalingCurve W u) :=
  Ideal.quotientEquivAlg (cubicIdeal W) (cubicIdeal (scalingCurve W u))
    (scalingPolynomialEquiv u) (scaling_cubicIdeal W u)

@[simp] theorem scalingCoordinateEquiv_quotientMap (p : PolynomialRing (A := A)) :
    scalingCoordinateEquiv W u (quotientMap W p) =
      quotientMap (scalingCurve W u) (scalingPolynomial u p) := rfl

@[simp] theorem scalingCoordinateEquiv_symm_quotientMap
    (p : PolynomialRing (A := A)) :
    (scalingCoordinateEquiv W u).symm (quotientMap (scalingCurve W u) p) =
      quotientMap W (scalingPolynomial u⁻¹ p) := rfl

@[simp] theorem scalingCoordinateEquiv_constant (a : A) :
    scalingCoordinateEquiv W u (quotientMap W (C a)) =
      quotientMap (scalingCurve W u) (C a) := by
  simp [scalingPolynomial]

@[simp] theorem scalingCoordinateEquiv_x :
    scalingCoordinateEquiv W u (quotientMap W (X (0 : Fin 3))) =
      quotientMap (scalingCurve W u) (C ((u : A) ^ 2)) *
        quotientMap (scalingCurve W u) (X (0 : Fin 3)) := by
  simp [scalingPolynomial, scalingVariables]

@[simp] theorem scalingCoordinateEquiv_y :
    scalingCoordinateEquiv W u (quotientMap W (X (1 : Fin 3))) =
      quotientMap (scalingCurve W u) (C ((u : A) ^ 3)) *
        quotientMap (scalingCurve W u) (X (1 : Fin 3)) := by
  simp [scalingPolynomial, scalingVariables]

@[simp] theorem scalingCoordinateEquiv_z :
    scalingCoordinateEquiv W u (z W) = z (scalingCurve W u) := by
  simp [z, scalingPolynomial, scalingVariables]

theorem scalingVariables_homogeneous (i : Fin 3) :
    (scalingVariables u i).IsHomogeneous 1 := by
  fin_cases i
  · exact (MvPolynomial.isHomogeneous_X A (0 : Fin 3)).C_mul _
  · exact (MvPolynomial.isHomogeneous_X A (1 : Fin 3)).C_mul _
  · exact MvPolynomial.isHomogeneous_X A (2 : Fin 3)

theorem scalingPolynomial_homogeneous {p : PolynomialRing (A := A)} {n : ℕ}
    (hp : p.IsHomogeneous n) : (scalingPolynomial u p).IsHomogeneous n := by
  simpa only [scalingPolynomial, one_mul] using!
    hp.aeval (scalingVariables u) (scalingVariables_homogeneous u)

theorem scalingCoordinateEquiv_mem_degree {n : ℕ} {a : CoordinateRing W}
    (ha : a ∈ degree W n) :
    scalingCoordinateEquiv W u a ∈ degree (scalingCurve W u) n := by
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp ha
  exact Submodule.mem_map.mpr
    ⟨scalingPolynomial u p, scalingPolynomial_homogeneous u hp, rfl⟩

theorem scalingCoordinateEquiv_symm_mem_degree {n : ℕ}
    {a : CoordinateRing (scalingCurve W u)} (ha : a ∈ degree (scalingCurve W u) n) :
    (scalingCoordinateEquiv W u).symm a ∈ degree W n := by
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp ha
  exact Submodule.mem_map.mpr
    ⟨scalingPolynomial u⁻¹ p, scalingPolynomial_homogeneous u⁻¹ hp, rfl⟩

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.scalingCoordinateEquiv
#print axioms VasiuICM.WeierstrassCubic.scalingCoordinateEquiv_mem_degree
#print axioms VasiuICM.WeierstrassCubic.scalingCoordinateEquiv_symm_mem_degree
