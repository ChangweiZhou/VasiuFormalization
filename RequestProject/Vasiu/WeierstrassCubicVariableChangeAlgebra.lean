import RequestProject.Vasiu.WeierstrassCubicBase
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # General admissible changes on the actual homogeneous coordinate ring

The substitution `(X,Y,Z) ↦ (u²X+rZ,u³Y+s*u²X+tZ,Z)` induces a
coefficient-preserving graded algebra equivalence of the actual cubic
quotients over any commutative ring. The inverse substitution has the exact
factor `u⁻⁶`; no smoothness or reducedness hypothesis is used.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open MvPolynomial

universe u
variable {A : Type u} [CommRing A]

def variableChangeVariables (v : WeierstrassCurve.VariableChange A) :
    Fin 3 → PolynomialRing (A := A) :=
  ![C ((v.u : A) ^ 2) * X 0 + C v.r * X 2,
    C ((v.u : A) ^ 3) * X 1 + C (v.s * (v.u : A) ^ 2) * X 0 + C v.t * X 2,
    X 2]

def variableChangePolynomial (v : WeierstrassCurve.VariableChange A) :
    PolynomialRing (A := A) →ₐ[A] PolynomialRing (A := A) :=
  MvPolynomial.aeval (variableChangeVariables v)

theorem variableChangePolynomial_mul (v w : WeierstrassCurve.VariableChange A) :
    (variableChangePolynomial v).comp (variableChangePolynomial w) =
      variableChangePolynomial (v * w) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;>
    simp [variableChangePolynomial, variableChangeVariables,
      WeierstrassCurve.VariableChange.mul_def, mul_pow] <;> ring

@[simp] theorem variableChangePolynomial_one :
    variableChangePolynomial (1 : WeierstrassCurve.VariableChange A) =
      AlgHom.id A (PolynomialRing (A := A)) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;>
    simp [variableChangePolynomial, variableChangeVariables,
      WeierstrassCurve.VariableChange.one_def]

def variableChangePolynomialEquiv (v : WeierstrassCurve.VariableChange A) :
    PolynomialRing (A := A) ≃ₐ[A] PolynomialRing (A := A) where
  __ := variableChangePolynomial v
  invFun := variableChangePolynomial v⁻¹
  left_inv p := by
    have h := congrArg
      (fun f : PolynomialRing (A := A) →ₐ[A] PolynomialRing (A := A) => f p)
      (variableChangePolynomial_mul v⁻¹ v)
    simpa using! h
  right_inv p := by
    have h := congrArg
      (fun f : PolynomialRing (A := A) →ₐ[A] PolynomialRing (A := A) => f p)
      (variableChangePolynomial_mul v v⁻¹)
    simpa using! h

variable (W : WeierstrassCurve A) (v : WeierstrassCurve.VariableChange A)

/-- The inverse substitution clears every transformed coefficient exactly. -/
theorem variableChangePolynomial_inv_cubic :
    variableChangePolynomial v⁻¹ (v • W).toProjective.polynomial =
      C ((↑v.u⁻¹ : A) ^ 6) * W.toProjective.polynomial := by
  simp [variableChangePolynomial, variableChangeVariables,
    WeierstrassCurve.Projective.polynomial, WeierstrassCurve.variableChange_def,
    WeierstrassCurve.VariableChange.inv_def]
  simp only [map_ofNat]
  ring

theorem variableChangePolynomial_cubic :
    variableChangePolynomial v W.toProjective.polynomial =
      C ((v.u : A) ^ 6) * (v • W).toProjective.polynomial := by
  have h := congrArg (variableChangePolynomial v) (variableChangePolynomial_inv_cubic W v)
  have hinv (p : PolynomialRing (A := A)) :
      variableChangePolynomial v (variableChangePolynomial v⁻¹ p) = p :=
    (variableChangePolynomialEquiv v).apply_symm_apply p
  rw [hinv, map_mul] at h
  have hc : variableChangePolynomial v (C ((↑v.u⁻¹ : A) ^ 6)) =
      C ((↑v.u⁻¹ : A) ^ 6) := by simp [variableChangePolynomial]
  rw [hc] at h
  rw [h, ← mul_assoc, ← map_mul, ← mul_pow, Units.mul_inv, one_pow, map_one, one_mul]

private theorem variableChange_cubicIdeal :
    cubicIdeal (v • W) =
      (cubicIdeal W).map (variableChangePolynomialEquiv v).toRingEquiv.toRingHom := by
  rw [cubicIdeal, cubicIdeal, Ideal.map_span, Set.image_singleton]
  change Ideal.span {(v • W).toProjective.polynomial} =
    Ideal.span {variableChangePolynomial v W.toProjective.polynomial}
  rw [variableChangePolynomial_cubic]
  exact (Ideal.span_singleton_mul_left_unit
    ((v.u.isUnit.pow 6).map (C : A →+* PolynomialRing (A := A))) _).symm

/-- The graded equivalence of the actual homogeneous cubic coordinate rings. -/
def variableChangeCoordinateEquiv : CoordinateRing W ≃ₐ[A] CoordinateRing (v • W) :=
  Ideal.quotientEquivAlg (cubicIdeal W) (cubicIdeal (v • W))
    (variableChangePolynomialEquiv v) (variableChange_cubicIdeal W v)

@[simp] theorem variableChangeCoordinateEquiv_quotientMap (p : PolynomialRing (A := A)) :
    variableChangeCoordinateEquiv W v (quotientMap W p) =
      quotientMap (v • W) (variableChangePolynomial v p) := rfl

@[simp] theorem variableChangeCoordinateEquiv_symm_quotientMap
    (p : PolynomialRing (A := A)) :
    (variableChangeCoordinateEquiv W v).symm (quotientMap (v • W) p) =
      quotientMap W (variableChangePolynomial v⁻¹ p) := rfl

@[simp] theorem variableChangeCoordinateEquiv_constant (a : A) :
    variableChangeCoordinateEquiv W v (quotientMap W (C a)) =
      quotientMap (v • W) (C a) := by simp [variableChangePolynomial]

@[simp] theorem variableChangeCoordinateEquiv_x :
    variableChangeCoordinateEquiv W v (quotientMap W (X (0 : Fin 3))) =
      quotientMap (v • W) (C ((v.u : A) ^ 2)) *
          quotientMap (v • W) (X (0 : Fin 3)) +
        quotientMap (v • W) (C v.r) * z (v • W) := by
  simp [z, variableChangePolynomial, variableChangeVariables]

@[simp] theorem variableChangeCoordinateEquiv_y :
    variableChangeCoordinateEquiv W v (quotientMap W (X (1 : Fin 3))) =
      quotientMap (v • W) (C ((v.u : A) ^ 3)) *
          quotientMap (v • W) (X (1 : Fin 3)) +
        quotientMap (v • W) (C (v.s * (v.u : A) ^ 2)) *
          quotientMap (v • W) (X (0 : Fin 3)) +
        quotientMap (v • W) (C v.t) * z (v • W) := by
  simp [z, variableChangePolynomial, variableChangeVariables]

@[simp] theorem variableChangeCoordinateEquiv_z :
    variableChangeCoordinateEquiv W v (z W) = z (v • W) := by
  simp [z, variableChangePolynomial, variableChangeVariables]

theorem variableChangeVariables_homogeneous (i : Fin 3) :
    (variableChangeVariables v i).IsHomogeneous 1 := by
  fin_cases i
  · exact ((MvPolynomial.isHomogeneous_X A (0 : Fin 3)).C_mul _).add
      ((MvPolynomial.isHomogeneous_X A (2 : Fin 3)).C_mul _)
  · exact (((MvPolynomial.isHomogeneous_X A (1 : Fin 3)).C_mul _).add
      ((MvPolynomial.isHomogeneous_X A (0 : Fin 3)).C_mul _)).add
      ((MvPolynomial.isHomogeneous_X A (2 : Fin 3)).C_mul _)
  · exact MvPolynomial.isHomogeneous_X A (2 : Fin 3)

theorem variableChangePolynomial_homogeneous {p : PolynomialRing (A := A)} {n : ℕ}
    (hp : p.IsHomogeneous n) : (variableChangePolynomial v p).IsHomogeneous n := by
  simpa only [variableChangePolynomial, one_mul] using!
    hp.aeval (variableChangeVariables v) (variableChangeVariables_homogeneous v)

theorem variableChangeCoordinateEquiv_mem_degree {n : ℕ} {a : CoordinateRing W}
    (ha : a ∈ degree W n) : variableChangeCoordinateEquiv W v a ∈ degree (v • W) n := by
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp ha
  exact Submodule.mem_map.mpr
    ⟨variableChangePolynomial v p, variableChangePolynomial_homogeneous v hp, rfl⟩

theorem variableChangeCoordinateEquiv_symm_mem_degree {n : ℕ}
    {a : CoordinateRing (v • W)} (ha : a ∈ degree (v • W) n) :
    (variableChangeCoordinateEquiv W v).symm a ∈ degree W n := by
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp ha
  exact Submodule.mem_map.mpr
    ⟨variableChangePolynomial v⁻¹ p, variableChangePolynomial_homogeneous v⁻¹ hp, rfl⟩

end VasiuICM.WeierstrassCubic
