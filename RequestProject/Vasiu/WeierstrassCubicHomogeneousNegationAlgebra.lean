import RequestProject.Vasiu.WeierstrassCubicChartCover

/-! # The actual homogeneous negation of the Weierstrass cubic

The linear substitution (X,Y,Z) ↦ (X,-Y-a1*X-a3*Z,Z) preserves the full
Weierstrass equation, is involutive, and preserves each homogeneous degree.
This leaf constructs the actual coordinate algebra automorphism, not yet a
scheme morphism or a group law.
-/

/- The homogeneous producer previously lived in WeierstrassCubicNegationAlgebra.
Its mathematical declarations are preserved from commit
8ffe5793665d82a455de8535cc0cc84339134f2e, while the newer affine/Y-chart
negation construction retains that original module name. -/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open MvPolynomial

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

def negVariables : Fin 3 → PolynomialRing (A := A) :=
  ![X 0, -X 1 - C W.a₁ * X 0 - C W.a₃ * X 2, X 2]

def negPolynomial : PolynomialRing (A := A) →ₐ[A] PolynomialRing (A := A) :=
  MvPolynomial.aeval (negVariables W)

theorem negPolynomial_cubic :
    negPolynomial W W.toProjective.polynomial = W.toProjective.polynomial := by
  simp [negPolynomial, negVariables, WeierstrassCurve.Projective.polynomial]
  ring

theorem negPolynomial_involutive : Function.Involutive (negPolynomial W) := by
  have h : (negPolynomial W).comp (negPolynomial W) =
      AlgHom.id A (PolynomialRing (A := A)) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [negPolynomial, negVariables] <;> ring
  intro p
  exact DFunLike.congr_fun h p

def negCoordinateHom : CoordinateRing W →ₐ[A] CoordinateRing W :=
  Ideal.Quotient.liftₐ (cubicIdeal W) ((quotientMap W).comp (negPolynomial W)) (by
    have h : cubicIdeal W ≤ RingHom.ker
        (((quotientMap W).comp (negPolynomial W)).toRingHom) := by
      change Ideal.span {W.toProjective.polynomial} ≤ _
      rw [Ideal.span_le]
      intro p hp
      rcases Set.mem_singleton_iff.mp hp with rfl
      change quotientMap W (negPolynomial W W.toProjective.polynomial) = 0
      rw [negPolynomial_cubic]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_singleton _))
    exact fun _ hp => h hp)

@[simp] theorem negCoordinateHom_quotientMap (p : PolynomialRing (A := A)) :
    negCoordinateHom W (quotientMap W p) = quotientMap W (negPolynomial W p) := rfl

theorem negCoordinateHom_involutive : Function.Involutive (negCoordinateHom W) := by
  intro a
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  change negCoordinateHom W (negCoordinateHom W (quotientMap W p)) = quotientMap W p
  rw [negCoordinateHom_quotientMap, negCoordinateHom_quotientMap,
    negPolynomial_involutive]

/-- The involution of the actual homogeneous quotient fixes the original coefficients. -/
def negCoordinateEquiv : CoordinateRing W ≃ₐ[A] CoordinateRing W :=
  { negCoordinateHom W with
    invFun := negCoordinateHom W
    left_inv := negCoordinateHom_involutive W
    right_inv := negCoordinateHom_involutive W }

theorem negVariables_homogeneous (i : Fin 3) : (negVariables W i).IsHomogeneous 1 := by
  have h (j : Fin 3) := MvPolynomial.isHomogeneous_X A j
  fin_cases i
  · exact h 0
  · exact ((h 1).neg.sub ((h 0).C_mul W.a₁)).sub ((h 2).C_mul W.a₃)
  · exact h 2

theorem negPolynomial_homogeneous {p : PolynomialRing (A := A)} {n : ℕ}
    (hp : p.IsHomogeneous n) : (negPolynomial W p).IsHomogeneous n := by
  simpa only [negPolynomial, one_mul] using! hp.aeval (negVariables W) (negVariables_homogeneous W)

theorem negCoordinate_mem_degree (n : ℕ) (a : CoordinateRing W) (ha : a ∈ degree W n) :
    negCoordinateEquiv W a ∈ degree W n := by
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp ha
  exact Submodule.mem_map.mpr ⟨negPolynomial W p, negPolynomial_homogeneous W hp, rfl⟩

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.negCoordinateEquiv
#print axioms VasiuICM.WeierstrassCubic.negCoordinate_mem_degree
