import RequestProject.Vasiu.HomogeneousAwayProjectiveMap

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The actual degree-zero chart equation F/Xj³. -/
def homogeneousCubicChartElement {R : Type u} [CommRing R]
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (j : Fin 3) :
    Away (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X j) :=
  Away.mk (MvPolynomial.homogeneousSubmodule (Fin 3) R)
    (MvPolynomial.isHomogeneous_X R j) 3 F
    (by simpa only [smul_eq_mul,mul_one] using! hF)

def homogeneousCubicChartIdeal {R : Type u} [CommRing R]
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (j : Fin 3) :
    Ideal (Away (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X j)) :=
  Ideal.span {homogeneousCubicChartElement F hF j}

abbrev HomogeneousCubicChartRing {R : Type u} [CommRing R]
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (j : Fin 3) :=
  Away (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X j) ⧸
    homogeneousCubicChartIdeal F hF j

/-- Polynomial vanishing gives genuine degree-zero chart vanishing, since
the coordinate denominator is a unit, without a field assumption. -/
theorem homogeneousCoordinateAwayEvaluation_cubic_eq_zero
    {R : Type u} {C : Type v} [CommRing R] [CommRing C]
    (ρ : R →+* C) (a : Fin 3 → C) (j : Fin 3) (ha : IsUnit (a j))
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3)
    (hzero : MvPolynomial.eval₂Hom ρ a F = 0) :
    homogeneousCoordinateAwayEvaluation ρ a j ha
      (homogeneousCubicChartElement F hF j) = 0 := by
  apply (IsUnit.pow 3 ha).mul_left_cancel
  rw [mul_zero]
  exact (homogeneousCoordinateAwayEvaluation_mk_spec ρ a j ha 3 F
    (by simpa only [smul_eq_mul,mul_one] using! hF)).trans hzero

theorem homogeneousCubicChartIdeal_le_evaluation_ker
    {R : Type u} {C : Type v} [CommRing R] [CommRing C]
    (ρ : R →+* C) (a : Fin 3 → C) (j : Fin 3) (ha : IsUnit (a j))
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3)
    (hzero : MvPolynomial.eval₂Hom ρ a F = 0) :
    homogeneousCubicChartIdeal F hF j ≤ RingHom.ker (homogeneousCoordinateAwayEvaluation ρ a j ha) := by
  apply Ideal.span_le.mpr
  intro z hz
  have hz' : z = homogeneousCubicChartElement F hF j := Set.mem_singleton_iff.mp hz
  subst z
  exact homogeneousCoordinateAwayEvaluation_cubic_eq_zero ρ a j ha F hF hzero

/-- The genuine affine cubic-chart inclusion into the same projective chart. -/
def homogeneousCubicChartToBasicOpen {R : Type u} [CommRing R]
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (j : Fin 3) :
    Spec (.of (HomogeneousCubicChartRing F hF j)) ⟶
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X j)).toScheme :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (homogeneousCubicChartIdeal F hF j))) ≫
    (Proj.basicOpenIsoSpec (MvPolynomial.homogeneousSubmodule (Fin 3) R)
      (MvPolynomial.X j) (MvPolynomial.isHomogeneous_X R j) (show 0 < (1 : ℕ) by decide)).inv

/-- The actual coordinate evaluation factors through the literal affine
quotient. This is not a global cubic scheme construction. -/
def homogeneousCoordinatesToCubicChart
    {R : Type u} [CommRing R] (X : Scheme.{u})
    (ρ : R →+* Γ(X,⊤)) (a : Fin 3 → Γ(X,⊤)) (j : Fin 3) (ha : IsUnit (a j))
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3)
    (hzero : MvPolynomial.eval₂Hom ρ a F = 0) :
    X ⟶ Spec (.of (HomogeneousCubicChartRing F hF j)) :=
  X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.lift (homogeneousCubicChartIdeal F hF j)
      (homogeneousCoordinateAwayEvaluation ρ a j ha)
      (homogeneousCubicChartIdeal_le_evaluation_ker ρ a j ha F hF hzero)))

/-- Literal factorization back to the SAME explicit chart map. -/
@[reassoc] theorem homogeneousCoordinatesToCubicChart_fac
    {R : Type u} [CommRing R] (X : Scheme.{u})
    (ρ : R →+* Γ(X,⊤)) (a : Fin 3 → Γ(X,⊤)) (j : Fin 3) (ha : IsUnit (a j))
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3)
    (hzero : MvPolynomial.eval₂Hom ρ a F = 0) :
    homogeneousCoordinatesToCubicChart X ρ a j ha F hF hzero ≫
      homogeneousCubicChartToBasicOpen F hF j = homogeneousCoordinatesToBasicOpen X ρ a j ha := by
  simp only [homogeneousCoordinatesToCubicChart,homogeneousCubicChartToBasicOpen,
    homogeneousCoordinatesToBasicOpen,Category.assoc,← Spec.map_comp_assoc,
    ← CommRingCat.ofHom_comp,Ideal.Quotient.lift_comp_mk]

end VasiuICM
#print axioms VasiuICM.homogeneousCoordinateAwayEvaluation_cubic_eq_zero
#print axioms VasiuICM.homogeneousCoordinatesToCubicChart_fac
