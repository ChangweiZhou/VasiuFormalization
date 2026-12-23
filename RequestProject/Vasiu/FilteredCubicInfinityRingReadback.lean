import RequestProject.Vasiu.FilteredCubicInfinitySection
import RequestProject.Vasiu.FilteredCubicChartTwoRingHomExt

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

theorem homogeneousCoordinateAwayEvaluation_constant
    {R : Type u} {B : Type v} [CommRing R] [CommRing B]
    (ρ : R →+* B) (a : Fin 3 → B) (j : Fin 3) (ha : IsUnit (a j)) (r : R) :
    homogeneousCoordinateAwayEvaluation ρ a j ha (homogeneousCoordinateAwayConstants (R := R) j r) = ρ r := by
  have hC : homogeneousCoordinateAwayConstants (R := R) j r =
      Away.mk (MvPolynomial.homogeneousSubmodule (Fin 3) R)
        (MvPolynomial.isHomogeneous_X R j) 0 (MvPolynomial.C r)
        (by simpa using! MvPolynomial.isHomogeneous_C (σ := Fin 3) r) := by
    apply HomogeneousLocalization.val_injective _
    change Localization.mk (MvPolynomial.C r) (1 : Submonoid.powers (MvPolynomial.X j)) =
      Localization.mk (MvPolynomial.C r) ⟨MvPolynomial.X j ^ 0,_⟩
    congr 1
  rw [hC]
  simpa only [pow_zero,one_mul,MvPolynomial.eval₂Hom_C] using!
    homogeneousCoordinateAwayEvaluation_mk_spec ρ a j ha 0 (MvPolynomial.C r)
      (by simpa using! MvPolynomial.isHomogeneous_C (σ := Fin 3) r)

def filteredCubicInfinityCoefficientMap (S : Scheme.{u})
    (a1 a2 a3 a4 a6 : Γ(S,⊤)) :
    HomogeneousCubicChartRing (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2 →+* Γ(S,⊤) :=
  ((Scheme.ΓSpecIso (.of (HomogeneousCubicChartRing
    (filteredWeierstrassCubic a1 a2 a3 a4 a6)
    (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2))).inv ≫
      (filteredCubicInfinityChart S a1 a2 a3 a4 a6).appTop).hom

theorem filteredCubicInfinityCoefficientMap_constant (S : Scheme.{u})
    (a1 a2 a3 a4 a6 r : Γ(S,⊤)) :
    filteredCubicInfinityCoefficientMap S a1 a2 a3 a4 a6
      (homogeneousCubicChartConstants (R := Γ(S,⊤)) _ _ 2 r) = r := by
  have hh := ConcreteCategory.congr_hom
    (homogeneousCoordinatesToCubicChart_appTop S (RingHom.id _) ![0,0,1] 2
      (by simpa using! (isUnit_one : IsUnit (1 : Γ(S,⊤))))
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6)
      (filteredCubic_infinity_eval_zero a1 a2 a3 a4 a6))
    (homogeneousCubicChartConstants (R := Γ(S,⊤)) _ _ 2 r)
  refine hh.trans ?_
  change homogeneousCoordinateAwayEvaluation (RingHom.id Γ(S,⊤)) ![0,0,1] 2
    (by change IsUnit (1 : Γ(S,⊤)); exact isUnit_one)
    (homogeneousCoordinateAwayConstants (R := Γ(S,⊤)) 2 r) = r
  exact homogeneousCoordinateAwayEvaluation_constant _ _ _ _ r

theorem filteredCubicInfinityCoefficientMap_coordinate (S : Scheme.{u})
    (a1 a2 a3 a4 a6 : Γ(S,⊤)) (i : Fin 3) :
    filteredCubicInfinityCoefficientMap S a1 a2 a3 a4 a6
      (homogeneousCubicChartCoordinate _ _ 2 i) = (![0,0,1] : Fin 3 → Γ(S,⊤)) i :=
  filteredCubicInfinityChart_app_coordinate S a1 a2 a3 a4 a6 i

end VasiuICM
#print axioms VasiuICM.filteredCubicInfinityCoefficientMap_constant
