import RequestProject.Vasiu.FilteredWeierstrassCubic
import RequestProject.Vasiu.GlobalHomogeneousCubicScheme
import RequestProject.Vasiu.HomogeneousCubicChartCoordinateReadback
import RequestProject.Vasiu.ThreeCoordinatesRelativeStructure

/-! Canonical infinity [0:0:1] in the actual global filtered cubic, with
literal quotient-coordinate readbacks and actual affine-base section law. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

lemma filteredCubic_infinity_eval_zero {R : Type u} [CommRing R]
    (a1 a2 a3 a4 a6 : R) :
    MvPolynomial.eval₂Hom (RingHom.id R) ![0,0,1]
      (filteredWeierstrassCubic a1 a2 a3 a4 a6) = 0 := by
  simp [filteredWeierstrassCubic]

def filteredCubicInfinityChart (S : Scheme.{u}) (a1 a2 a3 a4 a6 : Γ(S,⊤)) :
    S ⟶ Spec (.of (HomogeneousCubicChartRing
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2)) :=
  homogeneousCoordinatesToCubicChart S (RingHom.id _) ![0,0,1] 2
    (by simpa using! (isUnit_one : IsUnit (1 : Γ(S,⊤))))
    _ _ (filteredCubic_infinity_eval_zero a1 a2 a3 a4 a6)

def filteredCubicInfinity (S : Scheme.{u}) (a1 a2 a3 a4 a6 : Γ(S,⊤)) :
    S ⟶ HomogeneousCubicScheme (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) :=
  filteredCubicInfinityChart S a1 a2 a3 a4 a6 ≫ homogeneousCubicChartToScheme _ _ 2

theorem filteredCubicInfinityChart_app_coordinate
    (S : Scheme.{u}) (a1 a2 a3 a4 a6 : Γ(S,⊤)) (i : Fin 3) :
    (filteredCubicInfinityChart S a1 a2 a3 a4 a6).appTop
      ((Scheme.ΓSpecIso (.of (HomogeneousCubicChartRing
        (filteredWeierstrassCubic a1 a2 a3 a4 a6)
        (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2))).inv
        (homogeneousCubicChartCoordinate _ _ 2 i)) = (![0,0,1] : Fin 3 → Γ(S,⊤)) i := by
  exact homogeneousCoordinatesToCubicChart_app_coordinate S (RingHom.id _) ![0,0,1] 2
    _ rfl _ _ (filteredCubic_infinity_eval_zero a1 a2 a3 a4 a6) i

theorem filteredCubicInfinity_projective_readback
    (S : Scheme.{u}) (a1 a2 a3 a4 a6 : Γ(S,⊤)) :
    filteredCubicInfinity S a1 a2 a3 a4 a6 ≫ homogeneousCubicSchemeι _ _ =
      threeCoordinatesToProj S (RingHom.id _) ![0,0,1] 2 rfl := by
  unfold filteredCubicInfinity filteredCubicInfinityChart
  rw [Category.assoc,homogeneousCubicChartToScheme_fac,← Category.assoc,
    homogeneousCoordinatesToCubicChart_fac]
  exact (fromOfGlobalSections_eq_homogeneousCoordinatesToProjViaChart
    S (RingHom.id _) ![0,0,1] 2 _
    (threeCoordinates_map_irrelevant_eq_top (RingHom.id _) ![0,0,1] 2 rfl)).symm

theorem filteredCubicInfinity_over_affine
    (S : Scheme.{u}) [IsAffine S] (a1 a2 a3 a4 a6 : Γ(S,⊤)) :
    filteredCubicInfinity S a1 a2 a3 a4 a6 ≫
      (homogeneousCubicSchemeι _ _ ≫ threeProjectiveSpaceOverAffine S) = 𝟙 S := by
  rw [← Category.assoc,filteredCubicInfinity_projective_readback,
    threeProjectiveSpaceOverAffine,← Category.assoc,threeCoordinatesToProj_toSpec]
  simp only [CommRingCat.ofHom_id,Spec.map_id,Category.comp_id,
    ← Scheme.isoSpec_hom,Iso.hom_inv_id]
  -- Mathlib v4.31: `simp` no longer finishes the identity bookkeeping.
  all_goals first
    | exact S.isoSpec.hom_inv_id
    | (erw [Category.comp_id]; exact S.isoSpec.hom_inv_id)
    | simp

end VasiuICM
#print axioms VasiuICM.filteredCubicInfinityChart_app_coordinate
#print axioms VasiuICM.filteredCubicInfinity_over_affine
