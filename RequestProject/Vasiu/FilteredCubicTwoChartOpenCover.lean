import RequestProject.Vasiu.FilteredCubicActualTargetCover
import Mathlib.AlgebraicGeometry.Gluing

/-! The two actual quotient charts used to compare the filtered cubic with
its native Weierstrass projective model. No cover premise is supplied. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R] (a1 a2 a3 a4 a6 : R)

abbrev filteredCubicTwoChartIndex (i : Fin 2) : Fin 3 := ![0,2] i

/-- Ordered Z/Y cover, corresponding to filtered coordinates zero/two. -/
def filteredCubicTwoChartOpenCover :
    (HomogeneousCubicScheme (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6)).OpenCover :=
  Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) (Fin 2)
    (fun i => Spec (CommRingCat.of (HomogeneousCubicChartRing
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6)
      (filteredCubicTwoChartIndex i))))
    (fun i => homogeneousCubicChartToScheme
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6)
      (filteredCubicTwoChartIndex i)) (by
      intro p
      have hp : p ∈ (homogeneousCubicChartToScheme
          (filteredWeierstrassCubic a1 a2 a3 a4 a6)
          (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 0).opensRange ⊔
        (homogeneousCubicChartToScheme
          (filteredWeierstrassCubic a1 a2 a3 a4 a6)
          (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2).opensRange := by
        rw [filteredCubic_chartZero_sup_chartTwo]
        trivial
      rcases hp with hp | hp
      · exact ⟨0,hp⟩
      · exact ⟨1,hp⟩) (fun _ => inferInstance)

end VasiuICM
#print axioms VasiuICM.filteredCubicTwoChartOpenCover
