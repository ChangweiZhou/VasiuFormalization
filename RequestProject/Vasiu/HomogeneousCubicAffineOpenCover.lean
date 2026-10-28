import RequestProject.Vasiu.GlobalCubicChartCover
import Mathlib.AlgebraicGeometry.Gluing

/-! The actual three quotient charts as a native affine open cover of the
same global homogeneous cubic. No chart-cover hypothesis is supplied. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

def homogeneousCubicAffineOpenCover {R : Type u} [CommRing R]
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) :
    (HomogeneousCubicScheme F hF).AffineOpenCover where
  I₀ := Fin 3
  X j := .of (HomogeneousCubicChartRing F hF j)
  f j := homogeneousCubicChartToScheme F hF j
  idx x := (TopologicalSpace.Opens.mem_iSup.mp
    ((homogeneousCubicChartToScheme_cover F hF).ge (Set.mem_univ x))).choose
  covers x := by
    change x ∈ (homogeneousCubicChartToScheme F hF _).opensRange
    exact (TopologicalSpace.Opens.mem_iSup.mp
      ((homogeneousCubicChartToScheme_cover F hF).ge (Set.mem_univ x))).choose_spec

end VasiuICM
#print axioms VasiuICM.homogeneousCubicAffineOpenCover
