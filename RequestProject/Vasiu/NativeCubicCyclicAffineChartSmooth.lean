import RequestProject.Vasiu.NativeCubicCyclicAffineChart
import RequestProject.Vasiu.AffineStructuralSectionsSmooth

/-! Smoothness of the original cyclic-complement affine chart and its literal
structural section algebra. These are SOURCE properties, not quotient descent. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)

theorem nativeCyclicChartStructure_smooth (b : ZMod n) :
    Smooth (nativeCyclicChartStructure W n hu P Q b) := by
  letI : SmoothOfRelativeDimension 1 (structureMorphism W) :=
    projectiveScheme_structure_smoothOfRelativeDimension W
  letI : Smooth (structureMorphism W) := SmoothOfRelativeDimension.smooth (n := 1) _
  unfold nativeCyclicChartStructure
  infer_instance

theorem nativeCyclicChartSections_smooth (b : ZMod n) :
    letI := (nativeCyclicChartStructure W n hu P Q b).sectionsAlgebra ⊤
    Algebra.Smooth R Γ((nativeCyclicChartOpen W n hu P Q b).toScheme,⊤) := by
  letI := nativeCyclicChartStructure_smooth W n hu P Q b
  exact structural_affine_globalSections_smooth (nativeCyclicChartStructure W n hu P Q b)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicChartStructure_smooth
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicChartSections_smooth
