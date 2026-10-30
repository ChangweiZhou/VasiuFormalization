import RequestProject.Vasiu.WeierstrassCubicProjectiveCoefficientComposition
import RequestProject.Vasiu.NativeCubicCyclicCoefficientBasis
import RequestProject.Vasiu.NativeCubicCurveIdentityBasisTransport

/-! The actual section lift is coherent under iterated coefficient change,
after the explicit equality of the mapped equations. This is a cartesian
uniqueness argument, not a new choice of markings. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (f : R →+* S) (g : S →+* T)
variable (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of R)))
  (projectiveCommGroupScheme W).hom)

theorem cyclicCoefficientSection_comp :
    nativeCurveIdentitySectionEquiv ((W.map f).map g) (W.map (g.comp f))
      (W.map_map f g)
      (cyclicCoefficientSection (W.map f) g (cyclicCoefficientSection W f P)) =
        cyclicCoefficientSection W (g.comp f) P := by
  apply Subtype.ext
  apply (projectiveCoefficient_isPullback W (g.comp f)).hom_ext
  · rw [nativeCurveIdentitySectionEquiv_val, Category.assoc,
      ← projectiveCoefficientMap_comp, ← Category.assoc,
      cyclicCoefficientSection_coefficientMap, Category.assoc,
      cyclicCoefficientSection_coefficientMap,
      cyclicCoefficientSection_coefficientMap, ← Category.assoc,
      ← Spec.map_comp]
    rfl
  · exact (nativeCurveIdentitySectionEquiv ((W.map f).map g)
      (W.map (g.comp f)) (W.map_map f g)
      (cyclicCoefficientSection (W.map f) g
        (cyclicCoefficientSection W f P))).property.trans
      (cyclicCoefficientSection W (g.comp f) P).property.symm

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicCoefficientSection_comp
