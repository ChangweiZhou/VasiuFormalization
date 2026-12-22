import RequestProject.Vasiu.NativeCubicFunctionFieldCoordinateExtension
import RequestProject.Vasiu.WeierstrassCubicAffinePointSections

/-! Literal coordinate-lift naturality and point readback, for passing a
produced regular trace formula through the original generic/complex maps. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.WeierstrassCubic
variable {K A B : Type u} [CommRing K] [CommRing A] [CommRing B]

 theorem affineCoordinateRingHom_ext (W : WeierstrassCurve K)
    (f g : AffineCoordinateRing W →+* A)
    (hb : ∀ c : K, f (algebraMap K (AffineCoordinateRing W) c) =
      g (algebraMap K (AffineCoordinateRing W) c))
    (hx : f (affineX W) = g (affineX W))
    (hy : f (affineY W) = g (affineY W)) : f = g := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · exact hb
    · exact hx
  · exact hy

 theorem coordinateLift_comp_readback (W : WeierstrassCurve K)
    (b : K →+* A) (c : K →+* B) (e : A →+* B)
    (x y : A) (X Y : B)
    (h : (W.map b).toAffine.Equation x y)
    (H : (W.map c).toAffine.Equation X Y)
    (hb : e.comp b = c) (hx : e x = X) (hy : e y = Y) :
    e.comp (negationAffineLift W b x y h) = negationAffineLift W c X Y H := by
  apply affineCoordinateRingHom_ext W
  · intro a
    simpa only [RingHom.comp_apply,negationAffineLift_base] using! RingHom.congr_fun hb a
  · simpa only [RingHom.comp_apply,negationAffineLift_X] using! hx
  · simpa only [RingHom.comp_apply,negationAffineLift_Y] using! hy

 theorem coordinateLift_point_readback (W : WeierstrassCurve K)
    (b : K →+* A) (e : A →+* K) (x y : A) {X Y : K}
    (h : (W.map b).toAffine.Equation x y) (H : W.toAffine.Nonsingular X Y)
    (hb : e.comp b = RingHom.id K) (hx : e x = X) (hy : e y = Y) :
    Spec.map (CommRingCat.ofHom e) ≫
      (Spec.map (CommRingCat.ofHom (negationAffineLift W b x y h)) ≫ affineChartInclusion W) =
        (affinePointToSection W (.some _ _ H)).val := by
  rw [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp]
  rw [coordinateLift_comp_readback W b (RingHom.id K) e x y X Y h
    (by simpa using! H.1) hb hx hy]
  rfl

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.coordinateLift_comp_readback
#print axioms VasiuICM.WeierstrassCubic.coordinateLift_point_readback
