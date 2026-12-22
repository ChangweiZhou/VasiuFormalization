import RequestProject.Vasiu.FilteredCubicChartZeroCoordinateRing

/-! Injectivity of the literal zero chart is reduced to the two genuine
polynomial pole-normal forms. No domain or reducedness hypothesis is used. -/
noncomputable section
universe u v
open Polynomial
namespace VasiuICM
variable {R : Type u} {B : Type v} [CommRing R] [CommRing B]

theorem nativeWeierstrassCoordinateMap_injective_of_normalForms
    (W : WeierstrassCurve.Affine R) (f : W.CoordinateRing →+* B)
    (σ : R →+* B) (x y : B)
    (hC : ∀ r, f (WeierstrassCurve.Affine.CoordinateRing.mk W (C (C r))) = σ r)
    (hx : f (WeierstrassCurve.Affine.CoordinateRing.mk W (C X)) = x)
    (hy : f (WeierstrassCurve.Affine.CoordinateRing.mk W X) = y)
    (hind : ∀ p q : R[X], p.eval₂ σ x + q.eval₂ σ x * y = 0 → p = 0 ∧ q = 0) :
    Function.Injective f := by
  have heval : f.comp ((WeierstrassCurve.Affine.CoordinateRing.mk W).comp C) =
      Polynomial.eval₂RingHom σ x := by
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro r
      simpa only [RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C] using! hC r
    · simpa only [RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X] using! hx
  have hp (p : R[X]) : f (WeierstrassCurve.Affine.CoordinateRing.mk W (C p)) = p.eval₂ σ x :=
    DFunLike.congr_fun heval p
  apply (injective_iff_map_eq_zero f).mpr
  intro z hz
  obtain ⟨p,q,rfl⟩ := WeierstrassCurve.Affine.CoordinateRing.exists_smul_basis_eq z
  rw [WeierstrassCurve.Affine.CoordinateRing.smul,
    WeierstrassCurve.Affine.CoordinateRing.smul,map_add,map_mul,map_mul,map_one,hp,hp,hy,mul_one] at hz
  obtain ⟨hp0,hq0⟩ := hind p q hz
  simp only [hp0,hq0,zero_smul,add_zero]

/-- Exact literal quotient map receiver; independence is the remaining
original geometric input, not an assumed coordinate ring identification. -/
theorem filteredCubicChartZeroMap_injective_of_normalForms
    (a1 a2 a3 a4 a6 : R)
    (f : HomogeneousCubicChartRing (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 0 →+* B)
    (σ : R →+* B) (x y : B)
    (hC : ∀ r, f (homogeneousCubicChartConstants (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 0 r) = σ r)
    (hx : f (homogeneousCubicChartCoordinate (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 0 1) = x)
    (hy : f (homogeneousCubicChartCoordinate (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 0 2) = y)
    (hind : ∀ p q : R[X], p.eval₂ σ x + q.eval₂ σ x * y = 0 → p = 0 ∧ q = 0) :
    Function.Injective f := by
  let e := filteredCubicChartZeroEquivCoordinateRing a1 a2 a3 a4 a6
  let g := f.comp e.symm.toRingHom
  have hgC (r : R) : g (WeierstrassCurve.Affine.CoordinateRing.mk
      (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6) (C (C r))) = σ r := by
    change f (e.symm _) = _
    have he := filteredCubicChartZeroEquivCoordinateRing_constant a1 a2 a3 a4 a6 r
    change e _ = _ at he
    rw [← he,e.symm_apply_apply]
    exact hC r
  have hgx : g (WeierstrassCurve.Affine.CoordinateRing.mk
      (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6) (C X)) = x := by
    change f (e.symm _) = _
    have he := filteredCubicChartZeroEquivCoordinateRing_x a1 a2 a3 a4 a6
    change e _ = _ at he
    rw [← he,e.symm_apply_apply]
    exact hx
  have hgy : g (WeierstrassCurve.Affine.CoordinateRing.mk
      (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6) X) = y := by
    change f (e.symm _) = _
    have he := filteredCubicChartZeroEquivCoordinateRing_y a1 a2 a3 a4 a6
    change e _ = _ at he
    rw [← he,e.symm_apply_apply]
    exact hy
  have hi := nativeWeierstrassCoordinateMap_injective_of_normalForms
    (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6) g σ x y hgC hgx hgy hind
  intro a b hab
  apply e.injective
  apply hi
  change f (e.symm (e a)) = f (e.symm (e b))
  simpa only [RingEquiv.symm_apply_apply] using! hab

end VasiuICM
#print axioms VasiuICM.nativeWeierstrassCoordinateMap_injective_of_normalForms

#print axioms VasiuICM.filteredCubicChartZeroMap_injective_of_normalForms
