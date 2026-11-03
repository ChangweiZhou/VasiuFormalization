import RequestProject.Reuse.NativeChartIntersection
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM

theorem nativeChartValue_basicOpen (A : Type u) [CommRing A]
    (U : (Spec (CommRingCat.of A)).Opens) (x y : A)
    (e : Localization.Away x ≃+* Γ(U,U.ι ⁻¹ᵁ PrimeSpectrum.basicOpen x))
    (he : ∀ a : A, e (algebraMap A _ a) = U.ι.app (PrimeSpectrum.basicOpen x)
      (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        (Spec (CommRingCat.of A)).presheaf.map (homOfLE le_top).op).hom a)) :
    U.toScheme.basicOpen (e (algebraMap A _ y)) =
      U.ι ⁻¹ᵁ PrimeSpectrum.basicOpen (x*y) := by
  rw [he, ← Scheme.preimage_basicOpen, PrimeSpectrum.basicOpen_mul]
  change U.ι ⁻¹ᵁ (Spec (CommRingCat.of A)).basicOpen
    (((Spec (CommRingCat.of A)).presheaf.map (homOfLE le_top).op)
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv y)) = _
  rw [Scheme.basicOpen_res]
  rw [basicOpen_eq_of_affine (R := CommRingCat.of A) y]

theorem nativeAffinePreimageValue_localization
    {D T : Scheme.{u}} (g : D ⟶ T) [IsFinite g]
    (V : T.affineOpens) (W : T.Opens) (hWV : W ≤ V) (r : Γ(T,V))
    (hr : T.basicOpen r = W) :
    letI := (D.presheaf.map (homOfLE (g.preimage_mono hWV)).op).hom.toAlgebra
    IsLocalization.Away (g.app V r) Γ(D,g ⁻¹ᵁ W) := by
  apply (V.2.preimage g).isLocalization_of_eq_basicOpen (g.app V r)
    (homOfLE (g.preimage_mono hWV))
  rw [← g.preimage_basicOpen, hr]
end VasiuICM
#print axioms VasiuICM.nativeChartValue_basicOpen
#print axioms VasiuICM.nativeAffinePreimageValue_localization
