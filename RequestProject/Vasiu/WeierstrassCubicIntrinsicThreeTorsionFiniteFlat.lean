import RequestProject.Vasiu.WeierstrassCubicIntrinsicTripling
import RequestProject.Vasiu.WeierstrassCubicThreeTorsionFreenessScheme

/-! # Finite flat intrinsic three-torsion

The actual kernel of multiplication by three on the constructed projective
group scheme is the spectrum of the explicit nine-generator free algebra.
The identification respects the map to the coefficient base.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits

universe u
variable {A : Type u} [CommRing A] (a1 a3 : A)
variable [hE : (Tripling.curve a1 a3 : WeierstrassCurve A).IsElliptic]
variable (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3))) (h3 : IsUnit (3 : A))

/-- An affine presentation of the genuine intrinsic kernel, with an explicit
nine-element free basis on its coordinate algebra. -/
def intrinsicThreeTorsionFiniteFreeSpecIso :
    Spec (CommRingCat.of (Tripling.ThreeDivisionTotalRing a1 a3)) ≅
      (projectiveTorsionScheme (Tripling.curve a1 a3) 3).carrier :=
  Tripling.zeroFibreFiniteFreeSpecIso a1 a3 hΔ h3 ≪≫
    (intrinsicThreeTorsionZeroFibreIso a1 a3 hΔ h3).symm

@[reassoc] theorem intrinsicThreeTorsionFiniteFreeSpecIso_over :
    (intrinsicThreeTorsionFiniteFreeSpecIso a1 a3 hΔ h3).hom ≫
      (projectiveTorsionScheme (Tripling.curve a1 a3) 3).hom =
    Spec.map (CommRingCat.ofHom
      (algebraMap A (Tripling.ThreeDivisionTotalRing a1 a3))) := by
  have hi : (intrinsicThreeTorsionZeroFibreIso a1 a3 hΔ h3).inv ≫
      (projectiveTorsionScheme (Tripling.curve a1 a3) 3).hom =
      pullback.snd (Tripling.projectiveTripling a1 a3 hΔ)
        (zeroSection (Tripling.curve a1 a3)) := by
    rw [← intrinsicThreeTorsionZeroFibreIso_over a1 a3 hΔ h3,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [intrinsicThreeTorsionFiniteFreeSpecIso, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, hi,
    Tripling.zeroFibreFiniteFreeSpecIso_over]

include hΔ h3 in
/-- Intrinsic three-torsion is finite over its original base. -/
theorem intrinsicThreeTorsion_finite :
    IsFinite (projectiveTorsionScheme (Tripling.curve a1 a3) 3).hom := by
  haveI := Tripling.triplingZeroFibre_finite a1 a3 hΔ h3
  rw [← intrinsicThreeTorsionZeroFibreIso_over a1 a3 hΔ h3]
  infer_instance

include hΔ h3 in
/-- Intrinsic three-torsion is flat over its original base. -/
theorem intrinsicThreeTorsion_flat :
    Flat (projectiveTorsionScheme (Tripling.curve a1 a3) 3).hom := by
  haveI := Tripling.triplingZeroFibre_flat a1 a3 hΔ h3
  rw [← intrinsicThreeTorsionZeroFibreIso_over a1 a3 hΔ h3]
  infer_instance

end VasiuICM.WeierstrassCubic
