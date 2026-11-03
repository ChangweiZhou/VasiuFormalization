import Mathlib.AlgebraicGeometry.QuasiAffine
import RequestProject.Reuse.NativeGlobalSpecModel
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM

/-- The actual image of an affine native patch whose restriction ring is a localization. -/
theorem nativeAffineGlobalRestriction_image {D : Scheme.{u}} [D.IsQuasiAffine]
    (W : D.affineOpens) (t : Γ(D,⊤))
    (hloc : letI := (D.presheaf.map (homOfLE (show (W : D.Opens) ≤ ⊤ from le_top)).op).hom.toAlgebra
      IsLocalization.Away t Γ(D,W)) :
    D.toSpecΓ ''ᵁ (W : D.Opens) = PrimeSpectrum.basicOpen t := by
  let rho := (D.presheaf.map (homOfLE (show (W : D.Opens) ≤ ⊤ from le_top)).op).hom
  letI := rho.toAlgebra
  letI : IsLocalization.Away t Γ(D,W) := hloc
  letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom rho)) :=
    IsOpenImmersion.of_isLocalization t
  haveI : IsIso (W : D.Opens).toSpecΓ := inferInstanceAs (IsIso W.2.isoSpec.hom)
  rw [← Scheme.Opens.opensRange_ι (W : D.Opens), ← Scheme.Hom.opensRange_comp]
  apply TopologicalSpace.Opens.ext
  change Set.range ((W : D.Opens).ι ≫ D.toSpecΓ) = _
  rw [← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top]
  change Set.range ((Spec.map (CommRingCat.ofHom rho)) ∘ (W : D.Opens).toSpecΓ) = _
  have hs : Function.Surjective (W : D.Opens).toSpecΓ := by
    intro z
    obtain ⟨w, hw⟩ := (W : D.Opens).toSpecΓ.homeomorph.surjective z
    exact ⟨w, hw⟩
  rw [Set.range_comp, Set.range_eq_univ.mpr hs,
    Set.image_univ]
  exact PrimeSpectrum.localization_away_comap_range Γ(D,W) t

end VasiuICM
#print axioms VasiuICM.nativeAffineGlobalRestriction_image
