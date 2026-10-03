import RequestProject.Vasiu.WeierstrassCubicTriplingScheme

/-! # The whole inverse image of the actual affine target chart

For the constructed projective map, the inverse image of the target Z-chart
is D_+(phi(Z)). The actual HZ polynomial is divisible by Z, so that entire
open lies in the source Z-chart. Its existing psi-localized source map is
therefore the whole affine preimage, not a selected subset of the fibre.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic.Tripling
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
universe u
variable {A : Type u} [CommRing A] (a1 a3 : A)

private theorem chartElem_pullback_pow
    (φ : CoordinateRing (curve a1 a3) →+* CoordinateRing (curve a1 a3))
    (hφ : ∀ n (b : CoordinateRing (curve a1 a3)), b ∈ degree (curve a1 a3) n →
      φ b ∈ degree (curve a1 a3) (9 * n))
    (f g : CoordinateRing (curve a1 a3))
    (hf : f ∈ degree (curve a1 a3) 1) (hg : g ∈ degree (curve a1 a3) 1) :
    (triplingAway (curve a1 a3) φ hφ f (Away.isLocalizationElem hf hg)) ^ 9 =
      Away.isLocalizationElem (hφ 1 f hf) (hφ 1 g hg) := by
  apply HomogeneousLocalization.val_injective
  simp only [Away.isLocalizationElem, Away.mk, triplingAway_mk,
    HomogeneousLocalization.val_pow, HomogeneousLocalization.val_mk,
    Localization.mk_pow, pow_one]
  rfl

private theorem chart_preimage_basicOpen
    (φ : CoordinateRing (curve a1 a3) →+* CoordinateRing (curve a1 a3))
    (hφ : ∀ n (b : CoordinateRing (curve a1 a3)), b ∈ degree (curve a1 a3) n →
      φ b ∈ degree (curve a1 a3) (9 * n))
    (f g : CoordinateRing (curve a1 a3))
    (hf : f ∈ degree (curve a1 a3) 1) (hg : g ∈ degree (curve a1 a3) 1) :
    (Spec.map (CommRingCat.ofHom (triplingAway (curve a1 a3) φ hφ f)) ≫
        Proj.awayι (degree (curve a1 a3)) f hf (by decide)) ⁻¹ᵁ
          Proj.basicOpen (degree (curve a1 a3)) g =
      Proj.awayι (degree (curve a1 a3)) (φ f) (hφ 1 f hf) (by decide) ⁻¹ᵁ
        Proj.basicOpen (degree (curve a1 a3)) (φ g) := by
  rw [Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen (𝒜 := degree (curve a1 a3)) hf (by decide) hg (by decide),
    Proj.awayι_preimage_basicOpen (𝒜 := degree (curve a1 a3))
      (hφ 1 f hf) (by decide) (hφ 1 g hg) (by decide)]
  change PrimeSpectrum.basicOpen
      (triplingAway (curve a1 a3) φ hφ f (Away.isLocalizationElem hf hg)) = _
  rw [← chartElem_pullback_pow a1 a3 φ hφ f g hf hg,
    PrimeSpectrum.basicOpen_pow _ 9 (by decide)]

private theorem opens_eq_of_cover_preimages {X : Scheme.{u}} (𝒰 : X.OpenCover)
    (V W : X.Opens) (h : ∀ i, 𝒰.f i ⁻¹ᵁ V = 𝒰.f i ⁻¹ᵁ W) : V = W := by
  apply TopologicalSpace.Opens.ext
  apply Set.ext
  intro p
  obtain ⟨i, q, rfl⟩ := 𝒰.exists_eq p
  exact Iff.of_eq (congrArg (fun U : (𝒰.X i).Opens => q ∈ U) (h i))

/-- The actual glued map has exactly the homogeneous inverse image of the Z-open. -/
theorem projectiveTripling_preimage_zOpen
    (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3))) :
    projectiveTripling a1 a3 hΔ ⁻¹ᵁ Proj.basicOpen (degree (curve a1 a3)) (z (curve a1 a3)) =
      Proj.basicOpen (degree (curve a1 a3)) (triplingCoordinateHom a1 a3 (z (curve a1 a3))) := by
  apply opens_eq_of_cover_preimages (triplingCover a1 a3 hΔ)
  intro i
  change triplingChartι a1 a3 i ⁻¹ᵁ
      (projectiveTripling a1 a3 hΔ ⁻¹ᵁ Proj.basicOpen (degree (curve a1 a3)) (z (curve a1 a3))) =
    triplingChartι a1 a3 i ⁻¹ᵁ
      Proj.basicOpen (degree (curve a1 a3)) (triplingCoordinateHom a1 a3 (z (curve a1 a3)))
  rw [← Scheme.Hom.comp_preimage, triplingChartι_projectiveTripling, triplingLocalMap]
  exact chart_preimage_basicOpen a1 a3 (triplingCoordinateHom a1 a3).toRingHom
      (triplingCoordinate_mem_degree a1 a3) _ _ (triplingChart_mem a1 a3 i)
        (z_mem_degree (curve a1 a3))


end VasiuICM.WeierstrassCubic.Tripling
#print axioms VasiuICM.WeierstrassCubic.Tripling.projectiveTripling_preimage_zOpen
