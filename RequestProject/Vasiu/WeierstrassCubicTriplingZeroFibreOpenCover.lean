import RequestProject.Vasiu.WeierstrassCubicTriplingZeroFibreCharts
import RequestProject.Vasiu.WeierstrassCubicChartCover
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! # The actual two affine opens of the projective zero fibre

The fibre charts are open subschemes of the actual pullback. Their ranges
are computed from the original source chart maps, and they cover the fibre
because it lies in D_+(phi(Y)) and the original cubic is covered by Y and Z.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic.Tripling
open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization WeierstrassCubicYChart
universe u
variable {A : Type u} [CommRing A] (a1 a3 : A)
variable (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3)))

instance zeroSourceι_isOpenImmersion : IsOpenImmersion (zeroSourceι a1 a3) := by
  rw [← zeroSourceChartIso_inv_ι]
  infer_instance

instance infinityChartι_isOpenImmersion : IsOpenImmersion (infinityChartι a1 a3) := by
  rw [← infinitySourceChartIso_inv_ι]
  infer_instance

@[simp] theorem zeroSourceι_opensRange :
    (zeroSourceι a1 a3).opensRange = zeroSourceOpen a1 a3 := by
  simpa only [zeroSourceChartIso_inv_ι] using!
    (Scheme.Hom.opensRange_comp_of_isIso (zeroSourceChartIso a1 a3).inv
      (zeroSourceOpen a1 a3).ι).trans (Scheme.Opens.opensRange_ι _)

@[simp] theorem infinityChartι_opensRange :
    (infinityChartι a1 a3).opensRange = infinityChartOpen a1 a3 := by
  simpa only [infinitySourceChartIso_inv_ι] using!
    (Scheme.Hom.opensRange_comp_of_isIso (infinitySourceChartIso a1 a3).inv
      (infinityChartOpen a1 a3).ι).trans (Scheme.Opens.opensRange_ι _)

/-- Pull back an actual source open along the actual zero-fibre projection. -/
def zeroFibrePullbackMap {X : Scheme.{u}} (j : X ⟶ projectiveScheme (curve a1 a3)) :
    pullback (j ≫ projectiveTripling a1 a3 hΔ) (zeroSection (curve a1 a3)) ⟶
      TriplingZeroFibre a1 a3 hΔ :=
  pullback.map _ _ _ _ j (𝟙 _) (𝟙 _) (by simp) (by simp)

instance zeroFibrePullbackMap_isOpenImmersion {X : Scheme.{u}}
    (j : X ⟶ projectiveScheme (curve a1 a3)) [IsOpenImmersion j] :
    IsOpenImmersion (zeroFibrePullbackMap a1 a3 hΔ j) := by
  unfold zeroFibrePullbackMap
  infer_instance

@[reassoc] theorem zeroFibrePullbackMap_fst {X : Scheme.{u}}
    (j : X ⟶ projectiveScheme (curve a1 a3)) :
    zeroFibrePullbackMap a1 a3 hΔ j ≫
      pullback.fst (projectiveTripling a1 a3 hΔ) (zeroSection (curve a1 a3)) =
    pullback.fst (j ≫ projectiveTripling a1 a3 hΔ) (zeroSection (curve a1 a3)) ≫ j := by
  simp [zeroFibrePullbackMap, pullback.map]

@[reassoc] theorem zeroFibrePullbackMap_snd {X : Scheme.{u}}
    (j : X ⟶ projectiveScheme (curve a1 a3)) :
    zeroFibrePullbackMap a1 a3 hΔ j ≫
      pullback.snd (projectiveTripling a1 a3 hΔ) (zeroSection (curve a1 a3)) =
    pullback.snd (j ≫ projectiveTripling a1 a3 hΔ) (zeroSection (curve a1 a3)) := by
  simp [zeroFibrePullbackMap, pullback.map]

theorem zeroFibrePullbackMap_opensRange {X : Scheme.{u}}
    (j : X ⟶ projectiveScheme (curve a1 a3)) [IsOpenImmersion j] :
    (zeroFibrePullbackMap a1 a3 hΔ j).opensRange =
      pullback.fst (projectiveTripling a1 a3 hΔ) (zeroSection (curve a1 a3)) ⁻¹ᵁ j.opensRange := by
  apply TopologicalSpace.Opens.ext
  change Set.range (zeroFibrePullbackMap a1 a3 hΔ j) =
    (pullback.fst (projectiveTripling a1 a3 hΔ) (zeroSection (curve a1 a3))) ⁻¹' Set.range j
  have h := Scheme.Pullback.range_map
      (j ≫ projectiveTripling a1 a3 hΔ) (zeroSection (curve a1 a3))
      (projectiveTripling a1 a3 hΔ) (zeroSection (curve a1 a3))
      j (𝟙 _) (𝟙 _) (by simp) (by simp)
  have hid : Set.range (𝟙 (Spec (CommRingCat.of A)) :
      Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of A)) = Set.univ :=
    Set.range_eq_univ.mpr (fun x => ⟨x, rfl⟩)
  rw [hid, Set.preimage_univ, Set.inter_univ] at h
  exact h

/-- The affine division quotient is an actual open subscheme of the global fibre. -/
def zeroAffineFibreMap : Spec (CommRingCat.of (AffineDivisionRing a1 a3)) ⟶
    TriplingZeroFibre a1 a3 hΔ :=
  (zeroAffineFibreIso a1 a3 hΔ).hom ≫
    zeroFibrePullbackMap a1 a3 hΔ (zeroSourceι a1 a3)

/-- The Y-source quotient is an actual open subscheme of the global fibre. -/
def zeroYFibreMap : Spec (CommRingCat.of (TriplingZeroYRing a1 a3)) ⟶
    TriplingZeroFibre a1 a3 hΔ :=
  (zeroInfinityChartFibreIso a1 a3 hΔ).hom ≫
    zeroFibrePullbackMap a1 a3 hΔ (infinityChartι a1 a3)

instance zeroAffineFibreMap_isOpenImmersion : IsOpenImmersion (zeroAffineFibreMap a1 a3 hΔ) := by
  unfold zeroAffineFibreMap
  infer_instance

instance zeroYFibreMap_isOpenImmersion : IsOpenImmersion (zeroYFibreMap a1 a3 hΔ) := by
  unfold zeroYFibreMap
  infer_instance

@[simp] theorem zeroAffineFibreMap_opensRange :
    (zeroAffineFibreMap a1 a3 hΔ).opensRange =
      pullback.fst (projectiveTripling a1 a3 hΔ) (zeroSection (curve a1 a3)) ⁻¹ᵁ
        zeroSourceOpen a1 a3 := by
  change ((zeroAffineFibreIso a1 a3 hΔ).hom ≫
    zeroFibrePullbackMap a1 a3 hΔ (zeroSourceι a1 a3)).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso,
    zeroFibrePullbackMap_opensRange, zeroSourceι_opensRange]

@[simp] theorem zeroYFibreMap_opensRange :
    (zeroYFibreMap a1 a3 hΔ).opensRange =
      pullback.fst (projectiveTripling a1 a3 hΔ) (zeroSection (curve a1 a3)) ⁻¹ᵁ
        infinityChartOpen a1 a3 := by
  change ((zeroInfinityChartFibreIso a1 a3 hΔ).hom ≫
    zeroFibrePullbackMap a1 a3 hΔ (infinityChartι a1 a3)).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso,
    zeroFibrePullbackMap_opensRange, infinityChartι_opensRange]

/-- The source of every point of the fibre is in the actual target-Y preimage. -/
theorem zeroFibre_source_mem_imageY (p : TriplingZeroFibre a1 a3 hΔ) :
    pullback.fst (projectiveTripling a1 a3 hΔ) (zeroSection (curve a1 a3)) p ∈
      Proj.basicOpen (degree (curve a1 a3)) (zeroImageY a1 a3) := by
  obtain ⟨q, rfl⟩ := zeroFibreYMap_surjective a1 a3 hΔ p
  have hf : zeroFibreYMap a1 a3 hΔ ≫
      pullback.fst (projectiveTripling a1 a3 hΔ) (zeroSection (curve a1 a3)) =
      pullback.fst (triplingChartι a1 a3 0 ≫ projectiveTripling a1 a3 hΔ)
        (zeroSection (curve a1 a3)) ≫ triplingChartι a1 a3 0 := by
    simp only [zeroFibreYMap, Scheme.Pullback.openCoverOfLeft_f,
      pullback.map, pullback.lift_fst]
    rfl
  rw [← Scheme.Hom.comp_apply, hf, Scheme.Hom.comp_apply]
  have hr : (triplingChartι a1 a3 0).opensRange =
      Proj.basicOpen (degree (curve a1 a3)) (zeroImageY a1 a3) :=
    Proj.opensRange_awayι _ _ _ _
  rw [← hr]
  exact ⟨_, rfl⟩

/-- The two explicitly normalized source charts cover the actual scheme fibre. -/
theorem zeroFibre_affine_y_cover :
    (zeroAffineFibreMap a1 a3 hΔ).opensRange ⊔
      (zeroYFibreMap a1 a3 hΔ).opensRange = ⊤ := by
  apply top_le_iff.mp
  intro p _
  rw [zeroAffineFibreMap_opensRange, zeroYFibreMap_opensRange]
  have hY := zeroFibre_source_mem_imageY a1 a3 hΔ p
  have hcover : pullback.fst (projectiveTripling a1 a3 hΔ)
      (zeroSection (curve a1 a3)) p ∈
      Proj.basicOpen (degree (curve a1 a3)) (y (curve a1 a3)) ⊔
        Proj.basicOpen (degree (curve a1 a3)) (z (curve a1 a3)) := by
    rw [y_z_basicOpen_cover]
    trivial
  rcases hcover with hy | hz
  · right
    change _ ∈ Proj.basicOpen _ (y (curve a1 a3) * zeroImageY a1 a3)
    rw [Proj.basicOpen_mul]
    exact ⟨hy, hY⟩
  · left
    change _ ∈ Proj.basicOpen _ (z (curve a1 a3) * zeroImageY a1 a3)
    rw [Proj.basicOpen_mul]
    exact ⟨hz, hY⟩

end VasiuICM.WeierstrassCubic.Tripling
#print axioms VasiuICM.WeierstrassCubic.Tripling.zeroAffineFibreMap_isOpenImmersion
#print axioms VasiuICM.WeierstrassCubic.Tripling.zeroYFibreMap_isOpenImmersion
#print axioms VasiuICM.WeierstrassCubic.Tripling.zeroFibre_affine_y_cover
