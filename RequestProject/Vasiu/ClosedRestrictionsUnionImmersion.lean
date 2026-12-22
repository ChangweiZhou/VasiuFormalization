import RequestProject.Vasiu.FilteredCubicClosedImmersionOfCharts
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

/-- Target-local closedness on opens whose inverse images cover produces an
actual closed factor through their union, followed by its open inclusion. -/
theorem exists_closedImmersion_union_factor
    {Z P : Scheme.{u}} (k : Z ⟶ P) {ι : Type v} (V : ι → P.Opens)
    (hcover : (⨆ i, k ⁻¹ᵁ V i) = ⊤)
    [∀ i, IsClosedImmersion (k ∣_ V i)] :
    ∃ l : Z ⟶ (⨆ i, V i).toScheme,
      l ≫ (⨆ i, V i).ι = k ∧ IsClosedImmersion l := by
  let Ω := ⨆ i, V i
  have hrange : Set.range k ⊆ Set.range Ω.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z,rfl⟩
    have hz : z ∈ (⨆ i, k ⁻¹ᵁ V i) := by rw [hcover]; trivial
    change k z ∈ (⨆ i, V i)
    simpa only [TopologicalSpace.Opens.mem_iSup] using! hz
  let l : Z ⟶ Ω.toScheme := IsOpenImmersion.lift Ω.ι k hrange
  have hl : l ≫ Ω.ι = k := IsOpenImmersion.lift_fac _ _ _
  let v : ∀ i, (V i).toScheme ⟶ Ω.toScheme := fun i => P.homOfLE (le_iSup V i)
  have hv : ∀ i, v i ≫ Ω.ι = (V i).ι := by intro i; simp [v]
  have H : ∀ i, IsPullback (k ∣_ V i) (k ⁻¹ᵁ V i).ι (v i) l := by
    intro i
    have hc : (k ∣_ V i) ≫ v i = (k ⁻¹ᵁ V i).ι ≫ l := by
      apply (cancel_mono Ω.ι).mp
      simp only [Category.assoc,hv,hl,morphismRestrict_ι]
    have Hright : IsPullback (𝟙 (V i).toScheme) (v i) (V i).ι Ω.ι :=
      IsPullback.of_horiz_isIso_mono ⟨by simpa using! (hv i).symm⟩
    have Houter : IsPullback ((k ∣_ V i) ≫ 𝟙 _) (k ⁻¹ᵁ V i).ι
        (V i).ι (l ≫ Ω.ι) := by
      simpa only [Category.comp_id,hl] using! isPullback_morphismRestrict k (V i)
    exact Houter.of_right hc Hright
  have hvcover : (⨆ i, (v i).opensRange) = ⊤ := by
    apply top_unique
    intro y _
    have hy : y.1 ∈ (⨆ i, V i) := y.property
    simp only [TopologicalSpace.Opens.mem_iSup] at hy ⊢
    obtain ⟨i,hi⟩ := hy
    refine ⟨i,?_⟩
    change y ∈ Set.range (v i)
    refine ⟨⟨y.1,hi⟩,?_⟩
    apply Subtype.ext
    exact congrArg (fun f : (V i).toScheme ⟶ P => f ⟨y.1,hi⟩) (hv i)
  haveI : ∀ i, IsOpenImmersion (v i) := by intro i; dsimp [v]; infer_instance
  have hclosed : IsClosedImmersion l :=
    isClosedImmersion_of_cartesian_open_cover l
      (fun i => (V i).toScheme) (fun i => (k ⁻¹ᵁ V i).toScheme)
      v (fun i => (k ⁻¹ᵁ V i).ι) (fun i => k ∣_ V i) H hvcover
  exact ⟨l,hl,hclosed⟩

theorem isImmersion_of_closed_target_restrictions
    {Z P : Scheme.{u}} (k : Z ⟶ P) {ι : Type v} (V : ι → P.Opens)
    (hcover : (⨆ i, k ⁻¹ᵁ V i) = ⊤)
    [∀ i, IsClosedImmersion (k ∣_ V i)] : IsImmersion k := by
  obtain ⟨l,hl,hclosed⟩ := exists_closedImmersion_union_factor k V hcover
  letI : IsClosedImmersion l := hclosed
  rw [← hl]
  infer_instance

end VasiuICM
#print axioms VasiuICM.exists_closedImmersion_union_factor
#print axioms VasiuICM.isImmersion_of_closed_target_restrictions
