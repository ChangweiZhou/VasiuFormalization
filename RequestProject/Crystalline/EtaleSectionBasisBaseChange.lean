import RequestProject.Crystalline.EtaleSectionBasisLocus
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! # Arbitrary base change for the constructed section-basis locus

The range comparison is obtained from the actual cartesian section square.
It does not assert that the two point projections of a general scheme pullback
are jointly injective. Only the valid existence of a point above a compatible
pair is used to descend the disjoint-cover condition.
-/

noncomputable section
universe u v
open CategoryTheory Limits

namespace AlgebraicGeometry

variable {X S T : Scheme.{u}} {ι : Type v} [Finite ι]
    (f : X ⟶ S) [IsFinite f] [Etale f]
    (a : ι → (S ⟶ X)) (ha : ∀ i, a i ≫ f = 𝟙 S) (t : T ⟶ S)

/-- The standard section after arbitrary scheme base change. -/
def sectionBaseChange (i : ι) : T ⟶ pullback f t :=
  pullback.lift (t ≫ a i) (𝟙 T) (by simp [Category.assoc, ha])

@[reassoc (attr := simp)] lemma sectionBaseChange_fst (i : ι) :
    sectionBaseChange f a ha t i ≫ pullback.fst f t = t ≫ a i := by
  simp [sectionBaseChange]

@[reassoc (attr := simp)] lemma sectionBaseChange_snd (i : ι) :
    sectionBaseChange f a ha t i ≫ pullback.snd f t = 𝟙 T := by
  simp [sectionBaseChange]

instance sectionBaseChange_isOpenImmersion (i : ι) :
    IsOpenImmersion (sectionBaseChange f a ha t i) :=
  isOpenImmersion_of_section_of_etale _ _ (sectionBaseChange_snd f a ha t i)

lemma sectionBaseChange_isPullback (i : ι) :
    IsPullback (sectionBaseChange f a ha t i) t (pullback.fst f t) (a i) := by
  apply IsPullback.of_right (h₁₂ := pullback.snd f t) (h₂₂ := f)
  · rw [sectionBaseChange_snd, ha]
    exact IsPullback.of_id_fst
  · exact sectionBaseChange_fst f a ha t i
  · exact (IsPullback.of_hasPullback f t).flip

lemma mem_range_sectionBaseChange_iff (i : ι) (z : (pullback f t : Scheme.{u})) :
    z ∈ Set.range (sectionBaseChange f a ha t i) ↔
      (pullback.fst f t) z ∈ Set.range (a i) := by
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨t y, ?_⟩
    exact (congrArg (fun g : T ⟶ X => g y) (sectionBaseChange_fst f a ha t i)).symm
  · rintro ⟨s, hs⟩
    obtain ⟨y, _, hy⟩ := Scheme.exists_preimage_of_isPullback
      (sectionBaseChange_isPullback f a ha t i).flip s z hs
    exact ⟨y, hy⟩

/-- The constructed locus commutes with arbitrary base change, point by point. -/
lemma mem_sectionBasisLocus_baseChange_iff (y : T) :
    y ∈ sectionBasisLocus (pullback.snd f t) (sectionBaseChange f a ha t)
      (sectionBaseChange_snd f a ha t) ↔ t y ∈ sectionBasisLocus f a ha := by
  rw [mem_sectionBasisLocus_iff_ranges, mem_sectionBasisLocus_iff_ranges]
  constructor
  · intro h x hx
    obtain ⟨z, hzx, hzy⟩ := Scheme.Pullback.exists_preimage_pullback x y hx
    have hz := h z hzy
    simpa only [mem_range_sectionBaseChange_iff f a ha t, hzx] using! hz
  · intro h z hz
    have hcond : f ((pullback.fst f t) z) = t y := by
      have hc := congrArg (fun g : pullback f t ⟶ S => g z)
        (pullback.condition (f := f) (g := t))
      simpa only [Scheme.Hom.comp_apply, hz] using! hc
    have hx := h _ hcond
    simpa only [mem_range_sectionBaseChange_iff f a ha t] using! hx

/-- Equality of the actual opens, not just an informal fibrewise identification. -/
lemma sectionBasisLocus_baseChange :
    sectionBasisLocus (pullback.snd f t) (sectionBaseChange f a ha t)
      (sectionBaseChange_snd f a ha t) = t ⁻¹ᵁ sectionBasisLocus f a ha := by
  ext y
  exact mem_sectionBasisLocus_baseChange_iff f a ha t y

/-- A test morphism factors through the locus exactly when its actual pullback
is covered uniquely by the base-changed sections. -/
lemma range_subset_sectionBasisLocus_iff_unique_cover :
    Set.range t ⊆ (sectionBasisLocus f a ha : Set S) ↔
      ∀ z : (pullback f t : Scheme.{u}), ∃! i, z ∈ Set.range (sectionBaseChange f a ha t i) := by
  constructor
  · intro h z
    have hs := h ⟨(pullback.snd f t) z, rfl⟩
    have hz := (mem_sectionBasisLocus_baseChange_iff f a ha t _).mpr hs
    exact (mem_sectionBasisLocus_iff_ranges _ _ _ _).mp hz z rfl
  · rintro h _ ⟨y, rfl⟩
    apply (mem_sectionBasisLocus_baseChange_iff f a ha t y).mp
    exact (mem_sectionBasisLocus_iff_ranges _ _ _ y).mpr (fun z _ => h z)

/-- Coverage and pairwise disjointness of the actual base-changed section images
are equivalent to factorization through the constructed clopen locus. -/
lemma range_subset_sectionBasisLocus_iff_disjoint_cover :
    Set.range t ⊆ (sectionBasisLocus f a ha : Set S) ↔
      (∀ z : (pullback f t : Scheme.{u}), ∃ i y, sectionBaseChange f a ha t i y = z) ∧
      Pairwise (fun i j => Disjoint (Set.range (sectionBaseChange f a ha t i))
        (Set.range (sectionBaseChange f a ha t j))) := by
  rw [range_subset_sectionBasisLocus_iff_unique_cover]
  constructor
  · intro h
    constructor
    · intro z
      obtain ⟨i, ⟨y, hy⟩, _⟩ := h z
      exact ⟨i, y, hy⟩
    · intro i j hij
      apply Set.disjoint_left.mpr
      intro z hi hj
      obtain ⟨k, _, hk⟩ := h z
      exact hij ((hk i hi).trans (hk j hj).symm)
  · rintro ⟨hcover, hdisj⟩ z
    obtain ⟨i, y, hy⟩ := hcover z
    refine ⟨i, ⟨y, hy⟩, ?_⟩
    intro j hj
    by_contra hji
    exact Set.disjoint_left.mp (hdisj hji) hj ⟨y, hy⟩

end AlgebraicGeometry
