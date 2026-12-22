import RequestProject.Crystalline.GraphProductSupport
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.Topology.Clopen

/-! # The clopen disjoint-cover locus of finitely many étale sections

For a finite étale morphism and a finite family of sections, remove the image
of the uncovered points and of the overlaps of distinct sections. The resulting
open and closed subscheme is constructed, rather than supplied as a hypothesis.
Over its actual scheme pullback the sections give a coproduct isomorphism.
The only point-injectivity used for this pullback is that its first projection
is an open immersion, because the base change is the inclusion of an open.
-/

noncomputable section
universe u v
open CategoryTheory Limits

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- A section of an étale morphism is an open immersion. -/
theorem isOpenImmersion_of_section_of_etale (f : X ⟶ S) [Etale f]
    (a : S ⟶ X) (ha : a ≫ f = 𝟙 S) : IsOpenImmersion a := by
  haveI : Mono a := (show SplitMono a from ⟨f, ha⟩).mono
  haveI : Etale (a ≫ f) := by rw [ha]; infer_instance
  haveI : Etale a := Etale.of_comp a f
  exact IsOpenImmersion.of_flat_of_mono a

/-- A section of a separated morphism is a closed immersion. -/
theorem isClosedImmersion_of_section_of_separated (f : X ⟶ S) [IsSeparated f]
    (a : S ⟶ X) (ha : a ≫ f = 𝟙 S) : IsClosedImmersion a := by
  haveI : IsClosedImmersion (a ≫ f) := by rw [ha]; infer_instance
  exact IsClosedImmersion.of_comp a f

variable {ι : Type v} [Finite ι]

/-- Points missed by every section, or lying in two distinct section images. -/
def sectionBasisBad (a : ι → (S ⟶ X)) : Set X :=
  (⋃ i, Set.range (a i))ᶜ ∪
    ⋃ i, ⋃ j, ⋃ (_ : i ≠ j), Set.range (a i) ∩ Set.range (a j)

lemma not_mem_sectionBasisBad_iff (a : ι → (S ⟶ X)) (x : X) :
    x ∉ sectionBasisBad a ↔ ∃! i, x ∈ Set.range (a i) := by
  classical
  simp only [sectionBasisBad, Set.mem_union, Set.mem_compl_iff,
    Set.mem_iUnion, Set.mem_inter_iff]
  constructor
  · intro h
    have hex : ∃ i, x ∈ Set.range (a i) := by
      by_contra hn
      exact h (Or.inl hn)
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, hi, ?_⟩
    intro j hj
    by_contra hji
    exact h (Or.inr ⟨j, i, hji, hj, hi⟩)
  · rintro ⟨i, hi, hu⟩ (hn | ⟨j, k, hjk, hj, hk⟩)
    · exact hn ⟨i, hi⟩
    · exact hjk ((hu j hj).trans (hu k hk).symm)

variable (f : X ⟶ S) [IsFinite f] [Etale f]
    (a : ι → (S ⟶ X)) (ha : ∀ i, a i ≫ f = 𝟙 S)

include f ha

lemma isClopen_range_section (i : ι) : IsClopen (Set.range (a i)) := by
  haveI : IsOpenImmersion (a i) := isOpenImmersion_of_section_of_etale f (a i) (ha i)
  haveI : IsClosedImmersion (a i) :=
    isClosedImmersion_of_section_of_separated f (a i) (ha i)
  exact ⟨(a i).isClosedEmbedding.isClosed_range, (a i).isOpenEmbedding.isOpen_range⟩

lemma isClopen_sectionBasisBad : IsClopen (sectionBasisBad a) := by
  apply IsClopen.union
  · exact (isClopen_iUnion_of_finite (isClopen_range_section f a ha)).compl
  · apply isClopen_iUnion_of_finite
    intro i
    apply isClopen_iUnion_of_finite
    intro j
    apply isClopen_iUnion_of_finite
    intro _
    exact (isClopen_range_section f a ha i).inter (isClopen_range_section f a ha j)

lemma isClopen_image_sectionBasisBad : IsClopen (f '' sectionBasisBad a) :=
  ⟨f.isClosedMap _ (isClopen_sectionBasisBad f a ha).isClosed,
    f.isOpenMap _ (isClopen_sectionBasisBad f a ha).isOpen⟩

/-- The constructed open locus where the sections form a disjoint cover. -/
def sectionBasisLocus : S.Opens :=
  ⟨(f '' sectionBasisBad a)ᶜ, (isClopen_image_sectionBasisBad f a ha).isClosed.isOpen_compl⟩

lemma isClopen_sectionBasisLocus : IsClopen (sectionBasisLocus f a ha : Set S) :=
  (isClopen_image_sectionBasisBad f a ha).compl

instance sectionBasisLocus_isClosedImmersion :
    IsClosedImmersion (sectionBasisLocus f a ha).ι := by
  apply IsClosedImmersion.of_isPreimmersion
  rw [Scheme.Opens.range_ι]
  exact (isClopen_sectionBasisLocus f a ha).isClosed

lemma mem_sectionBasisLocus_iff_ranges (s : S) :
    s ∈ sectionBasisLocus f a ha ↔
      ∀ x : X, f x = s → ∃! i, x ∈ Set.range (a i) := by
  change (s ∉ f '' sectionBasisBad a) ↔ _
  constructor
  · intro hs x hxs
    apply (not_mem_sectionBasisBad_iff a x).mp
    exact fun hx => hs ⟨x, hx, hxs⟩
  · rintro hs ⟨x, hx, hxs⟩
    exact ((not_mem_sectionBasisBad_iff a x).mpr (hs x hxs)) hx

lemma section_apply_base (i : ι) (s : S) : f (a i s) = s := by
  simpa only [Scheme.Hom.comp_apply] using!
    congrArg (fun g : S ⟶ S => g s) (ha i)

lemma mem_range_section_iff (i : ι) (x : X) :
    x ∈ Set.range (a i) ↔ a i (f x) = x := by
  constructor
  · rintro ⟨s, rfl⟩
    rw [section_apply_base f a ha]
  · intro hx
    exact ⟨f x, hx⟩

/-- Exact pointwise coverage and unique indexing in each fibre over the locus. -/
lemma mem_sectionBasisLocus_iff (s : S) :
    s ∈ sectionBasisLocus f a ha ↔
      ∀ x : X, f x = s → ∃! i, a i s = x := by
  rw [mem_sectionBasisLocus_iff_ranges]
  constructor <;> intro h x hx
  · simpa only [mem_range_section_iff f a ha, hx] using! h x hx
  · simpa only [mem_range_section_iff f a ha, hx] using! h x hx

lemma sectionBasisLocus_injective (s : S) (hs : s ∈ sectionBasisLocus f a ha) :
    Function.Injective (fun i => a i s) := by
  intro i j hij
  obtain ⟨k, _, hk⟩ := (mem_sectionBasisLocus_iff f a ha s).mp hs
    (a i s) (section_apply_base f a ha i s)
  exact (hk i rfl).trans (hk j hij.symm).symm

/-- A clean factorization criterion, stated entirely using fibres of the given scheme. -/
lemma range_subset_sectionBasisLocus_iff {T : Scheme.{u}} (t : T ⟶ S) :
    Set.range t ⊆ (sectionBasisLocus f a ha : Set S) ↔
      ∀ y : T, ∀ x : X, f x = t y → ∃! i, a i (t y) = x := by
  constructor
  · intro h y
    exact (mem_sectionBasisLocus_iff f a ha (t y)).mp (h ⟨y, rfl⟩)
  · rintro h _ ⟨y, rfl⟩
    exact (mem_sectionBasisLocus_iff f a ha (t y)).mpr (h y)

/-- The canonical factor through the constructed open subscheme. -/
def sectionBasisLocusLift {T : Scheme.{u}} (t : T ⟶ S)
    (h : ∀ y : T, ∀ x : X, f x = t y → ∃! i, a i (t y) = x) :
    T ⟶ (sectionBasisLocus f a ha).toScheme :=
  IsOpenImmersion.lift (sectionBasisLocus f a ha).ι t (by
    rw [Scheme.Opens.range_ι]
    exact (range_subset_sectionBasisLocus_iff f a ha t).mpr h)

@[reassoc (attr := simp)] lemma sectionBasisLocusLift_ι {T : Scheme.{u}} (t : T ⟶ S)
    (h : ∀ y : T, ∀ x : X, f x = t y → ∃! i, a i (t y) = x) :
    sectionBasisLocusLift f a ha t h ≫ (sectionBasisLocus f a ha).ι = t :=
  IsOpenImmersion.lift_fac _ _ _

/-- The literal base-changed section over the constructed open. -/
def sectionBasisLocusSection (i : ι) :
    (sectionBasisLocus f a ha).toScheme ⟶ pullback f (sectionBasisLocus f a ha).ι :=
  pullback.lift ((sectionBasisLocus f a ha).ι ≫ a i) (𝟙 _)
    (by simp [Category.assoc, ha])

@[reassoc (attr := simp)] lemma sectionBasisLocusSection_fst (i : ι) :
    sectionBasisLocusSection f a ha i ≫ pullback.fst f (sectionBasisLocus f a ha).ι =
      (sectionBasisLocus f a ha).ι ≫ a i := by
  simp [sectionBasisLocusSection]

@[reassoc (attr := simp)] lemma sectionBasisLocusSection_snd (i : ι) :
    sectionBasisLocusSection f a ha i ≫ pullback.snd f (sectionBasisLocus f a ha).ι =
      𝟙 _ := by
  simp [sectionBasisLocusSection]

instance sectionBasisLocusSection_isOpenImmersion (i : ι) :
    IsOpenImmersion (sectionBasisLocusSection f a ha i) :=
  isOpenImmersion_of_section_of_etale _ _ (sectionBasisLocusSection_snd f a ha i)

lemma sectionBasisLocusSection_cover
    (x : (pullback f (sectionBasisLocus f a ha).ι : Scheme.{u})) :
    ∃ i y, sectionBasisLocusSection f a ha i y = x := by
  let y := (pullback.snd f (sectionBasisLocus f a ha).ι) x
  have hf : f ((pullback.fst f (sectionBasisLocus f a ha).ι) x) =
      (sectionBasisLocus f a ha).ι y := by
    exact congrArg (fun g : pullback f (sectionBasisLocus f a ha).ι ⟶ S => g x)
      (pullback.condition (f := f) (g := (sectionBasisLocus f a ha).ι))
  obtain ⟨i, hi, _⟩ := (mem_sectionBasisLocus_iff f a ha _).mp y.property _ hf
  refine ⟨i, y, ?_⟩
  apply (pullback.fst f (sectionBasisLocus f a ha).ι).isOpenEmbedding.injective
  simpa only [← Scheme.Hom.comp_apply, sectionBasisLocusSection_fst] using! hi

lemma sectionBasisLocusSection_disjoint :
    Pairwise fun i j => Disjoint (Set.range (sectionBasisLocusSection f a ha i))
      (Set.range (sectionBasisLocusSection f a ha j)) := by
  intro i j hij
  apply Set.disjoint_iff_forall_ne.mpr
  rintro _ ⟨y, rfl⟩ _ ⟨z, rfl⟩ heq
  have hyz := congrArg (pullback.snd f (sectionBasisLocus f a ha).ι) heq
  simp only [← Scheme.Hom.comp_apply, sectionBasisLocusSection_snd] at hyz
  change y = z at hyz
  subst z
  have hai := congrArg (pullback.fst f (sectionBasisLocus f a ha).ι) heq
  simp only [← Scheme.Hom.comp_apply, sectionBasisLocusSection_fst] at hai
  exact hij (sectionBasisLocus_injective f a ha _ y.property hai)

variable [Small.{u} ι]

/-- The coproduct map to the actual restricted scheme. -/
def sectionBasisLocusSplit :
    (∐ fun _ : ι => (sectionBasisLocus f a ha).toScheme) ⟶
      pullback f (sectionBasisLocus f a ha).ι :=
  Sigma.desc (sectionBasisLocusSection f a ha)

instance sectionBasisLocusSplit_isIso : IsIso (sectionBasisLocusSplit f a ha) := by
  haveI : IsOpenImmersion (sectionBasisLocusSplit f a ha) :=
    isOpenImmersion_sigmaDesc _ _ (sectionBasisLocusSection_disjoint f a ha)
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  apply top_le_iff.mp
  intro x _
  obtain ⟨i, y, rfl⟩ := sectionBasisLocusSection_cover f a ha x
  rw [Scheme.Hom.mem_opensRange]
  refine ⟨(Sigma.ι (fun _ : ι => (sectionBasisLocus f a ha).toScheme) i) y, ?_⟩
  simp only [← Scheme.Hom.comp_apply, sectionBasisLocusSplit, Sigma.ι_desc]

/-- The splitting is an isomorphism over the open base. -/
@[reassoc (attr := simp)] lemma sectionBasisLocusSplit_snd :
    sectionBasisLocusSplit f a ha ≫ pullback.snd f (sectionBasisLocus f a ha).ι =
      Sigma.desc (fun _ : ι => 𝟙 (sectionBasisLocus f a ha).toScheme) := by
  apply Sigma.hom_ext
  intro i
  simp [sectionBasisLocusSplit]

end AlgebraicGeometry
