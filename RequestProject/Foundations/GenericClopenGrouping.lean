import Mathlib
import RequestProject.Foundations.NormalSchemeComponents

/-!
# Grouping the irreducible components of a scheme by a generic clopen decomposition

This file is the second half of the infrastructure named in `CURRENT_FRONTIER.md`
as the blocker for Va3 6.2.3's field `N` (the normal-flat generic-clopen extension
theorem of `RequestProject/Conditional/Va3ComponentNormalization.lean`).

`RequestProject/Foundations/NormalSchemeComponents.lean` proves that a locally
noetherian scheme with domain stalks (in particular a normal, e.g. regular, one)
is the disjoint union of its clopen integral components.  Here that decomposition
is *grouped along a morphism to a coproduct of schemes*:

given such a scheme `Y`, an open immersion `q : G ⟶ Y` with dense image — for a
healthy regular test scheme over a discrete valuation ring, `G` is its generic
fibre and density of the image is exactly flatness — and an arbitrary morphism
`u : G ⟶ ∐ X`, every irreducible component of `Y` receives a **well-defined
summand index**, the components with a given index assemble into an open subset
`GenericGroupingData.groupOpen i ⊆ Y`, and these opens form a pairwise disjoint
open cover of `Y` along which `u` decomposes.

## Contents (no `sorry`, no new axioms)

* `exists_index_of_isPreconnected` — a nonempty preconnected subset of `G` is sent
  by `u` into a single summand of `∐ X` (the summands being open, disjoint and
  covering).
* `componentPreimage_nonempty`, `componentPreimage_isPreconnected` — the preimage
  in `G` of an irreducible component of `Y` is nonempty (density) and preconnected
  (irreducibility of the component plus the open immersion).
* `GenericGroupingData` — the data of such a `q` and `u`, with the normality
  (domain stalks), open-immersion and density inputs.
* `GenericGroupingData.groupIndex`, `groupIndex_spec`,
  `groupIndex_eq_of_mem_irreducibleComponent` — the resulting index of a point of
  `Y`, constant on irreducible components.
* `GenericGroupingData.groupOpen`, `groupOpen_isOpenCover`, `groupOpen_disjoint`,
  `groupOpen_generic_mem_range` — the grouped clopen decomposition of `Y` and the
  fact that over `groupOpen i` the morphism `u` lands in the `i`-th summand.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Set CategoryTheory.Limits

namespace VasiuICM.Foundations

section Summands

variable {ι : Type} (X : ι → Scheme.{0})

/-- The open image in `∐ X` of the `i`-th summand. -/
noncomputable def summandRange (i : ι) : Set (∐ X : Scheme.{0}) :=
  Set.range (Limits.Sigma.ι X i).base

theorem isOpen_summandRange (i : ι) : IsOpen (summandRange X i) :=
  (Limits.Sigma.ι X i).isOpenEmbedding.isOpen_range

/-- Every point of a coproduct of schemes lies in one of the summands. -/
theorem exists_mem_summandRange (z : (∐ X : Scheme.{0})) :
    ∃ i, z ∈ summandRange X i := by
  obtain ⟨p, rfl⟩ := (AlgebraicGeometry.sigmaMk X).surjective z
  exact ⟨p.1, p.2, by simpa using! (AlgebraicGeometry.sigmaMk_mk X p.1 p.2).symm⟩

/-- Distinct summands of a coproduct of schemes are disjoint. -/
theorem summandRange_disjoint {i j : ι} (h : i ≠ j) :
    Disjoint (summandRange X i) (summandRange X j) := by
  have := AlgebraicGeometry.disjoint_opensRange_sigmaι X i j h
  rw [← TopologicalSpace.Opens.coe_disjoint] at this
  exact this

end Summands

section Grouping

variable {G : Scheme.{0}} {ι : Type} {X : ι → Scheme.{0}}

/-- The preimage in `G` of the `i`-th summand under `u`. -/
noncomputable def summandPreimage (u : G ⟶ ∐ X) (i : ι) : Set G :=
  u.base ⁻¹' summandRange X i

theorem isOpen_summandPreimage (u : G ⟶ ∐ X) (i : ι) :
    IsOpen (summandPreimage u i) :=
  (isOpen_summandRange X i).preimage u.base.hom.continuous

/-- **A nonempty preconnected subset of `G` is carried into a single summand.**
The summand preimages are open, pairwise disjoint and cover `G`, so a preconnected
set meeting one of them is contained in it. -/
theorem exists_index_of_isPreconnected (u : G ⟶ ∐ X) {P : Set G}
    (hP : _root_.IsPreconnected P) (hPne : P.Nonempty) :
    ∃ i, P ⊆ summandPreimage u i := by
  obtain ⟨g, hg⟩ := hPne
  obtain ⟨i, hi⟩ := exists_mem_summandRange X (u.base g)
  refine ⟨i, ?_⟩
  set V := summandPreimage u i with hV
  set W := ⋃ j ∈ {j : ι | j ≠ i}, summandPreimage u j with hW
  have hVopen : IsOpen V := isOpen_summandPreimage u i
  have hWopen : IsOpen W := isOpen_biUnion fun j _ => isOpen_summandPreimage u j
  have hdisj : Disjoint V W := by
    rw [Set.disjoint_right]
    rintro x hx hxV
    simp only [hW, Set.mem_iUnion, Set.mem_setOf_eq] at hx
    obtain ⟨j, hji, hxj⟩ := hx
    exact (Set.disjoint_left.1 (summandRange_disjoint X (Ne.symm hji)) hxV) hxj
  have hcover : P ⊆ V ∪ W := by
    intro x _
    obtain ⟨j, hj⟩ := exists_mem_summandRange X (u.base x)
    by_cases hji : j = i
    · exact Or.inl (by simpa [hV, summandPreimage, hji] using! hj)
    · refine Or.inr ?_
      simp only [hW, Set.mem_iUnion, Set.mem_setOf_eq]
      exact ⟨j, hji, hj⟩
  exact hP.subset_left_of_subset_union hVopen hWopen hdisj hcover ⟨g, hg, hi⟩

end Grouping

section ComponentGrouping

variable {Y G : Scheme.{0}} [IsLocallyNoetherian Y] {ι : Type} {X : ι → Scheme.{0}}

/-- The preimage in `G` of the irreducible component of `y ∈ Y`. -/
noncomputable def componentPreimage (q : G ⟶ Y) (y : Y) : Set G :=
  q.base ⁻¹' irreducibleComponent y

/-- With dense image, the preimage of an irreducible component is nonempty:
components are open, and a dense set meets every nonempty open set. -/
theorem componentPreimage_nonempty (hY : ∀ y : Y, IsDomain (Y.presheaf.stalk y))
    (q : G ⟶ Y) (hq : DenseRange q.base) (y : Y) :
    (componentPreimage q y).Nonempty := by
  obtain ⟨g, hg⟩ :=
    hq.exists_mem_open (isOpen_irreducibleComponent hY y) ⟨y, mem_irreducibleComponent⟩
  exact ⟨g, hg⟩

/-- Along an open immersion the preimage of an irreducible component is
preconnected: its image is an open subset of an irreducible set. -/
theorem componentPreimage_isPreconnected (hY : ∀ y : Y, IsDomain (Y.presheaf.stalk y))
    (q : G ⟶ Y) (hqo : IsOpenImmersion q) (y : Y) :
    _root_.IsPreconnected (componentPreimage q y) := by
  haveI := hqo
  have himg : q.base '' componentPreimage q y =
      Set.range q.base ∩ irreducibleComponent y := by
    simpa [componentPreimage, Set.inter_comm] using!
      (Set.image_preimage_eq_inter_range (f := q.base) (t := irreducibleComponent y))
  have hopen : IsOpen (Set.range q.base ∩ irreducibleComponent y) :=
    (q.isOpenEmbedding.isOpen_range).inter (isOpen_irreducibleComponent hY y)
  have hirr : IsPreirreducible (Set.range q.base ∩ irreducibleComponent y) :=
    (isIrreducible_irreducibleComponent (x := y)).isPreirreducible.open_subset hopen
      Set.inter_subset_right
  have himgconn : _root_.IsPreconnected (q.base '' componentPreimage q y) := by
    rw [himg]; exact hirr.isPreconnected
  exact (q.isOpenEmbedding.isInducing.isPreconnected_image).1 himgconn

/-- **The grouping input.**

`Y` is the (locally noetherian) ambient scheme with domain stalks — for Va3 this
is a healthy regular test scheme, which is regular, hence normal; `q` is the open
immersion of its generic part with dense image — for Va3 the generic fibre of a
flat test scheme; and `u` is the given morphism of that generic part to a
coproduct of schemes. -/
structure GenericGroupingData (Y G : Scheme.{0}) {ι : Type} (X : ι → Scheme.{0}) where
  /-- Normality input: all stalks of `Y` are domains. -/
  domainStalks : ∀ y : Y, IsDomain (Y.presheaf.stalk y)
  /-- The inclusion of the generic part. -/
  q : G ⟶ Y
  /-- The generic part is an open subscheme. -/
  openImmersion : IsOpenImmersion q
  /-- Flatness input: the generic part is dense. -/
  dense : DenseRange q.base
  /-- The given morphism to the coproduct. -/
  u : G ⟶ ∐ X

namespace GenericGroupingData

variable (D : GenericGroupingData Y G X)

theorem exists_componentIndex (y : Y) :
    ∃ i, componentPreimage D.q y ⊆ summandPreimage D.u i :=
  exists_index_of_isPreconnected D.u
    (componentPreimage_isPreconnected D.domainStalks D.q D.openImmersion y)
    (componentPreimage_nonempty D.domainStalks D.q D.dense y)

/-- **The summand index of the irreducible component** of a point of `Y`. -/
noncomputable def groupIndex (y : Y) : ι :=
  Classical.choose (D.exists_componentIndex y)

theorem groupIndex_spec (y : Y) :
    componentPreimage D.q y ⊆ summandPreimage D.u (D.groupIndex y) :=
  Classical.choose_spec (D.exists_componentIndex y)

/-- The index attached to an irreducible component is unique. -/
theorem groupIndex_unique {y : Y} {i : ι}
    (hi : componentPreimage D.q y ⊆ summandPreimage D.u i) : i = D.groupIndex y := by
  obtain ⟨g, hg⟩ := componentPreimage_nonempty D.domainStalks D.q D.dense y
  by_contra hne
  exact (Set.disjoint_left.1 (summandRange_disjoint X hne) (hi hg)) (D.groupIndex_spec y hg)

/-- The index is constant on irreducible components. -/
theorem groupIndex_eq_of_mem_irreducibleComponent {y z : Y}
    (hz : z ∈ irreducibleComponent y) : D.groupIndex z = D.groupIndex y := by
  have hcomp : irreducibleComponent z = irreducibleComponent y :=
    (eq_irreducibleComponent_of_mem D.domainStalks
      (irreducibleComponent_mem_irreducibleComponents y) hz).symm
  have hpre : componentPreimage D.q z = componentPreimage D.q y := by
    simp [componentPreimage, hcomp]
  have h := D.groupIndex_spec z
  rw [hpre] at h
  exact D.groupIndex_unique h

/-- **The grouped clopen piece of index `i`**: the union of all irreducible
components of `Y` whose generic part is carried by `u` into the `i`-th summand. -/
def groupOpen (i : ι) : Y.Opens := by
  refine ⟨{y : Y | D.groupIndex y = i}, ?_⟩
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  refine ⟨irreducibleComponent y, ?_, isOpen_irreducibleComponent D.domainStalks y,
    mem_irreducibleComponent⟩
  intro z hz
  simpa [Set.mem_setOf_eq, D.groupIndex_eq_of_mem_irreducibleComponent hz] using! hy

@[simp] theorem mem_groupOpen {i : ι} {y : Y} :
    y ∈ D.groupOpen i ↔ D.groupIndex y = i := Iff.rfl

/-- The grouped pieces cover `Y`. -/
theorem groupOpen_isOpenCover : TopologicalSpace.IsOpenCover (fun i : ι => D.groupOpen i) := by
  show iSup _ = ⊤
  refine le_antisymm le_top ?_
  intro y _
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨D.groupIndex y, rfl⟩

/-- Distinct grouped pieces are disjoint. -/
theorem groupOpen_disjoint {i j : ι} (hij : i ≠ j) :
    Disjoint (D.groupOpen i) (D.groupOpen j) := by
  rw [← TopologicalSpace.Opens.coe_disjoint, Set.disjoint_left]
  intro y hy hy'
  exact hij ((D.mem_groupOpen.1 hy).symm.trans (D.mem_groupOpen.1 hy'))

/-- **Over the grouped piece of index `i` the morphism `u` lands in the `i`-th
summand.** -/
theorem groupOpen_generic_mem_range {i : ι} {g : G} (hg : D.q.base g ∈ D.groupOpen i) :
    D.u.base g ∈ summandRange X i := by
  have hmem : g ∈ componentPreimage D.q (D.q.base g) := mem_irreducibleComponent
  have h := D.groupIndex_spec (D.q.base g) hmem
  rwa [D.mem_groupOpen.1 hg] at h

end GenericGroupingData

end ComponentGrouping

end VasiuICM.Foundations
