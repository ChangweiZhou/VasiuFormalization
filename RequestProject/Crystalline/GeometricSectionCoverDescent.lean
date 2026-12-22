import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import RequestProject.Crystalline.FiniteEtaleGeometricSectionCover
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! # Global section covers detected on geometric points

A family of open sections that enumerates the actual points over every
algebraically closed field is disjoint and exhaustive over the original base.
This applies to sections of an étale morphism, and supplies the geometric input
for the existing graph-product ideal criterion without assuming a global basis.
-/

noncomputable section
universe u v
open AlgebraicGeometry CategoryTheory NeronModelInfra

namespace VasiuICM

variable {S X : Scheme.{u}} (f : X ⟶ S) {ι : Type v}
  (s : ι → SchemeHomOver (𝟙 S) f)

/-- Evaluate the given global sections at a geometric point of the base. -/
def geometricSectionMap {K : Type u} [Field K]
    (t : Spec (CommRingCat.of K) ⟶ S) (i : ι) : SchemeHomOver t f :=
  ⟨t ≫ (s i).1, by rw [Category.assoc, (s i).2, Category.comp_id]⟩

/-- An open section contains every map whose image lies in its range. -/
theorem comp_openSection_eq_of_range_subset {T : Scheme.{u}}
    (b : SchemeHomOver (𝟙 S) f) [IsOpenImmersion b.1]
    (a : T ⟶ X) (h : Set.range a ⊆ Set.range b.1) :
    (a ≫ f) ≫ b.1 = a := by
  let l := IsOpenImmersion.lift b.1 a h
  have hl : l ≫ b.1 = a := IsOpenImmersion.lift_fac _ _ _
  have he : l = a ≫ f := by
    rw [← hl, Category.assoc, b.2, Category.comp_id]
  rw [← he]
  exact hl

/-- Geometric injectivity forces the original open sections to be disjoint. -/
theorem openSections_disjoint_of_geometric_injective
    [∀ i, IsOpenImmersion (s i).1]
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (t : Spec (CommRingCat.of K) ⟶ S),
      Function.Injective (geometricSectionMap f s t)) :
    Pairwise fun i j => Disjoint (Set.range (s i).1) (Set.range (s j).1) := by
  intro i j hij
  apply Set.disjoint_iff_forall_ne.mpr
  rintro x ⟨y, hy⟩ z ⟨w, hw⟩ hxz
  subst z
  let K := AlgebraicClosure (X.residueField x)
  let a : Spec (CommRingCat.of K) ⟶ X :=
    Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x) K)) ≫
      X.fromSpecResidueField x
  have ha (q : Spec (CommRingCat.of K)) : a q = x := by
    exact X.fromSpecResidueField_apply x _
  have hi : Set.range a ⊆ Set.range (s i).1 := by
    rintro _ ⟨q, rfl⟩
    exact ⟨y, hy.trans (ha q).symm⟩
  have hj : Set.range a ⊆ Set.range (s j).1 := by
    rintro _ ⟨q, rfl⟩
    exact ⟨w, hxz.symm.trans (ha q).symm⟩
  apply hij
  apply h K (a ≫ f)
  apply Subtype.ext
  exact (comp_openSection_eq_of_range_subset f (s i) a hi).trans
    (comp_openSection_eq_of_range_subset f (s j) a hj).symm

/-- Geometric surjectivity covers every original point. No finiteness or
reducedness hypothesis is used. -/
theorem sections_cover_of_geometric_surjective
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (t : Spec (CommRingCat.of K) ⟶ S),
      Function.Surjective (geometricSectionMap f s t)) :
    ∀ x : X, ∃ i y, (s i).1 y = x := by
  intro x
  let K := AlgebraicClosure (X.residueField x)
  let a : Spec (CommRingCat.of K) ⟶ X :=
    Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x) K)) ≫
      X.fromSpecResidueField x
  obtain ⟨i, hi⟩ := h K (a ≫ f) ⟨a, rfl⟩
  let q := IsLocalRing.closedPoint K
  refine ⟨i, (a ≫ f) q, ?_⟩
  have he := congrArg (fun b : SchemeHomOver (a ≫ f) f => b.1 q) hi
  change (s i).1 ((a ≫ f) q) = a q at he
  exact he.trans (X.fromSpecResidueField_apply x _)

/-- For an étale morphism, bijectivity on all geometric points supplies the
actual disjoint and exhaustive global section cover. -/
theorem etaleSections_disjoint_cover_of_geometric_bijective [Etale f]
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (t : Spec (CommRingCat.of K) ⟶ S),
      Function.Bijective (geometricSectionMap f s t)) :
    (Pairwise fun i j => Disjoint (Set.range (s i).1) (Set.range (s j).1)) ∧
      (∀ x : X, ∃ i y, (s i).1 y = x) := by
  haveI (i : ι) : IsSplitMono (s i).1 :=
    ⟨⟨f, (s i).2⟩⟩
  haveI (i : ι) : Etale ((s i).1 ≫ f) := by rw [(s i).2]; infer_instance
  haveI (i : ι) : Etale (s i).1 := Etale.of_comp _ f
  haveI (i : ι) : IsOpenImmersion (s i).1 :=
    IsOpenImmersion.of_flat_of_mono _
  exact ⟨openSections_disjoint_of_geometric_injective f s
      (fun K _ _ t => (h K t).1),
    sections_cover_of_geometric_surjective f s (fun K _ _ t => (h K t).2)⟩

end VasiuICM
