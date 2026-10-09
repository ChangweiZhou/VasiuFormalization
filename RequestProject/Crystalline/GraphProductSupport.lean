/-
Copyright 2026 Anthropic, PBC.
Released under Apache-2.0; see RequestProject/Reuse/Anthropic/LICENSE and NOTICE.
The open-section and coproduct splitting arguments are adapted from
P2M/Sol/S_GoodReductionJacobian_RelativeGroupLaw_exists_opens_schemeKer_isClosed_finrank_eq_forall_factorsThrough_iff_of_sections.lean
at upstream commit 6e837e75355538c7f80bab5b956861e86c4eacc2.
Modified 2026-10-09: specialize to actual graph-product subschemes, prove their
support cover, and require explicit pairwise disjointness for the splitting.
-/
import RequestProject.Reuse.AnthropicDrinfeldBasisKernel
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Limits

/-! # The actual sections of a graph-product subscheme

The graph sections cover the closed subscheme defined by their product, and
each graph has a canonical lift to that subscheme. If the product is étale
over the base and the graph ranges are pairwise disjoint, those lifts give
an actual coproduct isomorphism. Disjointness is an explicit hypothesis here;
it is not inferred merely from the existence of a graph-product expression.
-/

noncomputable section
universe u
open CategoryTheory Limits

namespace AlgebraicGeometry

variable {C S T : Scheme.{u}} (f : C ⟶ S) [IsSeparated f]
    {t : T ⟶ S} {r : ℕ}

theorem mem_support_prodKerGraph_iff
    (a : Fin r → (T ⟶ C)) (ha : ∀ i, a i ≫ f = t)
    (x : ↥(pullback f t : Scheme.{u})) :
    x ∈ ((prodKerGraph f a ha).support : Set _) ↔
      ∃ i, x ∈ Set.range (graphOver f (a i) (ha i)) := by
  revert a ha
  induction r with
  | zero =>
    intro a ha
    simp [prodKerGraph_zero, Scheme.IdealSheafData.support_top,
      TopologicalSpace.Closeds.coe_bot]
  | succ r ih =>
    intro a ha
    rw [prodKerGraph_succ, Scheme.IdealSheafData.support_mul,
      TopologicalSpace.Closeds.coe_sup, Set.mem_union, ih, Fin.exists_fin_succ]
    congr 1
    rw [Scheme.Hom.support_ker,
      (graphOver f (a 0) (ha 0)).isClosedEmbedding.isClosed_range.closure_eq]

theorem exists_graph_eq_subschemeι
    (a : Fin r → (T ⟶ C)) (ha : ∀ i, a i ≫ f = t)
    (z : (prodKerGraph f a ha).subscheme) :
    ∃ (i : Fin r) (y : T),
      graphOver f (a i) (ha i) y = (prodKerGraph f a ha).subschemeι z := by
  apply (mem_support_prodKerGraph_iff f a ha _).mp
  rw [← Scheme.IdealSheafData.range_subschemeι]
  exact ⟨z, rfl⟩

/-- The graph, factored through its actual graph-product subscheme. -/
def graphProductSection
    (a : Fin r → (T ⟶ C)) (ha : ∀ i, a i ≫ f = t) (i : Fin r) :
    T ⟶ (prodKerGraph f a ha).subscheme :=
  IsClosedImmersion.lift (prodKerGraph f a ha).subschemeι
    (graphOver f (a i) (ha i)) (by
      rw [Scheme.IdealSheafData.ker_subschemeι]
      exact AnthropicBasisKernelAux.prodKerGraph_le f a ha i)

@[reassoc (attr := simp)] theorem graphProductSection_subschemeι
    (a : Fin r → (T ⟶ C)) (ha : ∀ i, a i ≫ f = t) (i : Fin r) :
    graphProductSection f a ha i ≫ (prodKerGraph f a ha).subschemeι =
      graphOver f (a i) (ha i) :=
  IsClosedImmersion.lift_fac _ _ _

@[reassoc (attr := simp)] theorem graphProductSection_over
    (a : Fin r → (T ⟶ C)) (ha : ∀ i, a i ≫ f = t) (i : Fin r) :
    graphProductSection f a ha i ≫
      ((prodKerGraph f a ha).subschemeι ≫ pullback.snd f t) = 𝟙 T := by
  rw [← Category.assoc, graphProductSection_subschemeι, graphOver_snd]

instance graphProductSection_isClosedImmersion
    (a : Fin r → (T ⟶ C)) (ha : ∀ i, a i ≫ f = t) (i : Fin r) :
    IsClosedImmersion (graphProductSection f a ha i) := by
  haveI : IsClosedImmersion
      (graphProductSection f a ha i ≫ (prodKerGraph f a ha).subschemeι) := by
    rw [graphProductSection_subschemeι]
    infer_instance
  exact IsClosedImmersion.of_comp _ (prodKerGraph f a ha).subschemeι

theorem graphProductSection_isOpenImmersion
    (a : Fin r → (T ⟶ C)) (ha : ∀ i, a i ≫ f = t)
    [Etale ((prodKerGraph f a ha).subschemeι ≫ pullback.snd f t)] (i : Fin r) :
    IsOpenImmersion (graphProductSection f a ha i) := by
  haveI : Etale (graphProductSection f a ha i ≫
      ((prodKerGraph f a ha).subschemeι ≫ pullback.snd f t)) := by
    rw [graphProductSection_over]
    infer_instance
  haveI : Etale (graphProductSection f a ha i) :=
    Etale.of_comp _ ((prodKerGraph f a ha).subschemeι ≫ pullback.snd f t)
  exact IsOpenImmersion.of_flat_of_mono _

/-- The morphism from the disjoint union of the actual sections. -/
def graphProductSplit
    (a : Fin r → (T ⟶ C)) (ha : ∀ i, a i ≫ f = t) :
    (∐ fun _ : Fin r => T) ⟶ (prodKerGraph f a ha).subscheme :=
  Sigma.desc (graphProductSection f a ha)

/-- Étale graph products split once the actual graph ranges are disjoint. -/
theorem graphProductSplit_isIso
    (a : Fin r → (T ⟶ C)) (ha : ∀ i, a i ≫ f = t)
    [Etale ((prodKerGraph f a ha).subschemeι ≫ pullback.snd f t)]
    (hdisj : Pairwise fun i j =>
      Disjoint (Set.range (graphOver f (a i) (ha i)))
        (Set.range (graphOver f (a j) (ha j)))) :
    IsIso (graphProductSplit f a ha) := by
  haveI : ∀ i, IsOpenImmersion (graphProductSection f a ha i) :=
    graphProductSection_isOpenImmersion f a ha
  have hdisj' : Pairwise fun i j =>
      Disjoint (Set.range (graphProductSection f a ha i))
        (Set.range (graphProductSection f a ha j)) := by
    intro i j hij
    apply Set.disjoint_iff_forall_ne.mpr
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ heq
    have heq' := congrArg (prodKerGraph f a ha).subschemeι heq
    simp only [← Scheme.Hom.comp_apply, graphProductSection_subschemeι] at heq'
    exact (Set.disjoint_iff_forall_ne.mp (hdisj hij)) ⟨x, rfl⟩ ⟨y, rfl⟩ heq'
  haveI : IsOpenImmersion (graphProductSplit f a ha) :=
    isOpenImmersion_sigmaDesc _ (graphProductSection f a ha) hdisj'
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  apply top_le_iff.mp
  intro z _
  obtain ⟨i, y, hy⟩ := exists_graph_eq_subschemeι f a ha z
  rw [Scheme.Hom.mem_opensRange]
  refine ⟨(Sigma.ι (fun _ : Fin r => T) i) y, ?_⟩
  apply (prodKerGraph f a ha).subschemeι.isClosedEmbedding.injective
  have key : (Sigma.ι (fun _ : Fin r => T) i ≫ graphProductSplit f a ha) ≫
      (prodKerGraph f a ha).subschemeι = graphOver f (a i) (ha i) := by
    rw [graphProductSplit, Sigma.ι_desc, graphProductSection_subschemeι]
  have key' := congrArg (fun k : T ⟶ pullback f t => k y) key
  simp only [Scheme.Hom.comp_apply] at key'
  exact key'.trans hy

end AlgebraicGeometry
