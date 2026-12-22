import RequestProject.Vasiu.OpenChartFibreProductCover
import RequestProject.Vasiu.EtaleGraphStableOpenSaturation

/-! Global graph coverage and disjointness from the actual local graph
isomorphisms and the literal open chart fibre-product comparisons. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
namespace VasiuICM
variable {X Y : Scheme} (q : X ⟶ Y) {B I : Type}
variable (U : B → X.Opens) (V : B → Scheme)
variable (j : ∀ b, V b ⟶ Y) [∀ b, IsOpenImmersion (j b)]
variable (ql : ∀ b, (U b).toScheme ⟶ V b)
variable (hc : ∀ b, ql b ≫ j b = (U b).ι ≫ q)
variable (g : I → (X ⟶ pullback q q))
variable (l : ∀ b, I → ((U b).toScheme ⟶ pullback (ql b) (ql b)))
variable (hglue : ∀ b i, l b i ≫ openChartFibreProductMap q U V j ql hc b =
  (U b).ι ≫ g i)

include hglue in
theorem openChartFibreGraphs_cover [∀ b, Surjective (Sigma.desc (l b))]
    (hpre : ∀ b, q ⁻¹ᵁ (j b).opensRange = U b)
    (hcover : ∀ x : X, ∃ b, x ∈ U b) (t : (pullback q q : Scheme)) :
    ∃ i, ∃ x : X, g i x = t := by
  obtain ⟨b, z, hz⟩ := openChartFibreProductMap_cover q U V j ql hc hpre hcover t
  obtain ⟨i, x, hx⟩ := graphCover_points (ql b) (l b) z
  refine ⟨i, (U b).ι x, ?_⟩
  have h := congrArg (fun f : (U b).toScheme ⟶ pullback q q => f x) (hglue b i)
  exact h.symm.trans ((congrArg (openChartFibreProductMap q U V j ql hc b) hx).trans hz)

include hglue in
theorem openChartFibreGraphs_pairwise_disjoint
    (hf : ∀ i, g i ≫ pullback.fst q q = 𝟙 X)
    (hcover : ∀ x : X, ∃ b, x ∈ U b)
    (hd : ∀ b, Pairwise fun i k => Disjoint (Set.range (l b i)) (Set.range (l b k))) :
    Pairwise fun i k => Disjoint (Set.range (g i)) (Set.range (g k)) := by
  intro i k hik
  apply Set.disjoint_iff_forall_ne.mpr
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
  have he : x = y := by
    have h := congrArg (pullback.fst q q) hxy
    change (g i ≫ pullback.fst q q) x = (g k ≫ pullback.fst q q) y at h
    rw [hf i, hf k] at h
    exact h
  subst y
  obtain ⟨b, hb⟩ := hcover x
  let z : (U b).toScheme := ⟨x, hb⟩
  have hi := congrArg (fun f : (U b).toScheme ⟶ pullback q q => f z) (hglue b i)
  have hk := congrArg (fun f : (U b).toScheme ⟶ pullback q q => f z) (hglue b k)
  have hl : l b i z = l b k z :=
    (openChartFibreProductMap q U V j ql hc b).isOpenEmbedding.injective
      (hi.trans (hxy.trans hk.symm))
  exact Set.disjoint_iff_forall_ne.mp (hd b hik)
    (Set.mem_range_self z) (Set.mem_range_self z) hl

#print axioms openChartFibreGraphs_cover
#print axioms openChartFibreGraphs_pairwise_disjoint
end VasiuICM
