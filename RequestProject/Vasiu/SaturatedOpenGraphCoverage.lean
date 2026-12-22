import RequestProject.Vasiu.SaturatedOpenRestrictedGraphs
import RequestProject.Vasiu.EtaleGraphStableOpenSaturation

/-! Restriction retains genuine graph coverage and disjointness. The product
comparison is an actual open immersion; no false injectivity of the pair
of underlying pullback projections is used. Universe 0. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
namespace VasiuICM
variable {X Y : Scheme} (q : X ⟶ Y) (U : X.Opens) (V : Y.Opens)
variable (hUV : q ⁻¹ᵁ V = U) {ι : Type}
variable (a : ι → (X ⟶ X)) (ha : ∀ i, a i ≫ q = q)
variable (hU : ∀ i, a i ⁻¹ᵁ U = U)
variable (l : ι → (X ⟶ pullback q q))
variable (hf : ∀ i, l i ≫ pullback.fst q q = 𝟙 X)
variable (hs : ∀ i, l i ≫ pullback.snd q q = a i)

include hf hs in
theorem saturatedOpenGraphs_cover [Surjective (Sigma.desc l)]
    (t : (pullback (saturatedOpenRestriction q U V hUV)
      (saturatedOpenRestriction q U V hUV) : Scheme)) :
    ∃ i x, saturatedOpenGraph q U V hUV (a i) (ha i) (hU i) x = t := by
  let F := saturatedOpenProductMap q U V hUV
  obtain ⟨i,z,hz⟩ := graphCover_points q l (F t)
  let x := pullback.fst (saturatedOpenRestriction q U V hUV)
    (saturatedOpenRestriction q U V hUV) t
  have hzx : z = U.ι x := by
    have h := congrArg (pullback.fst q q) hz
    change (l i ≫ pullback.fst q q) z = (F ≫ pullback.fst q q) t at h
    rw [hf, saturatedOpenProductMap_fst] at h
    exact h
  refine ⟨i,x,?_⟩
  apply F.isOpenEmbedding.injective
  have hg := congrArg (fun f : U.toScheme ⟶ pullback q q => f x)
    (saturatedOpenGraph_into_ambient q U V hUV (a i) (ha i) (hU i) (l i) (hf i) (hs i))
  exact hg.trans ((congrArg (l i) hzx.symm).trans hz)

include hf hs in
theorem saturatedOpenGraphs_pairwise_disjoint
    (hd : Pairwise fun i j => Disjoint (Set.range (l i)) (Set.range (l j))) :
    Pairwise fun i j =>
      Disjoint (Set.range (saturatedOpenGraph q U V hUV (a i) (ha i) (hU i)))
        (Set.range (saturatedOpenGraph q U V hUV (a j) (ha j) (hU j))) := by
  intro i j hij
  apply Set.disjoint_iff_forall_ne.mpr
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hxy
  have hh := congrArg (saturatedOpenProductMap q U V hUV) hxy
  have hx := congrArg (fun f : U.toScheme ⟶ pullback q q => f x)
    (saturatedOpenGraph_into_ambient q U V hUV (a i) (ha i) (hU i) (l i) (hf i) (hs i))
  have hy := congrArg (fun f : U.toScheme ⟶ pullback q q => f y)
    (saturatedOpenGraph_into_ambient q U V hUV (a j) (ha j) (hU j) (l j) (hf j) (hs j))
  exact Set.disjoint_iff_forall_ne.mp (hd hij)
    (Set.mem_range_self (U.ι x)) (Set.mem_range_self (U.ι y))
    (hx.symm.trans (hh.trans hy))

#print axioms saturatedOpenGraphs_cover
#print axioms saturatedOpenGraphs_pairwise_disjoint
end VasiuICM
