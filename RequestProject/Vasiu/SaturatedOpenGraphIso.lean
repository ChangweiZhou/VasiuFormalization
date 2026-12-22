import RequestProject.Vasiu.SaturatedOpenGraphCoverage
import RequestProject.Vasiu.FiniteEtaleSectionClopen

/-! The actual restricted graph coproduct is an isomorphism, via native
open-immersion sections, proved coverage and inherited disjointness. -/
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
theorem saturatedOpenGraphs_surjective [Surjective (Sigma.desc l)] :
    Function.Surjective (Sigma.desc (fun i =>
      saturatedOpenGraph q U V hUV (a i) (ha i) (hU i))) := by
  intro t
  obtain ⟨i,x,hx⟩ := saturatedOpenGraphs_cover q U V hUV a ha hU l hf hs t
  refine ⟨Sigma.ι (fun _ : ι => U.toScheme) i x, ?_⟩
  rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]
  exact hx

include hf hs in
theorem saturatedOpenGraphs_isIso [IsFinite q] [Etale q] [Surjective (Sigma.desc l)]
    (hd : Pairwise fun i j => Disjoint (Set.range (l i)) (Set.range (l j))) :
    IsIso (Sigma.desc (fun i => saturatedOpenGraph q U V hUV (a i) (ha i) (hU i))) := by
  let qU := saturatedOpenRestriction q U V hUV
  let L := fun i => saturatedOpenGraph q U V hUV (a i) (ha i) (hU i)
  letI : ∀ i, IsOpenImmersion (L i) := fun i =>
    FiniteEtaleSectionLocus.section_isOpenImmersion (pullback.fst qU qU) (L i)
      (saturatedOpenGraph_fst q U V hUV (a i) (ha i) (hU i))
  letI : IsOpenImmersion (Sigma.desc L) := isOpenImmersion_sigmaDesc
    (fun _ : ι => U.toScheme) L
      (saturatedOpenGraphs_pairwise_disjoint q U V hUV a ha hU l hf hs hd)
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  apply TopologicalSpace.Opens.ext
  exact Set.range_eq_univ.mpr
    (saturatedOpenGraphs_surjective q U V hUV a ha hU l hf hs)

#print axioms saturatedOpenGraphs_isIso
end VasiuICM
