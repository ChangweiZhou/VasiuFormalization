import RequestProject.Vasiu.OpenChartFibreGraphsCover
import RequestProject.Vasiu.FiniteEtaleSectionClopen

/-! Genuine global graph isomorphism from proved local graph coverage and
disjointness. The final native application supplies its own original charts. -/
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
theorem openChartFibreGraphs_isIso [IsFinite q] [Etale q]
    [∀ b, Surjective (Sigma.desc (l b))]
    (hf : ∀ i, g i ≫ pullback.fst q q = 𝟙 X)
    (hpre : ∀ b, q ⁻¹ᵁ (j b).opensRange = U b)
    (hcover : ∀ x : X, ∃ b, x ∈ U b)
    (hd : ∀ b, Pairwise fun i k => Disjoint (Set.range (l b i)) (Set.range (l b k))) :
    IsIso (Sigma.desc g) := by
  letI : ∀ i, IsOpenImmersion (g i) := fun i =>
    FiniteEtaleSectionLocus.section_isOpenImmersion (pullback.fst q q) (g i) (hf i)
  letI : IsOpenImmersion (Sigma.desc g) := isOpenImmersion_sigmaDesc
    (fun _ : I => X) g
    (openChartFibreGraphs_pairwise_disjoint q U V j ql hc g l hglue hf hcover hd)
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  apply TopologicalSpace.Opens.ext
  apply Set.range_eq_univ.mpr
  intro t
  obtain ⟨i, x, hx⟩ := openChartFibreGraphs_cover q U V j ql hc g l hglue hpre hcover t
  refine ⟨Sigma.ι (fun _ : I => X) i x, ?_⟩
  rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]
  exact hx

#print axioms openChartFibreGraphs_isIso
end VasiuICM
