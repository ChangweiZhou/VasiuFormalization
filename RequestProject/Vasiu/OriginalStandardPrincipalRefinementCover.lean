import RequestProject.Vasiu.OriginalRelativeDimensionRefinedModelProducer

/-! Literal open-cover equalities for the actual standard principal refinement. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι]

theorem standardPrincipalRefinement_cover_each
    (U : ι → A.carrier.affineOpens) (s : ∀ i, Finset Γ(A.carrier,(U i).1))
    (hs : ∀ i, Ideal.span (s i : Set Γ(A.carrier,(U i).1)) = ⊤) (i : ι) :
    (⨆ t : s i, A.carrier.basicOpen (t : Γ(A.carrier,(U i).1))) = (U i).1 :=
  (U i).2.iSup_basicOpen_eq_self_iff.mpr (hs i)

theorem standardPrincipalRefinement_cover
    (U : ι → A.carrier.affineOpens) (s : ∀ i, Finset Γ(A.carrier,(U i).1))
    (hs : ∀ i, Ideal.span (s i : Set Γ(A.carrier,(U i).1)) = ⊤) :
    (⨆ j, (A.standardPrincipalRefinementFamily U s j).1) = ⨆ i, (U i).1 := by
  change (⨆ j : Σ i, (s i), A.carrier.basicOpen (j.2 : Γ(A.carrier,(U j.1).1))) = _
  rw [iSup_sigma]
  exact iSup_congr (A.standardPrincipalRefinement_cover_each U s hs)

theorem standardPrincipalRefinement_cover_top
    (U : ι → A.carrier.affineOpens) (s : ∀ i, Finset Γ(A.carrier,(U i).1))
    (hs : ∀ i, Ideal.span (s i : Set Γ(A.carrier,(U i).1)) = ⊤)
    (hU : (⨆ i, (U i).1) = ⊤) :
    (⨆ j, (A.standardPrincipalRefinementFamily U s j).1) = ⊤ :=
  (A.standardPrincipalRefinement_cover U s hs).trans hU

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.standardPrincipalRefinement_cover_each
#print axioms VasiuICM.AbelianSchemeCore.standardPrincipalRefinement_cover
#print axioms VasiuICM.AbelianSchemeCore.standardPrincipalRefinement_cover_top
