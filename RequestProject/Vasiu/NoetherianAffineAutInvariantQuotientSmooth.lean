import RequestProject.Vasiu.SmoothOfEtaleFaithfullyFlatSource
import RequestProject.Vasiu.NoetherianAffineInvariantFinitePresentation
import RequestProject.Vasiu.AffineStructuralSectionsSmooth
import RequestProject.Vasiu.AffineAutInvariantQuotientSmoothReadback

/-! Genuine smoothness of the actual local invariant quotient over a Noetherian
ground. The target FP, source smoothness, étale inclusion, and faithful flatness
are all derived on the original structural section algebra. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
open FiniteGroupQuotient
variable {O : Type} [CommRing O] [IsNoetherianRing O] {X : Scheme} [IsAffine X]
variable (p : X ⟶ Spec (.of O)) [Smooth p]
variable {G : Type} [Group G] [Finite G] (ρ : G →* Aut (Over.mk p))

theorem affineAutInvariantQuotientStructure_smooth_noetherian
    (l : G → (X ⟶ pullback p p))
    (hlfst : ∀ g, l g ≫ pullback.fst p p = 𝟙 X)
    (hlsnd : ∀ g, l g ≫ pullback.snd p p = (ρ g).asIso.hom.left)
    (hd : Pairwise (fun g h => Disjoint (Set.range (l g)) (Set.range (l h)))) :
    Smooth (affineAutInvariantQuotientStructure p ρ) := by
  letI := p.sectionsAlgebra ⊤
  letI := affineAutSectionsAction p ρ
  letI := affineAutSectionsSMulCommClass p ρ
  letI := structural_affine_globalSections_smooth p
  letI := affineAutSections_invariants_finitePresentation_noetherian p ρ
  have h := affineAutSections_invariants_finiteEtale_faithfullyFlat p ρ l hlfst hlsnd hd
  letI := h.2.1
  letI := h.2.2
  have hs : Algebra.Smooth O (invariantSubalgebra O Γ(X,⊤) G) :=
    EtaleDeformation.smooth_of_etale_faithfullyFlat_source O
      (invariantSubalgebra O Γ(X,⊤) G) Γ(X,⊤)
  exact affineAutInvariantQuotientStructure_smooth_of_invariantAlgebra p ρ hs

end VasiuICM
#print axioms VasiuICM.affineAutInvariantQuotientStructure_smooth_noetherian
