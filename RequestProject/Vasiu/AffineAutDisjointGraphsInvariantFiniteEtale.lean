import RequestProject.Vasiu.AffineAutDisjointGraphsInvariantSurjective
import RequestProject.Vasiu.SurjectiveInvariantTorsorFiniteEtale
import RequestProject.Vasiu.AffineStructuralSectionsFinitePresentation

/-! For the ACTUAL native structural global-section algebra, disjoint action
graphs and local finite presentation produce the finite étale faithfully
flat invariant inclusion. No ring action, finite-type instance, or canonical
surjectivity is supplied separately. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
open FiniteGroupQuotient
variable {O : Type} [CommRing O] {X : Scheme} [IsAffine X]
variable (p : X ⟶ Spec (.of O)) [LocallyOfFinitePresentation p]
variable {G : Type} [Group G] [Finite G] (ρ : G →* Aut (Over.mk p))
variable (l : G → (X ⟶ pullback p p))
  (hlfst : ∀ g, l g ≫ pullback.fst p p = 𝟙 X)
  (hlsnd : ∀ g, l g ≫ pullback.snd p p = (ρ g).asIso.hom.left)

include hlfst hlsnd in
theorem affineAutSections_invariants_finiteEtale_faithfullyFlat
    (hd : Pairwise (fun g h => Disjoint (Set.range (l g)) (Set.range (l h)))) :
    letI := p.sectionsAlgebra ⊤
    letI := affineAutSectionsAction p ρ
    letI := affineAutSectionsSMulCommClass p ρ
    Module.Finite (invariantSubalgebra O Γ(X,⊤) G) Γ(X,⊤) ∧
      Algebra.Etale (invariantSubalgebra O Γ(X,⊤) G) Γ(X,⊤) ∧
      Module.FaithfullyFlat (invariantSubalgebra O Γ(X,⊤) G) Γ(X,⊤) := by
  letI := p.sectionsAlgebra ⊤
  letI := affineAutSectionsAction p ρ
  letI := affineAutSectionsSMulCommClass p ρ
  letI := Fintype.ofFinite G
  letI := structural_affine_globalSections_finitePresentation p
  exact finiteEtale_faithfullyFlat_of_surjective_invariant_torsorMap O Γ(X,⊤) G
    (affineAutSections_invariant_torsorMap_surjective p ρ l hlfst hlsnd hd)

end VasiuICM
#print axioms VasiuICM.affineAutSections_invariants_finiteEtale_faithfullyFlat
