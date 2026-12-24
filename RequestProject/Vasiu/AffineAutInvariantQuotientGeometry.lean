import RequestProject.Vasiu.AffineAutDisjointGraphsInvariantFiniteEtale
import RequestProject.Vasiu.FiniteEtaleInvariantQuotientProjection

/-! The actual local invariant quotient of the SAME affine scheme. Its
structure map is retained over the original ground, and the projection is
finite étale surjective once actual action graphs are disjoint. No global
quotient/gluing or descended elliptic family is asserted here. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
open FiniteGroupQuotient
variable {O : Type} [CommRing O] {X : Scheme} [IsAffine X]
variable (p : X ⟶ Spec (.of O)) {G : Type} [Group G]
variable (ρ : G →* Aut (Over.mk p))

def affineAutInvariantQuotient : Scheme := by
  letI := p.sectionsAlgebra ⊤
  letI := affineAutSectionsAction p ρ
  letI := affineAutSectionsSMulCommClass p ρ
  exact quotientScheme O Γ(X,⊤) G

def affineAutInvariantQuotientProjection : X ⟶ affineAutInvariantQuotient p ρ := by
  letI := p.sectionsAlgebra ⊤
  letI := affineAutSectionsAction p ρ
  letI := affineAutSectionsSMulCommClass p ρ
  exact X.isoSpec.hom ≫ quotientProj O Γ(X,⊤) G

def affineAutInvariantQuotientStructure : affineAutInvariantQuotient p ρ ⟶ Spec (.of O) := by
  letI := p.sectionsAlgebra ⊤
  letI := affineAutSectionsAction p ρ
  letI := affineAutSectionsSMulCommClass p ρ
  exact quotientStructMap O Γ(X,⊤) G

@[reassoc] theorem affineAutInvariantQuotientProjection_over :
    affineAutInvariantQuotientProjection p ρ ≫ affineAutInvariantQuotientStructure p ρ = p := by
  letI := p.sectionsAlgebra ⊤
  letI := affineAutSectionsAction p ρ
  letI := affineAutSectionsSMulCommClass p ρ
  change (X.isoSpec.hom ≫ quotientProj O Γ(X,⊤) G) ≫ quotientStructMap O Γ(X,⊤) G = p
  rw [Category.assoc,quotientProj_structMap]
  exact affineStructural_spec_map p

theorem affineAutInvariantQuotientProjection_finiteEtale_surjective
    [Finite G] [LocallyOfFinitePresentation p]
    (l : G → (X ⟶ pullback p p))
    (hlfst : ∀ g, l g ≫ pullback.fst p p = 𝟙 X)
    (hlsnd : ∀ g, l g ≫ pullback.snd p p = (ρ g).asIso.hom.left)
    (hd : Pairwise (fun g h => Disjoint (Set.range (l g)) (Set.range (l h)))) :
    IsFinite (affineAutInvariantQuotientProjection p ρ) ∧
      Etale (affineAutInvariantQuotientProjection p ρ) ∧
      Surjective (affineAutInvariantQuotientProjection p ρ) := by
  letI := p.sectionsAlgebra ⊤
  letI := affineAutSectionsAction p ρ
  letI := affineAutSectionsSMulCommClass p ρ
  have h := affineAutSections_invariants_finiteEtale_faithfullyFlat p ρ l hlfst hlsnd hd
  letI := h.1
  letI := h.2.1
  letI : IsFinite (quotientProj O Γ(X,⊤) G) := by
    unfold quotientProj quotientRingHom
    exact (IsFinite.SpecMap_iff _).mpr h.1
  letI : Etale (quotientProj O Γ(X,⊤) G) := by
    change Etale (Spec.map (CommRingCat.ofHom
      (algebraMap (invariantSubalgebra O Γ(X,⊤) G) Γ(X,⊤))))
    exact etale_specMap_of_etale
  letI : Surjective (quotientProj O Γ(X,⊤) G) :=
    invariantQuotientProjection_surjective O Γ(X,⊤) G
  change IsFinite (X.isoSpec.hom ≫ quotientProj O Γ(X,⊤) G) ∧
    Etale (X.isoSpec.hom ≫ quotientProj O Γ(X,⊤) G) ∧
    Surjective (X.isoSpec.hom ≫ quotientProj O Γ(X,⊤) G)
  exact ⟨inferInstance,inferInstance,inferInstance⟩

end VasiuICM
#print axioms VasiuICM.affineAutInvariantQuotientProjection_over
#print axioms VasiuICM.affineAutInvariantQuotientProjection_finiteEtale_surjective
