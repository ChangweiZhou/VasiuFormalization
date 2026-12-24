import RequestProject.Vasiu.AffineSchemeAutSectionsAction
import RequestProject.Vasiu.DisjointGroundActionGraphsInvariantSurjective

/-! The actual global-section algebra of an affine scheme with an actual
base-preserving group action and disjoint action graphs has a surjective
invariant canonical tensor map. The scalar is p.sectionsAlgebra; affine
comparison and inverse-action reindexing are explicit, not supplied data. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
open FiniteGroupQuotient
variable {O : Type} [CommRing O] {X : Scheme} [IsAffine X]
variable (p : X ⟶ Spec (.of O)) {G : Type} [Group G] [Finite G]
variable (ρ : G →* Aut (Over.mk p))
variable (l : G → (X ⟶ pullback p p))
  (hlfst : ∀ g, l g ≫ pullback.fst p p = 𝟙 X)
  (hlsnd : ∀ g, l g ≫ pullback.snd p p = (ρ g).asIso.hom.left)

include hlfst hlsnd in
theorem affineAutSections_invariant_torsorMap_surjective
    (hd : Pairwise (fun g h => Disjoint (Set.range (l g)) (Set.range (l h)))) :
    letI := p.sectionsAlgebra ⊤
    letI := affineAutSectionsAction p ρ
    letI := affineAutSectionsSMulCommClass p ρ
    Function.Surjective
      (torsorMap (invariantSubalgebra O Γ(X,⊤) G) Γ(X,⊤) G) := by
  letI := p.sectionsAlgebra ⊤
  letI := affineAutSectionsAction p ρ
  letI := affineAutSectionsSMulCommClass p ρ
  let q := Spec.map (CommRingCat.ofHom (algebraMap O Γ(X,⊤)))
  have hb : X.isoSpec.inv ≫ p = q := by
    rw [← affineStructural_spec_map p]
    simp only [← Category.assoc,Iso.inv_hom_id,Category.id_comp]
    rfl
  let m (g : G) := Spec.map (CommRingCat.ofHom (affineAutSectionsRingMap p ρ g).toRingHom)
  have hm (g : G) : m g ≫ X.isoSpec.inv = X.isoSpec.inv ≫ (ρ g⁻¹).asIso.hom.left :=
    affineAutSectionsRingMap_spec p ρ g
  have hmo (g : G) : m g ≫ q = q := by
    have ho : (ρ g⁻¹).asIso.hom.left ≫ p = p := Over.w (ρ g⁻¹).asIso.hom
    rw [← hb,← Category.assoc,hm,Category.assoc,ho]
  let a (g : G) := pullback.lift (𝟙 _) (m g)
    (by simpa only [Category.id_comp] using! (hmo g).symm)
  let J := pullback.map q q p p X.isoSpec.inv X.isoSpec.inv (𝟙 _)
    (by simpa only [Category.comp_id] using! hb.symm)
    (by simpa only [Category.comp_id] using! hb.symm)
  have hJ (g : G) : a g ≫ J = X.isoSpec.inv ≫ l g⁻¹ := by
    apply pullback.hom_ext
    · simp only [a,J,Category.assoc,pullback.map,pullback.lift_fst,pullback.lift_fst_assoc,
        hlfst,Category.id_comp,Category.comp_id]
    · simp only [a,J,Category.assoc,pullback.map,pullback.lift_snd,pullback.lift_snd_assoc,hlsnd]
      exact hm g
  apply invariant_torsorMap_surjective_of_disjoint_ground_graphs O Γ(X,⊤) G a
    (fun g => pullback.lift_fst _ _ _)
    (fun g => pullback.lift_snd _ _ _)
  intro g h hgh
  apply Set.disjoint_left.mpr
  rintro z ⟨x,hx⟩ ⟨y,hy⟩
  have hx' : l g⁻¹ (X.isoSpec.inv x) = J z := by
    have he := congrArg (fun f => f x) (hJ g)
    change J (a g x) = l g⁻¹ (X.isoSpec.inv x) at he
    rw [hx] at he
    exact he.symm
  have hy' : l h⁻¹ (X.isoSpec.inv y) = J z := by
    have he := congrArg (fun f => f y) (hJ h)
    change J (a h y) = l h⁻¹ (X.isoSpec.inv y) at he
    rw [hy] at he
    exact he.symm
  exact Set.disjoint_left.mp (hd (fun he => hgh (inv_inj.mp he)))
    ⟨X.isoSpec.inv x,hx'⟩ ⟨X.isoSpec.inv y,hy'⟩

end VasiuICM
#print axioms VasiuICM.affineAutSections_invariant_torsorMap_surjective
