import RequestProject.Vasiu.AffineAutInvariantQuotientGraphs
import RequestProject.Vasiu.AffineTorsorGraphIsoOfCanonicalBijective

/-! The SAME affine scheme's invariant projection is an actual finite graph
torsor. The coproduct graph map is an isomorphism, transported through the
literal isoSpec and actual canonical tensor bijection. Label g is ρ(g⁻¹). -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
open FiniteGroupQuotient
variable {O : Type} [CommRing O] {X : Scheme} [IsAffine X]
variable (p : X ⟶ Spec (.of O)) {G : Type} [Group G] [Finite G]
variable (ρ : G →* Aut (Over.mk p))

theorem affineAutInvariantQuotientGraphs_isIso
    (l : G → (X ⟶ pullback p p))
    (hlfst : ∀ g, l g ≫ pullback.fst p p = 𝟙 X)
    (hlsnd : ∀ g, l g ≫ pullback.snd p p = (ρ g).asIso.hom.left)
    (hd : Pairwise (fun g h => Disjoint (Set.range (l g)) (Set.range (l h)))) :
    IsIso (Sigma.desc (affineAutInvariantQuotientGraph p ρ)) := by
  classical
  letI := p.sectionsAlgebra ⊤
  letI := affineAutSectionsAction p ρ
  letI := affineAutSectionsSMulCommClass p ρ
  letI := Fintype.ofFinite G
  let q := affineAutInvariantQuotientProjection p ρ
  let r := quotientProj O Γ(X,⊤) G
  let F := pullback.map q q r r X.isoSpec.hom X.isoSpec.hom (𝟙 _)
    (by simp only [Category.comp_id]; rfl)
    (by simp only [Category.comp_id]; rfl)
  letI : IsIso F := by dsimp [F]; infer_instance
  let s (g : G) := X.isoSpec.inv ≫ affineAutInvariantQuotientGraph p ρ g ≫ F
  have hs₁ (g : G) : s g ≫ pullback.fst r r = 𝟙 _ := by
    simp only [s,F,q,Category.assoc,pullback.map,pullback.lift_fst,
      affineAutInvariantQuotientGraph_fst_assoc,Category.id_comp,Iso.inv_hom_id]
  have hs₂ (g : G) : s g ≫ pullback.snd r r =
      Spec.map (CommRingCat.ofHom
        (MulSemiringAction.toAlgHom (invariantSubalgebra O Γ(X,⊤) G) Γ(X,⊤) g).toRingHom) := by
    simp only [s,F,q,Category.assoc,pullback.map,pullback.lift_snd,
      affineAutInvariantQuotientGraph_snd_assoc]
    change X.isoSpec.inv ≫ (ρ g⁻¹).asIso.hom.left ≫ X.isoSpec.hom =
      Spec.map (CommRingCat.ofHom (affineAutSectionsRingMap p ρ g).toRingHom)
    have hh := congrArg (fun f => f ≫ X.isoSpec.hom) (affineAutSectionsRingMap_spec p ρ g)
    simpa only [Category.assoc,Iso.inv_hom_id,Category.comp_id] using! hh.symm
  have hb := bijective_of_surjective_invariant_torsorMap O Γ(X,⊤) G
    (affineAutSections_invariant_torsorMap_surjective p ρ l hlfst hlsnd hd)
  letI : IsIso (Sigma.desc s) := torsorMap_graphs_isIso_of_bijective
    (invariantSubalgebra O Γ(X,⊤) G) Γ(X,⊤) G s hs₁ hs₂ hb
  let M : (∐ fun _ : G => Spec (.of Γ(X,⊤))) ⟶ (∐ fun _ : G => X) :=
    CategoryTheory.Limits.Sigma.map (fun _ : G => X.isoSpec.inv)
  letI : IsIso M := by dsimp [M]; infer_instance
  have he : M ≫ Sigma.desc (affineAutInvariantQuotientGraph p ρ) ≫ F = Sigma.desc s := by
    apply Sigma.hom_ext
    intro g
    simp [M,s,Category.assoc]
    erw [Sigma.ι_desc]
  have hh : Sigma.desc (affineAutInvariantQuotientGraph p ρ) =
      inv M ≫ Sigma.desc s ≫ inv F := by
    have ht := congrArg (fun f => inv M ≫ f ≫ inv F) he
    simpa only [Category.assoc,IsIso.inv_hom_id_assoc,IsIso.hom_inv_id,Category.comp_id] using! ht
  rw [hh]
  infer_instance

end VasiuICM
#print axioms VasiuICM.affineAutInvariantQuotientGraphs_isIso
