import RequestProject.Reuse.ActualStageAtlasGlue
import RequestProject.Reuse.ActualStageAtlasPairSurjective
import RequestProject.Vasiu.GlueDataSeparatedOfPairMaps
import RequestProject.Vasiu.TensorPairRelativeProduct

/-! The actual glued stage structure map is PRODUCED from the literal
structural maps of all charts, with exact chart readbacks. -/
set_option autoImplicit false
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.ActualStageAtlas.RingDiagram
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {D : Type u} [CommRing D] [Algebra D R]
  {B : ι → Type u} [∀ i, CommRing (B i)] [∀ i, Algebra D (B i)]
  (F : RingDiagram A U D B)

variable {J : Type u} (c : J → ι) (p : J → J → ι) (t : J → J → J → ι)
  (hp : ∀ i j, (U (p i j)).1 = (U (c i)).1 ⊓ (U (c j)).1)
  (ht : ∀ i j k, (U (t i j k)).1 = (U (p i j)).1 ⊓ (U (p i k)).1)

variable
    (ho : ∀ i j, IsOpenImmersion
      (F.stageSpecRestriction (c i) (p i j) (((hp i j).le.trans inf_le_left))))
    (hP : ∀ i j k, IsPushout
      (CommRingCat.ofHom (F.stageRestriction ⟨(c i,p i j),((hp i j).le.trans inf_le_left)⟩).toRingHom)
      (CommRingCat.ofHom (F.stageRestriction ⟨(c i,p i k),((hp i k).le.trans inf_le_left)⟩).toRingHom)
      (CommRingCat.ofHom (F.stageRestriction ⟨(p i j,t i j k),((ht i j k).le.trans inf_le_left)⟩).toRingHom)
      (CommRingCat.ofHom (F.stageRestriction ⟨(p i k,t i j k),((ht i j k).le.trans inf_le_right)⟩).toRingHom))
local notation "G" => F.stageAtlasGlueData c p t hp ht ho hP

theorem stageAtlas_pairMap_isClosedImmersion (i j : J)
    (hs : Function.Surjective (Algebra.TensorProduct.lift
      (F.stageRestriction ⟨(c i,p i j),(hp i j).le.trans inf_le_left⟩)
      (F.stageRestriction ⟨(c j,p i j),(hp i j).le.trans inf_le_right⟩)
      (fun _ _ => Commute.all _ _))) :
    IsClosedImmersion (gluePairRelativeProductMap (G)
      (F.stageAtlasStructure c p t hp ht ho hP) i j) := by
  let l := F.stageRestriction ⟨(c i,p i j),(hp i j).le.trans inf_le_left⟩
  let r := F.stageRestriction ⟨(c j,p i j),(hp i j).le.trans inf_le_right⟩
  let E := pullback.congrHom (F.stageAtlas_ι_structure c p t hp ht ho hP i)
    (F.stageAtlas_ι_structure c p t hp ht ho hP j)
  have he : gluePairRelativeProductMap (G) (F.stageAtlasStructure c p t hp ht ho hP) i j ≫
      E.hom = tensorPairToRelativeProduct D (B (c i))
        (B (c j)) (B (p i j)) l r := by
    apply pullback.hom_ext
    · simp only [Category.assoc,E,pullback.congrHom_hom,pullback.map,
        pullback.lift_fst,Category.comp_id]
      dsimp only [stageSpecStructure]
      rw [gluePairRelativeProductMap_fst,tensorPairToRelativeProduct_fst]
      rfl
    · simp only [Category.assoc,E,pullback.congrHom_hom,pullback.map,
        pullback.lift_snd,Category.comp_id]
      dsimp only [stageSpecStructure]
      rw [gluePairRelativeProductMap_snd,tensorPairToRelativeProduct_snd]
      change (F.stageSpecEqualOpenIso (p i j) (p j i) (by rw [hp i j,hp j i,inf_comm])).hom ≫
        F.stageSpecRestriction (c j) (p j i) _ = F.stageSpecRestriction (c j) (p i j) _
      simp only [stageSpecEqualOpenIso_hom,stageSpecRestriction_comp]
  apply (MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion)
    (gluePairRelativeProductMap (G) (F.stageAtlasStructure c p t hp ht ho hP) i j) E.hom).mp
  rw [he]
  exact tensorPairToRelativeProduct_isClosedImmersion D _ _ _ l r hs

/-- The SAME actual stage structure is separated once the produced canonical
pair tensor maps are surjective. No global diagonal property is assumed. -/
theorem stageAtlasStructure_isSeparated_of_pairSurjective
    (hs : ∀ i j : J, Function.Surjective (Algebra.TensorProduct.lift
      (F.stageRestriction ⟨(c i,p i j),(hp i j).le.trans inf_le_left⟩)
      (F.stageRestriction ⟨(c j,p i j),(hp i j).le.trans inf_le_right⟩)
      (fun _ _ => Commute.all _ _))) :
    IsSeparated (F.stageAtlasStructure c p t hp ht ho hP) := by
  letI (i : (G).J) : IsAffine ((G).U i) := by
    change IsAffine (Spec (.of (B (c i))))
    infer_instance
  apply glueData_isSeparated_of_pairMaps (G) (F.stageAtlasStructure c p t hp ht ho hP)
  intro i j
  exact F.stageAtlas_pairMap_isClosedImmersion c p t hp ht ho hP i j (hs i j)

/-- Faithfulness and original separatedness discharge every pair certificate. -/
theorem stageAtlasStructure_isSeparated [Module.FaithfullyFlat D R] :
    IsSeparated (F.stageAtlasStructure c p t hp ht ho hP) := by
  apply F.stageAtlasStructure_isSeparated_of_pairSurjective c p t hp ht ho hP
  intro i j
  exact F.stagePairDiagonal_surjective (c i) (c j) (p i j) (hp i j)

end VasiuICM.ActualStageAtlas.RingDiagram
#print axioms VasiuICM.ActualStageAtlas.RingDiagram.stageAtlas_pairMap_isClosedImmersion
#print axioms VasiuICM.ActualStageAtlas.RingDiagram.stageAtlasStructure_isSeparated_of_pairSurjective

#print axioms VasiuICM.ActualStageAtlas.RingDiagram.stageAtlasStructure_isSeparated
