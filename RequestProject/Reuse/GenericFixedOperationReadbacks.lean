import RequestProject.Reuse.BaseChangeOperationPackaging
import RequestProject.Reuse.GenericCompatibleOperations

/-! Fixed-model readbacks produce compatibility for the actual
lifted stage operations. Every carrier equality checks both pullback legs. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open AbelianSchemeCore

 def compatibleBaseChangeProjection {Z X S T : Scheme} (p : X ⟶ Z)
    (βE : T ⟶ Z) (βF : S ⟶ Z) (b : S ⟶ T) (hb : b ≫ βE = βF) :
    pullback p βF ⟶ pullback p βE :=
  pullback.map p βF p βE (𝟙 X) b (𝟙 Z) (by simp) (by simpa using! hb.symm)

@[reassoc (attr := simp)] theorem compatibleBaseChangeProjection_fst
    {Z X S T : Scheme} (p : X ⟶ Z) (βE : T ⟶ Z) (βF : S ⟶ Z)
    (b : S ⟶ T) (hb : b ≫ βE = βF) :
    compatibleBaseChangeProjection p βE βF b hb ≫ pullback.fst p βE =
      pullback.fst p βF := by simp [compatibleBaseChangeProjection]

@[reassoc (attr := simp)] theorem compatibleBaseChangeProjection_snd
    {Z X S T : Scheme} (p : X ⟶ Z) (βE : T ⟶ Z) (βF : S ⟶ Z)
    (b : S ⟶ T) (hb : b ≫ βE = βF) :
    compatibleBaseChangeProjection p βE βF b hb ≫ pullback.snd p βE =
      pullback.snd p βF ≫ b := by simp [compatibleBaseChangeProjection]

namespace GenericFixedOperationReadbacks
variable {D K : Type} [CommRing D] [CommRing K] [Algebra D K]
  {X0 T : Scheme} (p0 : X0 ⟶ Spec (.of D)) (βE : T ⟶ Spec (.of D))
variable (A : AbelianSchemeCore (Spec (.of K)))
  (e : pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap D K))) ≅ A.carrier) (he : e.inv ≫ pullback.snd _ _ = A.hom)
  (b : Spec (.of K) ⟶ T) (hb : b ≫ βE = (Spec.map (CommRingCat.ofHom (algebraMap D K))))

 def originalToStage : A.carrier ⟶ pullback p0 βE :=
  e.inv ≫ compatibleBaseChangeProjection p0 βE (Spec.map (CommRingCat.ofHom (algebraMap D K))) b hb

include he in
 theorem originalToStage_over :
    originalToStage p0 βE A e b hb ≫ pullback.snd p0 βE = A.hom ≫ b := by
  rw [originalToStage,Category.assoc,compatibleBaseChangeProjection_snd,← Category.assoc,he]

 theorem identitySource_projection :
    baseChangeIdentitySourceSection p0 (Spec.map (CommRingCat.ofHom (algebraMap D K))) ≫
      compatibleBaseChangeProjection (originalOperationStructure p0 .one) βE (Spec.map (CommRingCat.ofHom (algebraMap D K))) b hb =
    b ≫ baseChangeIdentitySourceSection p0 βE := by
  apply pullback.hom_ext
  · simp only [Category.assoc,compatibleBaseChangeProjection_fst]
    simp only [baseChangeIdentitySourceSection,pullback.lift_fst,pullback.lift_fst_assoc]
    exact hb.symm
  · simp [baseChangeIdentitySourceSection,Category.assoc]

 theorem pair_comparison :
    (originalProductBaseChangeComparison p0 (Spec.map (CommRingCat.ofHom (algebraMap D K))) A.hom e he).hom ≫
      pullback.map A.hom A.hom (pullback.snd p0 βE) (pullback.snd p0 βE)
        (originalToStage p0 βE A e b hb) (originalToStage p0 βE A e b hb) b
        (originalToStage_over p0 βE A e he b hb).symm
        (originalToStage_over p0 βE A e he b hb).symm =
    compatibleBaseChangeProjection (pullback.fst p0 p0 ≫ p0) βE (Spec.map (CommRingCat.ofHom (algebraMap D K))) b hb ≫
      (relativeProductBaseChangeIso p0 βE).hom := by
  apply pullback.hom_ext
  · simp only [pullback.map,pullback.lift_fst,Category.assoc,
      originalProductBaseChangeComparison_hom_fst_assoc,originalToStage,Iso.hom_inv_id_assoc]
    apply pullback.hom_ext <;>
      simp [relativeProductBaseChangeIso,relativeProductBaseChangeHom,
        relativeProductBaseChangeLeft,compatibleBaseChangeProjection,Category.assoc]
  · simp only [pullback.map,pullback.lift_snd,Category.assoc,
      originalProductBaseChangeComparison_hom_snd_assoc,originalToStage,Iso.hom_inv_id_assoc]
    apply pullback.hom_ext <;>
      simp [relativeProductBaseChangeIso,relativeProductBaseChangeHom,
        relativeProductBaseChangeRight,compatibleBaseChangeProjection,Category.assoc]

 theorem exists_compatibleOperations_of_fixed_maps
    (aE : ∀ i, pullback (originalOperationStructure p0 i) βE ⟶ X0)
    (haE : ∀ i, aE i ≫ p0 = pullback.fst _ _ ≫ originalOperationStructure p0 i)
    (hread : ∀ i,
      compatibleBaseChangeProjection (originalOperationStructure p0 i) βE (Spec.map (CommRingCat.ofHom (algebraMap D K))) b hb ≫ aE i =
        originalOperationToFixedModel A p0 e he i) :
    Nonempty (GenericCompatibleOperations.CompatibleOperations A (pullback.snd p0 βE) b
      (originalToStage p0 βE A e b hb) (originalToStage_over p0 βE A e he b hb)) := by
  obtain ⟨oneE,invE,mulE,h1,hi,hm,h1f,hif,hmf⟩ :=
    baseChange_operations_of_fixed_maps p0 βE aE haE
  have honeFixed : b ≫ oneE ≫ pullback.fst p0 βE =
      A.one ≫ e.inv ≫ pullback.fst p0 (Spec.map (CommRingCat.ofHom (algebraMap D K))) := by
    rw [h1f,← Category.assoc,← identitySource_projection p0 βE b hb]
    rw [Category.assoc,hread .one]
    simp only [originalOperationToFixedModel,baseChangeIdentitySourceSection,
      ← Category.assoc,pullback.lift_snd,Category.id_comp]
  have hone : b ≫ oneE = A.one ≫ originalToStage p0 βE A e b hb := by
    apply pullback.hom_ext
    · simpa only [originalToStage,Category.assoc,compatibleBaseChangeProjection_fst] using! honeFixed
    · simp only [Category.assoc,h1,Category.comp_id,originalToStage,
        compatibleBaseChangeProjection_snd]
      rw [← Category.assoc e.inv,he,← Category.assoc A.one,A.one_hom,Category.id_comp]
  have hinvFull : compatibleBaseChangeProjection p0 βE (Spec.map (CommRingCat.ofHom (algebraMap D K))) b hb ≫ invE =
      e.hom ≫ A.inv ≫ originalToStage p0 βE A e b hb := by
    have heh : e.hom ≫ A.hom = pullback.snd p0 (Spec.map (CommRingCat.ofHom (algebraMap D K))) := by
      rw [← he,← Category.assoc,e.hom_inv_id,Category.id_comp]
    apply pullback.hom_ext
    · rw [Category.assoc,hif]
      have hSimpa := hread .inv
      simp only [originalOperationToFixedModel,originalToStage,Category.assoc,
        compatibleBaseChangeProjection_fst] at hSimpa ⊢
      exact hSimpa
    · simp only [Category.assoc,hi,compatibleBaseChangeProjection_snd,originalToStage]
      rw [← Category.assoc e.inv,he,← Category.assoc A.inv,A.inv_hom,
        ← Category.assoc e.hom,heh]
  have hinv : originalToStage p0 βE A e b hb ≫ invE =
      A.inv ≫ originalToStage p0 βE A e b hb := by
    have h := congrArg (fun f => e.inv ≫ f) hinvFull
    simpa only [originalToStage,Category.assoc,Iso.inv_hom_id_assoc] using! h
  have hmulFull :
      compatibleBaseChangeProjection (pullback.fst p0 p0 ≫ p0) βE (Spec.map (CommRingCat.ofHom (algebraMap D K))) b hb ≫
        (relativeProductBaseChangeIso p0 βE).hom ≫ mulE =
      (originalProductBaseChangeComparison p0 (Spec.map (CommRingCat.ofHom (algebraMap D K))) A.hom e he).hom ≫
        A.mul ≫ originalToStage p0 βE A e b hb := by
    apply pullback.hom_ext
    · rw [Category.assoc,Category.assoc,hmf]
      simpa only [originalOperationToFixedModel,originalToStage,Category.assoc,
        compatibleBaseChangeProjection_fst] using! hread .mul
    · simp only [Category.assoc,hm,relativeProductBaseChangeIso_hom_fst_snd,
        compatibleBaseChangeProjection_snd,originalToStage]
      rw [← Category.assoc e.inv,he,← Category.assoc A.mul,A.mul_hom]
      simp only [Category.assoc]
      rw [originalProductBaseChangeComparison_hom_structure_assoc]
  refine ⟨{
      one := oneE
      inv := invE
      mul := mulE
      one_hom := h1
      inv_hom := hi
      mul_hom := hm
      one_readback := hone
      inv_readback := hinv
      mul_readback := ?_ }⟩
  apply (cancel_epi (originalProductBaseChangeComparison p0 (Spec.map (CommRingCat.ofHom (algebraMap D K))) A.hom e he).hom).mp
  rw [← Category.assoc,pair_comparison p0 βE A e he b hb]
  exact hmulFull

end GenericFixedOperationReadbacks
end VasiuICM
#print axioms VasiuICM.GenericFixedOperationReadbacks.identitySource_projection
#print axioms VasiuICM.GenericFixedOperationReadbacks.pair_comparison
#print axioms VasiuICM.GenericFixedOperationReadbacks.exists_compatibleOperations_of_fixed_maps
