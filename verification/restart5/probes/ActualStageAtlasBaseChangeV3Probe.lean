import RequestProject.Reuse.ActualStageAtlasGlue
import RequestProject.Reuse.ActualStageAtlasChartGeometry
import RequestProject.Vasiu.IsPullbackOfOpenCoverCharts

set_option autoImplicit false
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.ActualStageAtlas.RingDiagram

/- Adapted body: RequestProject/Vasiu/OriginalChartToGluedCompatibility.lean; only ring-diagram context generalized. -/
section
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

/-- Agreement on the actual original pair open, from the SAME restriction
maps and the native stage gluing relation. -/
theorem originalChartToGlued_pair (i j : J) :
    A.carrier.homOfLE ((hp i j).le.trans inf_le_left) ≫
        F.originalChartToStage (c i) ≫ (G).ι i =
      A.carrier.homOfLE ((hp i j).le.trans inf_le_right) ≫
        F.originalChartToStage (c j) ≫ (G).ι j := by
  have hr : (G).t i j ≫ (G).f j i =
      F.stageSpecRestriction (c j) (p i j) ((hp i j).le.trans inf_le_right) := by
    change (F.stageSpecEqualOpenIso (p i j) (p j i) (by rw [hp i j,hp j i,inf_comm])).hom ≫
      F.stageSpecRestriction (c j) (p j i) _ = _
    simp only [stageSpecEqualOpenIso_hom,stageSpecRestriction_comp]
  calc
    _ = F.originalChartToStage (p i j) ≫ (G).f i j ≫ (G).ι i := by
      rw [← Category.assoc,← F.originalChartToStage_naturality]
      rfl
    _ = F.originalChartToStage (p i j) ≫ (G).t i j ≫ (G).f j i ≫ (G).ι j := by
      rw [(G).toGlueData.glue_condition]
    _ = F.originalChartToStage (p i j) ≫
        F.stageSpecRestriction (c j) (p i j) ((hp i j).le.trans inf_le_right) ≫ (G).ι j := by
      rw [← Category.assoc ((G).t i j),hr]
    _ = _ := by rw [← Category.assoc,F.originalChartToStage_naturality,Category.assoc]

end

/- Adapted body: RequestProject/Vasiu/OriginalToStageGlued.lean; only ring-diagram context generalized. -/
section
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

private theorem originalPair_isPullback {X : Scheme} (U V W : X.Opens)
    (h : W = U ⊓ V) :
    IsPullback (X.homOfLE (h.le.trans inf_le_left))
      (X.homOfLE (h.le.trans inf_le_right)) U.ι V.ι := by
  subst W
  exact isPullback_opens_inf U V

/-- The actual original carrier maps to the native stage gluing, with every
chart readback and its exact coefficient-base structural square retained. -/
theorem exists_originalToStageGlued
    (hcover : (⨆ i : J, (U (c i)).1) = ⊤) :
    ∃ q : A.carrier ⟶ (G).glued,
      (∀ i : J, (U (c i)).1.ι ≫ q = F.originalChartToStage (c i) ≫ (G).ι i) ∧
      q ≫ F.stageAtlasStructure c p t hp ht ho hP =
        A.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap D R)) := by
  let C := A.carrier.openCoverOfIsOpenCover (fun i : J => (U (c i)).1) hcover
  let maps (i : J) : C.X i ⟶ (G).glued := F.originalChartToStage (c i) ≫ (G).ι i
  have hcompat (i j : J) :
      pullback.fst (C.f i) (C.f j) ≫ maps i = pullback.snd _ _ ≫ maps j := by
    dsimp only [C,Scheme.openCoverOfIsOpenCover_f]
    rw [← cancel_epi (originalPair_isPullback (U (c i)).1 (U (c j)).1
      (U (p i j)).1 (hp i j)).isoPullback.hom]
    simp only [Category.assoc,IsPullback.isoPullback_hom_fst_assoc,
      IsPullback.isoPullback_hom_snd_assoc]
    exact F.originalChartToGlued_pair c p t hp ht ho hP i j
  let q := C.glueMorphisms maps hcompat
  have hq (i : J) : (U (c i)).1.ι ≫ q = maps i := C.ι_glueMorphisms maps hcompat i
  refine ⟨q,hq,?_⟩
  apply C.hom_ext
  intro i
  change (U (c i)).1.ι ≫ q ≫ _ = (U (c i)).1.ι ≫ A.hom ≫ _
  rw [← Category.assoc,hq]
  dsimp only [maps]
  rw [Category.assoc,F.stageAtlas_ι_structure]
  exact F.originalChartToStage_structure (c i)

end

/- Adapted body: RequestProject/Vasiu/OriginalPairToGluedCartesian.lean; only ring-diagram context generalized. -/
section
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

/-- The actual original pair square over the glued stage is Cartesian.
This uses BOTH the native stage overlap and the actual original chart
base-change square, not the invalid inference from chart isomorphisms alone. -/
theorem originalPairToGlued_isPullback
    (q : A.carrier ⟶ (G).glued)
    (hq : ∀ i : J, (U (c i)).1.ι ≫ q = F.originalChartToStage (c i) ≫ (G).ι i)
    (i j : J) :
    IsPullback
      (A.carrier.homOfLE ((hp j i).le.trans inf_le_left))
      (A.carrier.homOfLE ((hp j i).le.trans inf_le_right) ≫ F.originalChartToStage (c i))
      ((U (c j)).1.ι ≫ q) ((G).ι i) := by
  have Hs : IsPullback ((G).f j i) ((G).t j i ≫ (G).f i j) ((G).ι j) ((G).ι i) :=
    IsPullback.of_isLimit ((G).vPullbackConeIsLimit j i)
  have Hi := (F.originalChartToStage_inclusion_isPullback (c j) (p j i)
    ((hp j i).le.trans inf_le_left)).flip
  change IsPullback (A.carrier.homOfLE ((hp j i).le.trans inf_le_left))
    (F.originalChartToStage (p j i)) (F.originalChartToStage (c j)) ((G).f j i) at Hi
  have H := Hi.paste_vert Hs
  have hr : (G).t j i ≫ (G).f i j =
      F.stageSpecRestriction (c i) (p j i) ((hp j i).le.trans inf_le_right) := by
    change (F.stageSpecEqualOpenIso (p j i) (p i j) (by rw [hp j i,hp i j,inf_comm])).hom ≫
      F.stageSpecRestriction (c i) (p i j) _ = _
    simp only [stageSpecEqualOpenIso_hom,stageSpecRestriction_comp]
  have he : F.originalChartToStage (p j i) ≫ ((G).t j i ≫ (G).f i j) =
      A.carrier.homOfLE ((hp j i).le.trans inf_le_right) ≫ F.originalChartToStage (c i) := by
    rw [hr]
    exact F.originalChartToStage_naturality _ _ _
  rw [he,← hq j] at H
  exact H

end

/- Adapted body: RequestProject/Vasiu/OriginalToStageGluedCartesian.lean; only ring-diagram context generalized. -/
section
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

theorem originalChartToGlued_isPullback
    (hcover : (⨆ i : J, (U (c i)).1) = ⊤)
    (q : A.carrier ⟶ (G).glued)
    (hq : ∀ i : J, (U (c i)).1.ι ≫ q = F.originalChartToStage (c i) ≫ (G).ι i)
    (i : J) :
    IsPullback (U (c i)).1.ι (F.originalChartToStage (c i)) q ((G).ι i) := by
  let C := A.carrier.openCoverOfIsOpenCover (fun j : J => (U (c j)).1) hcover
  apply isPullback_of_openCover_charts (U (c i)).1.ι (F.originalChartToStage (c i))
    q ((G).ι i) C (fun j => (U (p j i)).1.toScheme)
    (fun j => A.carrier.homOfLE ((hp j i).le.trans inf_le_right))
    (fun j => A.carrier.homOfLE ((hp j i).le.trans inf_le_left))
  · intro j
    exact (isPullback_opens_of_eq (U (c j)).1 (U (c i)).1 (U (p j i)).1 (hp j i)).flip
  · intro j
    exact F.originalPairToGlued_isPullback c p t hp ht ho hP q hq i j

/-- The native stage gluing really base-changes to the original family.
The first cover application identified actual overlaps; the second uses
both projection readbacks of the constructed affine chart comparison. -/
theorem originalToStageGlued_isPullback
    (hcover : (⨆ i : J, (U (c i)).1) = ⊤)
    (q : A.carrier ⟶ (G).glued)
    (hq : ∀ i : J, (U (c i)).1.ι ≫ q = F.originalChartToStage (c i) ≫ (G).ι i) :
    IsPullback q A.hom (F.stageAtlasStructure c p t hp ht ho hP)
      (Spec.map (CommRingCat.ofHom (algebraMap D R))) := by
  apply isPullback_of_openCover_charts q A.hom
    (F.stageAtlasStructure c p t hp ht ho hP)
    (Spec.map (CommRingCat.ofHom (algebraMap D R))) (G).openCover
    (fun i => (U (c i)).1.toScheme) (fun i => (U (c i)).1.ι)
    (fun i => F.originalChartToStage (c i))
  · intro i
    exact F.originalChartToGlued_isPullback c p t hp ht ho hP hcover q hq i
  · intro i
    change IsPullback (F.originalChartToStage (c i)) ((U (c i)).1.ι ≫ A.hom)
      ((G).ι i ≫ F.stageAtlasStructure c p t hp ht ho hP) _
    rw [F.stageAtlas_ι_structure]
    exact F.originalChartToStage_isPullback (c i)

end

/- Adapted body: RequestProject/Vasiu/OriginalStageGluedBaseChangeIso.lean; only ring-diagram context generalized. -/
section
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

/-- A genuine two-sided isomorphism with the ORIGINAL carrier, obtained
from the produced global Cartesian square. The literal chart and original
structural readbacks are retained; no recovered-model premise is assumed. -/
theorem exists_stageGluedBaseChangeIso
    (hcover : (⨆ i : J, (U (c i)).1) = ⊤) :
    ∃ e : pullback (F.stageAtlasStructure c p t hp ht ho hP)
        (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≅ A.carrier,
      (∀ i : J, (U (c i)).1.ι ≫ e.inv ≫ pullback.fst _ _ =
        F.originalChartToStage (c i) ≫ (G).ι i) ∧
      e.inv ≫ pullback.snd _ _ = A.hom := by
  obtain ⟨q,hq,_⟩ := F.exists_originalToStageGlued c p t hp ht ho hP hcover
  let H := F.originalToStageGlued_isPullback c p t hp ht ho hP hcover q hq
  refine ⟨H.isoPullback.symm,?_,?_⟩
  · intro i
    rw [Iso.symm_inv,H.isoPullback_hom_fst]
    exact hq i
  · exact H.isoPullback_hom_snd

end

end VasiuICM.ActualStageAtlas.RingDiagram
#print axioms VasiuICM.ActualStageAtlas.RingDiagram.stageChartPullbackIso
#print axioms VasiuICM.ActualStageAtlas.RingDiagram.stageChartPullbackIso_inv_fst
#print axioms VasiuICM.ActualStageAtlas.RingDiagram.stageChartPullbackIso_inv_snd
#print axioms VasiuICM.ActualStageAtlas.RingDiagram.exists_stageGluedBaseChangeIso
