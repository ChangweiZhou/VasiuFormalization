import RequestProject.Vasiu.OriginalChartToGluedCompatibility

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual glued stage structure map is PRODUCED from the literal
structural maps of all charts, with exact chart readbacks. -/
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R} {M : A.FiniteAffineFamilyPolynomialModelData U R0}
  {D : Subalgebra R0 R} (F : A.FiniteAffineRestrictionFunctorData M D)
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

end VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.exists_originalToStageGlued
