import RequestProject.Vasiu.OriginalToStageGluedCartesian
import RequestProject.Vasiu.OriginalToStageGlued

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

end VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.exists_stageGluedBaseChangeIso
