import RequestProject.Vasiu.OriginalStageAtlasStructure
import RequestProject.Vasiu.OriginalChartToStageNaturality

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

/-- Agreement on the actual original pair open, from the SAME restriction
maps and the native stage gluing relation. -/
theorem originalChartToGlued_pair (i j : J) :
    A.carrier.homOfLE ((hp i j).le.trans inf_le_left) ≫
        F.originalChartToStage (c i) ≫ (G).ι i =
      A.carrier.homOfLE ((hp i j).le.trans inf_le_right) ≫
        F.originalChartToStage (c j) ≫ (G).ι j := by
  have hr : (G).t i j ≫ (G).f j i =
      F.stageSpecRestriction (c j) (p i j) ((hp i j).le.trans inf_le_right) := by
    change (F.stageSpecEqualOpenIso (p i j) (p j i) _).hom ≫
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

end VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.originalChartToGlued_pair
