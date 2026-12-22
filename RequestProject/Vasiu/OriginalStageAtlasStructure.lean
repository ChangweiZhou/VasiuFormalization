import RequestProject.Vasiu.OriginalStageAtlasGlueData
import RequestProject.Vasiu.OriginalStageSpecStructure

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

theorem stageAtlasGlueData_f_structure (i j : J) :
    (G).f i j ≫ F.stageSpecStructure (c i) = F.stageSpecStructure (p i j) := by
  change F.stageSpecRestriction (c i) (p i j) _ ≫ F.stageSpecStructure (c i) = _
  exact F.stageSpecRestriction_structure _ _ _

theorem stageAtlasGlueData_t_structure (i j : J) :
    (G).t i j ≫ F.stageSpecStructure (p j i) = F.stageSpecStructure (p i j) := by
  change (F.stageSpecEqualOpenIso (p i j) (p j i) _).hom ≫
    F.stageSpecStructure (p j i) = _
  exact F.stageSpecEqualOpenIso_structure _ _ _

/-- No structural morphism is assumed: native gluing descends the actual maps. -/
def stageAtlasStructure : (G).glued ⟶ Spec (.of D) := by
  fapply Multicoequalizer.desc
  · exact fun i => F.stageSpecStructure (c i)
  rintro ⟨i,j⟩
  change (G).f i j ≫ F.stageSpecStructure (c i) =
    ((G).t i j ≫ (G).f j i) ≫ F.stageSpecStructure (c j)
  rw [Category.assoc,stageAtlasGlueData_f_structure,stageAtlasGlueData_f_structure,
    stageAtlasGlueData_t_structure]

@[reassoc]
theorem stageAtlas_ι_structure (i : J) :
    (G).ι i ≫ F.stageAtlasStructure c p t hp ht ho hP = F.stageSpecStructure (c i) :=
  Multicoequalizer.π_desc _ _ _ _ _

end VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.stageAtlasStructure
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.stageAtlas_ι_structure
