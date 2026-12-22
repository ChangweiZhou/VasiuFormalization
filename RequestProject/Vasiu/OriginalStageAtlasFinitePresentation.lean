import RequestProject.Vasiu.OriginalStageAtlasStructure
import RequestProject.Vasiu.AffineGlueDataQcqs
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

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

theorem stageAtlasStructure_locallyOfFinitePresentation :
    LocallyOfFinitePresentation (F.stageAtlasStructure c p t hp ht ho hP) := by
  apply IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFinitePresentation) (G).openCover
  intro i
  change LocallyOfFinitePresentation ((G).ι i ≫ F.stageAtlasStructure c p t hp ht ho hP)
  rw [F.stageAtlas_ι_structure]
  change LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap D (M.stageRing D (c i)))))
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
  change (algebraMap D (M.stageRing D (c i))).FinitePresentation
  simpa only [RingHom.finitePresentation_algebraMap] using!
    (inferInstance : Algebra.FinitePresentation D (M.stageRing D (c i)))

theorem stageAtlasGlued_quasiSeparatedSpace : QuasiSeparatedSpace (G).glued := by
  letI (i : J) : IsAffine ((G).U i) := by
    change IsAffine (Spec (.of (M.stageRing D (c i))))
    infer_instance
  letI (ij : J × J) : IsAffine ((G).V ij) := by
    change IsAffine (Spec (.of (M.stageRing D (p ij.1 ij.2))))
    infer_instance
  exact affineGlueData_quasiSeparatedSpace (G)

theorem stageAtlasGlued_compactSpace [Finite J] : CompactSpace (G).glued := by
  letI : Finite (G).J := by
    change Finite J
    infer_instance
  letI (i : J) : IsAffine ((G).U i) := by
    change IsAffine (Spec (.of (M.stageRing D (c i))))
    infer_instance
  exact affineGlueData_compactSpace (G)

theorem stageAtlasStructure_quasiCompact [Finite J] :
    QuasiCompact (F.stageAtlasStructure c p t hp ht ho hP) := by
  letI := F.stageAtlasGlued_compactSpace c p t hp ht ho hP
  infer_instance

theorem stageAtlasStructure_quasiSeparated :
    QuasiSeparated (F.stageAtlasStructure c p t hp ht ho hP) := by
  letI := F.stageAtlasGlued_quasiSeparatedSpace c p t hp ht ho hP
  infer_instance

end VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.stageAtlasStructure_locallyOfFinitePresentation
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.stageAtlasGlued_quasiSeparatedSpace
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.stageAtlasStructure_quasiCompact
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.stageAtlasStructure_quasiSeparated
