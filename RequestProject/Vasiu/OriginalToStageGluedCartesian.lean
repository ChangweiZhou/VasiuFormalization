import RequestProject.Vasiu.OriginalPairToGluedCartesian
import RequestProject.Vasiu.IsPullbackOfOpenCoverCharts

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

end VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.originalChartToGlued_isPullback
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.originalToStageGlued_isPullback
