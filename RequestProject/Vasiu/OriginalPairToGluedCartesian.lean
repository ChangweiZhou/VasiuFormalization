import RequestProject.Vasiu.OriginalChartToGluedCompatibility
import RequestProject.Vasiu.OriginalChartToStageCartesian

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
    change (F.stageSpecEqualOpenIso (p j i) (p i j) _).hom ≫
      F.stageSpecRestriction (c i) (p i j) _ = _
    simp only [stageSpecEqualOpenIso_hom,stageSpecRestriction_comp]
  have he : F.originalChartToStage (p j i) ≫ ((G).t j i ≫ (G).f i j) =
      A.carrier.homOfLE ((hp j i).le.trans inf_le_right) ≫ F.originalChartToStage (c i) := by
    rw [hr]
    exact F.originalChartToStage_naturality _ _ _
  rw [he,← hq j] at H
  exact H

end VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.originalPairToGlued_isPullback
