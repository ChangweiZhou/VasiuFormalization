import RequestProject.Vasiu.OriginalAffineRestrictionsCommonOpenStage
import RequestProject.Vasiu.OriginalIntersectionCommonStage
import RequestProject.Vasiu.OriginalRestrictionStageProperties
import RequestProject.Vasiu.CoefficientStageScalarMapPushout

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Open restrictions first, intersection pushouts second, at ONE final
flattened stage of the SAME chosen restriction functor. The second extension
preserves the already obtained open immersions by actual Cartesian base change. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R} {M : A.FiniteAffineFamilyPolynomialModelData U R0}
  {D : Subalgebra R0 R} (F : A.FiniteAffineRestrictionFunctorData M D)

theorem hasOpenRestrictions_extend {E : Subalgebra R0 R} (hDE : D ≤ E)
    (h : F.HasOpenRestrictions) : (F.extend hDE).HasOpenRestrictions := by
  intro a
  letI := h a
  exact coefficientStageScalarMapExtension_isOpenImmersion hDE (F.map a)

theorem exists_common_glue_stage (hD : D.FG) :
    ∃ (E : Subalgebra R0 R) (hDE : D ≤ E), E.FG ∧
      ∃ T : Subalgebra E R, T.FG ∧
        (flattenCoefficientStage E T).FG ∧
        let F' := (F.extend hDE).extend (le_flattenCoefficientStage E T)
        F'.HasOpenRestrictions ∧ F'.HasIntersectionPushouts := by
  obtain ⟨E,hDE,hE,hopen⟩ := A.finiteAffineRestrictions_exists_common_open_stage
    M D hD F.toFiniteAffineRestrictionMapData
  let G := F.extend hDE
  have hG : G.HasOpenRestrictions := hopen
  obtain ⟨T,_,hT,hpush⟩ := G.intersection_squares_common_stage
    (⊥ : Subalgebra E R) Subalgebra.fg_bot
  refine ⟨E,hDE,hE,T,hT,flattenCoefficientStage_fg E hE T hT,?_⟩
  exact ⟨G.hasOpenRestrictions_extend (le_flattenCoefficientStage E T) hG,hpush⟩

end VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.exists_common_glue_stage
