import RequestProject.Vasiu.OriginalAffineRestrictionOpenStage
import RequestProject.Vasiu.OriginalPrincipalInclusionModelStage

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The SAME original principal-piece restriction acquires a stage with
actual localization and exact principal-open image, not just openness. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R}

def FiniteAffineRestrictionHasPrincipalStage
    (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (D : Subalgebra R0 R) (F : A.FiniteAffineRestrictionMapData M D)
    (a : A.AffineFamilyRestrictionIndex U) (d : Γ(A.carrier,(U a.1.1).1)) : Prop :=
  ∃ (E : Subalgebra R0 R) (hDE : D ≤ E), E.FG ∧
    ∃ b : M.stageRing E a.1.1,
      M.iso a.1.1 (tensorCoefficientMap E b) = d ∧
      ∃ T : Subalgebra E R, T.FG ∧
        PrincipalMapCertificate ((F.extend hDE).stageScalarRestriction T a)
          (b ⊗ₜ[E] (1 : T))


/-- Keep a fixed, already shared denominator rather than choosing another lift.
This form can be used after descending an entire original chart-cover family. -/
theorem finiteAffineRestriction_principal_stage_of_readback
    (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (E : Subalgebra R0 R) (F : A.FiniteAffineRestrictionMapData M E)
    (a : A.AffineFamilyRestrictionIndex U) (d : Γ(A.carrier,(U a.1.1).1))
    (hV : (U a.1.2).1 = A.carrier.basicOpen d)
    (b : M.stageRing E a.1.1)
    (hb : M.iso a.1.1 (tensorCoefficientMap E b) = d) :
    ∃ T : Subalgebra E R, T.FG ∧
      PrincipalMapCertificate (F.stageScalarRestriction T a) (b ⊗ₜ[E] (1 : T)) := by
  have hden : A.finiteAffineStageRightComparison M E a.1.1
      (b ⊗ₜ[E] (1 : R)) = d :=
    (A.finiteAffineStageRightComparison_tmul_one M E a.1.1 b).trans hb
  obtain ⟨T,hbot,hT,hcert⟩ := A.principalInclusion_model_eventually_localization
    (U a.1.1) (U a.1.2) a.2 d hV (F.stageRestriction a) b
    (A.finiteAffineStageRightComparison M E a.1.1)
    (A.finiteAffineStageRightComparison M E a.1.2)
    (A.finiteAffineStageRightComparison_restriction M E F a)
    hden ⊥ Subalgebra.fg_bot
  exact ⟨T,hT,hcert⟩

 theorem finiteAffineRestriction_has_principal_stage
    (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (D : Subalgebra R0 R) (hD : D.FG)
    (F : A.FiniteAffineRestrictionMapData M D)
    (a : A.AffineFamilyRestrictionIndex U) (d : Γ(A.carrier,(U a.1.1).1))
    (hV : (U a.1.2).1 = A.carrier.basicOpen d) :
    A.FiniteAffineRestrictionHasPrincipalStage M D F a d := by
  obtain ⟨E,hDE,hE,bs,hbs,hfbs⟩ :=
    A.finiteAffineRestriction_denominators_descend M D hD F a (fun _ : Unit => d)
  let b : M.stageRing E a.1.1 := bs ()
  have hb : M.iso a.1.1 (tensorCoefficientMap E b) = d := hbs ()
  obtain ⟨T,hT,hcert⟩ := A.finiteAffineRestriction_principal_stage_of_readback
    M E (F.extend hDE) a d hV b hb
  exact ⟨E,hDE,hE,b,hb,T,hT,hcert⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.finiteAffineRestriction_has_principal_stage

#print axioms VasiuICM.AbelianSchemeCore.finiteAffineRestriction_principal_stage_of_readback
