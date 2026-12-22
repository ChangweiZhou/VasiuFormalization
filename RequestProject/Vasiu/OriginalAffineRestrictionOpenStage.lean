import RequestProject.Vasiu.OriginalAffineRestrictionDenominators
import RequestProject.Vasiu.OriginalAffineStageScalarRestriction
import RequestProject.Vasiu.OriginalAffineInclusionEventuallyOpen
import Mathlib.RingTheory.FiniteStability

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Original finite principal-cover data makes the SAME chosen restriction
map an open immersion after actual coefficient enlargement. -/
noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R}

def FiniteAffineRestrictionHasOpenStage
    (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (D : Subalgebra R0 R) (F : A.FiniteAffineRestrictionMapData M D)
    (a : A.AffineFamilyRestrictionIndex U) : Prop :=
  ∃ (E : Subalgebra R0 R) (hDE : D ≤ E), E.FG ∧
    ∃ T : Subalgebra E R, T.FG ∧
      IsOpenImmersion (Spec.map (CommRingCat.ofHom
        ((F.extend hDE).stageScalarRestriction T a)))

 theorem finiteAffineRestriction_has_open_stage
    (M : A.FiniteAffineFamilyPolynomialModelData U R0)
    (D : Subalgebra R0 R) (hD : D.FG)
    (F : A.FiniteAffineRestrictionMapData M D)
    (a : A.AffineFamilyRestrictionIndex U)
    {κ : Type w} [Fintype κ] (d : κ → Γ(A.carrier,(U a.1.1).1))
    (hbasic : ∀ i, A.carrier.basicOpen (d i) ≤ (U a.1.2).1)
    (hcover : Ideal.span (Set.range (fun i =>
      (A.carrier.presheaf.map (homOfLE a.2).op) (d i))) = ⊤) :
    A.FiniteAffineRestrictionHasOpenStage M D F a := by
  obtain ⟨E,hDE,hE,b,hb,hfb⟩ := A.finiteAffineRestriction_denominators_descend M D hD F a d
  let bs : κ → M.stageRing E a.1.1 := b
  have hden (i : κ) : A.finiteAffineStageRightComparison M E a.1.1
      (b i ⊗ₜ[E] (1 : R)) = d i :=
    (A.finiteAffineStageRightComparison_tmul_one M E a.1.1 (b i)).trans (hb i)
  obtain ⟨T,hbot,hT,hcovT,hbijT,hopen⟩ := A.affineInclusion_model_eventually_open
    (U a.1.1) (U a.1.2) a.2 d hbasic hcover ((F.extend hDE).stageRestriction a) bs
    (A.finiteAffineStageRightComparison M E a.1.1)
    (A.finiteAffineStageRightComparison M E a.1.2)
    (A.finiteAffineStageRightComparison_restriction M E (F.extend hDE) a)
    hden ⊥ Subalgebra.fg_bot
  exact ⟨E,hDE,hE,T,hT,hopen⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.finiteAffineRestriction_has_open_stage
