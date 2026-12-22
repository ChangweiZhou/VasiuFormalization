import RequestProject.Vasiu.PushforwardHomSectionKLinear
import RequestProject.Vasiu.TargetOverlapResidueChartVanishing
import RequestProject.Vasiu.OriginalSectionsEqLinearEquiv

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Numerical trace on original source overlap sections. T is an actual global
module Hom (constructed separately), not a supplied numerical pairing.
Both original chart restrictions are killed by proved target residue vanishing. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM.ProjectiveLine

variable (K : Type u) [Field K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (g : X ⟶ P1Proj K) (hg : g ≫ p1Struct K = sX)
    (T : (Scheme.Modules.pushforward g).obj sX.kaehler ⟶ (p1Struct K).kaehler)

def originalPreimageOverlapTraceResidue :
    let W := g ⁻¹ᵁ targetOverlap K
    letI := sX.sectionsAlgebra W
    letI : Module K Γ(sX.kaehler,W) := Module.compHom _ (algebraMap K Γ(X,W))
    Γ(sX.kaehler,W) →ₗ[K] K := by
  let W := g ⁻¹ᵁ targetOverlap K
  letI := sX.sectionsAlgebra W
  letI := (p1Struct K).sectionsAlgebra (targetOverlap K)
  letI : Module K Γ(sX.kaehler,W) := Module.compHom _ (algebraMap K Γ(X,W))
  letI : Module K Γ((p1Struct K).kaehler,targetOverlap K) :=
    Module.compHom _ (algebraMap K Γ(P1Proj K,targetOverlap K))
  exact (targetOverlapResidue K).comp
    (pushforwardHomSectionMapKLinear sX (p1Struct K) g hg sX.kaehler (p1Struct K).kaehler T
      (targetOverlap K))

theorem originalPreimageOverlapTraceResidue_apply
    (s : Γ(sX.kaehler,g ⁻¹ᵁ targetOverlap K)) :
    originalPreimageOverlapTraceResidue K sX g hg T s =
      targetOverlapResidue K (pushforwardHomSectionMap g sX.kaehler (p1Struct K).kaehler T
        (targetOverlap K) s) := rfl

theorem originalPreimageOverlapTraceResidue_zeroRestriction
    (s : Γ(sX.kaehler,g ⁻¹ᵁ U₀ K)) :
    originalPreimageOverlapTraceResidue K sX g hg T
      (sX.kaehler.presheaf.map (homOfLE (g.preimage_mono
        (show targetOverlap K ≤ U₀ K from inf_le_left))).op s) = 0 := by
  rw [originalPreimageOverlapTraceResidue_apply,
    ← pushforwardHomSectionMap_restrict]
  exact targetOverlapResidue_zeroRestriction K _

theorem originalPreimageOverlapTraceResidue_oneRestriction
    (s : Γ(sX.kaehler,g ⁻¹ᵁ U₁ K)) :
    originalPreimageOverlapTraceResidue K sX g hg T
      (sX.kaehler.presheaf.map (homOfLE (g.preimage_mono
        (show targetOverlap K ≤ U₁ K from inf_le_right))).op s) = 0 := by
  rw [originalPreimageOverlapTraceResidue_apply,
    ← pushforwardHomSectionMap_restrict]
  exact targetOverlapResidue_oneRestriction K _

abbrev sourceChartOverlap := (g ⁻¹ᵁ U₀ K) ⊓ (g ⁻¹ᵁ U₁ K)

def originalOverlapTraceResidue :
    let W := sourceChartOverlap K g
    letI := sX.sectionsAlgebra W
    letI : Module K Γ(sX.kaehler,W) := Module.compHom _ (algebraMap K Γ(X,W))
    Γ(sX.kaehler,W) →ₗ[K] K := by
  let W := sourceChartOverlap K g
  let W' := g ⁻¹ᵁ targetOverlap K
  letI := sX.sectionsAlgebra W
  letI := sX.sectionsAlgebra W'
  letI : Module K Γ(sX.kaehler,W) := Module.compHom _ (algebraMap K Γ(X,W))
  letI : Module K Γ(sX.kaehler,W') := Module.compHom _ (algebraMap K Γ(X,W'))
  exact (originalPreimageOverlapTraceResidue K sX g hg T).comp
    (originalSectionsEqLinearEquiv sX sX.kaehler W W'
      (g.preimage_inf (U := U₀ K) (V := U₁ K)).symm).toLinearMap

theorem originalOverlapTraceResidue_apply
    (s : Γ(sX.kaehler,sourceChartOverlap K g)) :
    originalOverlapTraceResidue K sX g hg T s =
      originalPreimageOverlapTraceResidue K sX g hg T
        (sX.kaehler.presheaf.map (eqToHom (g.preimage_inf (U := U₀ K) (V := U₁ K))).op s) := by
  change originalPreimageOverlapTraceResidue K sX g hg T
      (originalSectionsEqLinearEquiv sX sX.kaehler (sourceChartOverlap K g)
        (g ⁻¹ᵁ targetOverlap K)
        (g.preimage_inf (U := U₀ K) (V := U₁ K)).symm s) = _
  rw [originalSectionsEqLinearEquiv_apply]

 theorem originalOverlapTraceResidue_zeroRestriction
    (s : Γ(sX.kaehler,g ⁻¹ᵁ U₀ K)) :
    originalOverlapTraceResidue K sX g hg T
      (sX.kaehler.presheaf.map (homOfLE (show sourceChartOverlap K g ≤ g ⁻¹ᵁ U₀ K from inf_le_left)).op s) = 0 := by
  rw [originalOverlapTraceResidue_apply, ← ConcreteCategory.comp_apply,
    ← CategoryTheory.Functor.map_comp]
  have he : (homOfLE (show sourceChartOverlap K g ≤ g ⁻¹ᵁ U₀ K from inf_le_left)).op ≫
      (eqToHom (g.preimage_inf (U := U₀ K) (V := U₁ K))).op =
      (homOfLE (g.preimage_mono (show targetOverlap K ≤ U₀ K from inf_le_left))).op :=
    Subsingleton.elim _ _
  rw [he]
  exact originalPreimageOverlapTraceResidue_zeroRestriction K sX g hg T s

 theorem originalOverlapTraceResidue_oneRestriction
    (s : Γ(sX.kaehler,g ⁻¹ᵁ U₁ K)) :
    originalOverlapTraceResidue K sX g hg T
      (sX.kaehler.presheaf.map (homOfLE (show sourceChartOverlap K g ≤ g ⁻¹ᵁ U₁ K from inf_le_right)).op s) = 0 := by
  rw [originalOverlapTraceResidue_apply, ← ConcreteCategory.comp_apply,
    ← CategoryTheory.Functor.map_comp]
  have he : (homOfLE (show sourceChartOverlap K g ≤ g ⁻¹ᵁ U₁ K from inf_le_right)).op ≫
      (eqToHom (g.preimage_inf (U := U₀ K) (V := U₁ K))).op =
      (homOfLE (g.preimage_mono (show targetOverlap K ≤ U₁ K from inf_le_right))).op :=
    Subsingleton.elim _ _
  rw [he]
  exact originalPreimageOverlapTraceResidue_oneRestriction K sX g hg T s

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.originalOverlapTraceResidue
#print axioms VasiuICM.ProjectiveLine.originalOverlapTraceResidue_zeroRestriction
#print axioms VasiuICM.ProjectiveLine.originalOverlapTraceResidue_oneRestriction
