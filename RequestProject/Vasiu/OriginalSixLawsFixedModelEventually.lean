import RequestProject.Vasiu.OriginalSixLawMapsOverBase
import RequestProject.Vasiu.FiniteCoefficientFiniteEqualityDescent

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! ONE later coefficient stage makes all SIX equations of the SAME original
operations equal after projection to the fixed model. Native Cartesian word
compatibility upgrades these to laws of the canonical pulled operations. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
variable {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]

theorem finiteCoefficient_map_to_fixedBase_over
    {X Y : Scheme.{u}} (p : X ⟶ Spec (.of D)) (q : Y ⟶ Spec (.of D))
    (j : (FiniteCoefficientIndex D R)ᵒᵖ)
    (v : finiteCoefficientBaseChangeObj q j ⟶ finiteCoefficientBaseChangeObj p j)
    (hv : v ≫ pullback.snd _ _ = pullback.snd _ _) :
    (v ≫ pullback.fst _ _) ≫ p = pullback.fst _ _ ≫ q := by
  calc
    (v ≫ pullback.fst _ _) ≫ p = v ≫ (pullback.fst _ _ ≫ p) := Category.assoc ..
    _ = v ≫ (pullback.snd p ((finiteCoefficientSpecStructure D R).app j) ≫
        (finiteCoefficientSpecStructure D R).app j) := congrArg (fun z => v ≫ z) pullback.condition
    _ = pullback.snd q ((finiteCoefficientSpecStructure D R).app j) ≫
        (finiteCoefficientSpecStructure D R).app j := by rw [← Category.assoc,hv]
    _ = pullback.fst _ _ ≫ q := pullback.condition.symm

namespace AbelianSchemeCore.OriginalCoefficientOperationData
variable {A : AbelianSchemeCore (Spec (.of R))}
  {X0 : Scheme.{u}} {p0 : X0 ⟶ Spec (.of D)}
  {e : pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≅ A.carrier}
  {he : e.inv ≫ pullback.snd _ _ = A.hom}
  {j : (FiniteCoefficientIndex D R)ᵒᵖ}
  (O : A.OriginalCoefficientOperationData p0 e he j)

theorem six_laws_fixedModel_eventually
    [QuasiCompact p0] [LocallyOfFiniteType p0] :
    ∃ (k : (FiniteCoefficientIndex D R)ᵒᵖ) (h : k ⟶ j),
      ∀ r : OriginalGroupLawIndex,
        finiteCoefficientBaseChangeTransition (originalGroupLawStructure p0 r) h ≫
          O.groupLawLeft r ≫ pullback.fst p0 ((finiteCoefficientSpecStructure D R).app j) =
        finiteCoefficientBaseChangeTransition (originalGroupLawStructure p0 r) h ≫
          O.groupLawRight r ≫ pullback.fst p0 ((finiteCoefficientSpecStructure D R).app j) := by
  exact finite_coefficient_stage_morphism_family_eventually_equal
    (originalGroupLawSource p0) (originalGroupLawStructure p0) p0 j
    (fun r => O.groupLawLeft r ≫ pullback.fst _ _)
    (fun r => O.groupLawRight r ≫ pullback.fst _ _)
    (fun r => finiteCoefficient_map_to_fixedBase_over p0 _ j _ (O.groupLawLeft_over r))
    (fun r => finiteCoefficient_map_to_fixedBase_over p0 _ j _ (O.groupLawRight_over r))
    (fun r => by
      have H := congrArg
        (fun f => f ≫ pullback.fst p0 ((finiteCoefficientSpecStructure D R).app j))
        (O.groupLaw_ambient r)
      simpa only [Category.assoc] using! H)

end AbelianSchemeCore.OriginalCoefficientOperationData
end VasiuICM
#print axioms VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData.six_laws_fixedModel_eventually
