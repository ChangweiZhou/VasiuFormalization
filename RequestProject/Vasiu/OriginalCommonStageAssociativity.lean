import RequestProject.Vasiu.OriginalSixLawsFixedModelEventually
import RequestProject.Vasiu.CoefficientTripleTransitionComparison
import RequestProject.Vasiu.CartesianOperationPullback
import RequestProject.Vasiu.CoefficientStageLawReflection

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData
variable {R D : Type u} [CommRing R] [CommRing D] [Algebra D R]
  {A : AbelianSchemeCore (Spec (.of R))}
  {X0 : Scheme.{u}} {p0 : X0 ⟶ Spec (.of D)}
  {e : pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≅ A.carrier}
  {he : e.inv ≫ pullback.snd _ _ = A.hom}
  {j k : (FiniteCoefficientIndex D R)ᵒᵖ}
  (O : A.OriginalCoefficientOperationData p0 e he j) (h : k ⟶ j)

theorem associativity_at_common_stage
    (heq : finiteCoefficientBaseChangeTransition
        (pullback.fst (pullback.fst p0 p0 ≫ p0) p0 ≫ (pullback.fst p0 p0 ≫ p0)) h ≫
        O.groupLawLeft (.inr true) ≫ pullback.fst p0 ((finiteCoefficientSpecStructure D R).app j) =
      finiteCoefficientBaseChangeTransition
        (pullback.fst (pullback.fst p0 p0 ≫ p0) p0 ≫ (pullback.fst p0 p0 ≫ p0)) h ≫
        O.groupLawRight (.inr true) ≫ pullback.fst p0 ((finiteCoefficientSpecStructure D R).app j)) :
    let H := finiteCoefficientBaseChangeTransition_isPullback p0 h
    let m := cartesianOperationMul H O.mul O.mul_hom
    mulFirstTwo (pullback.snd _ _) m (cartesianOperationMul_snd H O.mul O.mul_hom) ≫ m =
      mulLastTwo (pullback.snd _ _) m (cartesianOperationMul_snd H O.mul O.mul_hom) ≫ m := by
  dsimp only
  let H := finiteCoefficientBaseChangeTransition_isPullback p0 h
  let pk := pullback.snd p0 ((finiteCoefficientSpecStructure D R).app k)
  let pj := pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j)
  let p3 := pullback.fst (pullback.fst p0 p0 ≫ p0) p0 ≫ (pullback.fst p0 p0 ≫ p0)
  let tr := finiteCoefficientBaseChangeTransition p0 h
  let b := (finiteCoefficientSpecDiagram D R).map h
  let m := cartesianOperationMul H O.mul O.mul_hom
  let E := relativeTripleBaseChangeIso p0 ((finiteCoefficientSpecStructure D R).app k)
  let Ej := relativeTripleBaseChangeIso p0 ((finiteCoefficientSpecStructure D R).app j)
  have hm : m ≫ pk = pullback.fst pk pk ≫ pk := cartesianOperationMul_snd H O.mul O.mul_hom
  have hq : tr ≫ pj = pk ≫ b := finiteCoefficientBaseChangeTransition_snd p0 h
  let q3 := operationTripleMap pk pj b tr hq
  have hmap : pullback.map pk pk pj pj tr tr b hq.symm hq.symm ≫ O.mul = m ≫ tr :=
    (cartesianOperationMul_fst H O.mul O.mul_hom).symm
  have hf := operationTripleMap_mulFirstTwo pk pj b tr hq m O.mul hm O.mul_hom hmap
  have hl := operationTripleMap_mulLastTwo pk pj b tr hq m O.mul hm O.mul_hom hmap
  have hfword : q3 ≫ mulFirstTwo pj O.mul O.mul_hom ≫ O.mul =
      mulFirstTwo pk m hm ≫ m ≫ tr := by
    rw [← Category.assoc,hf,Category.assoc,hmap]
  have hlword : q3 ≫ mulLastTwo pj O.mul O.mul_hom ≫ O.mul =
      mulLastTwo pk m hm ≫ m ≫ tr := by
    rw [← Category.assoc,hl,Category.assoc,hmap]
  have hcomp : E.hom ≫ q3 = finiteCoefficientBaseChangeTransition p3 h ≫ Ej.hom :=
    coefficientTripleTransition_comparison p0 h
  have hL : (E.hom ≫ mulFirstTwo pk m hm ≫ m) ≫ tr =
      finiteCoefficientBaseChangeTransition p3 h ≫ O.groupLawLeft (.inr true) := by
    calc
      _ = E.hom ≫ (mulFirstTwo pk m hm ≫ m ≫ tr) := by simp only [Category.assoc]
      _ = E.hom ≫ (q3 ≫ mulFirstTwo pj O.mul O.mul_hom ≫ O.mul) := congrArg (fun z => E.hom ≫ z) hfword.symm
      _ = _ := by
        simpa only [Category.assoc] using! congrArg
          (fun z => z ≫ (mulFirstTwo pj O.mul O.mul_hom ≫ O.mul)) hcomp
  have hR : (E.hom ≫ mulLastTwo pk m hm ≫ m) ≫ tr =
      finiteCoefficientBaseChangeTransition p3 h ≫ O.groupLawRight (.inr true) := by
    calc
      _ = E.hom ≫ (mulLastTwo pk m hm ≫ m ≫ tr) := by simp only [Category.assoc]
      _ = E.hom ≫ (q3 ≫ mulLastTwo pj O.mul O.mul_hom ≫ O.mul) := congrArg (fun z => E.hom ≫ z) hlword.symm
      _ = _ := by
        simpa only [Category.assoc] using! congrArg
          (fun z => z ≫ (mulLastTwo pj O.mul O.mul_hom ≫ O.mul)) hcomp
  have hbase : (E.hom ≫ mulFirstTwo pk m hm ≫ m) ≫ pk =
      (E.hom ≫ mulLastTwo pk m hm ≫ m) ≫ pk := by
    simpa only [Category.assoc] using! congrArg (fun z => E.hom ≫ z)
      ((mulFirstTwo_word_structure pk m hm).trans (mulLastTwo_word_structure pk m hm).symm)
  have hh := coefficient_stage_law_of_fixedModel_equality p0 p3 h
    (O.groupLawLeft (.inr true)) (O.groupLawRight (.inr true))
    (E.hom ≫ mulFirstTwo pk m hm ≫ m) (E.hom ≫ mulLastTwo pk m hm ≫ m)
    hL hR hbase heq
  exact (cancel_epi E.hom).mp hh

end VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData
#print axioms VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData.associativity_at_common_stage
