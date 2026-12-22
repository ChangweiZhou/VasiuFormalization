import RequestProject.Vasiu.CartesianUnitInverseWords
import RequestProject.Vasiu.OriginalCoefficientUnitInverseWordReadbacks
import RequestProject.Vasiu.FiniteCoefficientFiniteEqualityDescent

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The four genuine unit/inverse laws hold at ONE later coefficient stage
for the canonically pulled-back SAME original operations. Associativity and
commutativity are not asserted by this endpoint. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData
variable {R D : Type u} [CommRing R] [CommRing D] [Algebra D R]
  {A : AbelianSchemeCore (Spec (.of R))}
  {X0 : Scheme.{u}} {p0 : X0 ⟶ Spec (.of D)}
  {e : pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≅ A.carrier}
  {he : e.inv ≫ pullback.snd _ _ = A.hom}
  {j : (FiniteCoefficientIndex D R)ᵒᵖ}
  (O : A.OriginalCoefficientOperationData p0 e he j)

private theorem fixedStageEndomorphism_over (v : finiteCoefficientBaseChangeObj p0 j ⟶
    finiteCoefficientBaseChangeObj p0 j) (hv : v ≫ (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j)) = (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j))) :
    (v ≫ (pullback.fst p0 ((finiteCoefficientSpecStructure D R).app j))) ≫ p0 = (pullback.fst p0 ((finiteCoefficientSpecStructure D R).app j)) ≫ p0 := by
  calc
    (v ≫ (pullback.fst p0 ((finiteCoefficientSpecStructure D R).app j))) ≫ p0 = v ≫ ((pullback.fst p0 ((finiteCoefficientSpecStructure D R).app j)) ≫ p0) := Category.assoc ..
    _ = v ≫ ((pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j)) ≫ (finiteCoefficientSpecStructure D R).app j) :=
      congrArg (fun z => v ≫ z) pullback.condition
    _ = (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j)) ≫ (finiteCoefficientSpecStructure D R).app j := by rw [← Category.assoc,hv]
    _ = (pullback.fst p0 ((finiteCoefficientSpecStructure D R).app j)) ≫ p0 := pullback.condition.symm

theorem unit_inverse_laws_eventually
    [QuasiCompact p0] [LocallyOfFiniteType p0] :
    ∃ (k : (FiniteCoefficientIndex D R)ᵒᵖ) (h : k ⟶ j),
      let H := finiteCoefficientBaseChangeTransition_isPullback p0 h
      let oneK := cartesianOperationOne H O.one O.one_hom
      let invK := cartesianOperationInv H O.inv O.inv_hom
      let mulK := cartesianOperationMul H O.mul O.mul_hom
      ∀ r : UnitInverseWordIndex,
        unitInverseWord (pullback.snd _ _) oneK invK
          (cartesianOperationOne_snd H O.one O.one_hom)
          (cartesianOperationInv_snd H O.inv O.inv_hom) mulK r =
        unitInverseWordTarget (pullback.snd _ _) oneK r := by
  let w := unitInverseWord (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j)) O.one O.inv O.one_hom O.inv_hom O.mul
  let z := unitInverseWordTarget (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j)) O.one
  have hw (r) : w r ≫ (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j)) = (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j)) :=
    unitInverseWord_over (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j)) O.one O.inv O.one_hom O.inv_hom O.mul O.mul_hom r
  have hz (r) : z r ≫ (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j)) = (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j)) := unitInverseWordTarget_over (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j)) O.one O.one_hom r
  have hamb (r) : finiteCoefficientBaseChangeProjection p0 j ≫ w r =
      finiteCoefficientBaseChangeProjection p0 j ≫ z r := by
    obtain ⟨h1,h2,h3,h4⟩ := O.unit_inverse_words_ambient
    cases r with
    | leftUnit => simpa only [w,z,unitInverseWord,unitInverseGraph,unitInverseWordTarget,
        Category.comp_id] using h1
    | rightUnit => simpa only [w,z,unitInverseWord,unitInverseGraph,unitInverseWordTarget,
        Category.comp_id] using h2
    | leftInverse => simpa only [w,z,unitInverseWord,unitInverseGraph,unitInverseWordTarget] using! h3
    | rightInverse => simpa only [w,z,unitInverseWord,unitInverseGraph,unitInverseWordTarget] using! h4
  obtain ⟨k,h,heq⟩ := finite_coefficient_stage_morphism_family_eventually_equal
    (fun _ : UnitInverseWordIndex => X0) (fun _ => p0) p0 j
    (fun r => w r ≫ (pullback.fst p0 ((finiteCoefficientSpecStructure D R).app j))) (fun r => z r ≫ (pullback.fst p0 ((finiteCoefficientSpecStructure D R).app j)))
    (fun r => fixedStageEndomorphism_over (w r) (hw r))
    (fun r => fixedStageEndomorphism_over (z r) (hz r))
    (fun r => by simpa only [Category.assoc] using! congrArg (fun f => f ≫ (pullback.fst p0 ((finiteCoefficientSpecStructure D R).app j))) (hamb r))
  refine ⟨k,h,?_⟩
  dsimp only
  intro r
  let H := finiteCoefficientBaseChangeTransition_isPullback p0 h
  have hF := finiteCoefficientBaseChangeTransition_fst p0 h
  have hW := cartesian_unitInverseWord_naturality (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j)) O.one O.inv O.one_hom O.inv_hom
    H O.mul O.mul_hom r
  have hZ := cartesian_unitInverseWordTarget_naturality (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app j)) O.one O.one_hom H r
  apply pullback.hom_ext
  · calc
      _ = (unitInverseWord (pullback.snd _ _)
          (cartesianOperationOne H O.one O.one_hom)
          (cartesianOperationInv H O.inv O.inv_hom)
          (cartesianOperationOne_snd H O.one O.one_hom)
          (cartesianOperationInv_snd H O.inv O.inv_hom)
          (cartesianOperationMul H O.mul O.mul_hom) r ≫
            finiteCoefficientBaseChangeTransition p0 h) ≫ (pullback.fst p0 ((finiteCoefficientSpecStructure D R).app j)) := by rw [Category.assoc,hF]
      _ = (finiteCoefficientBaseChangeTransition p0 h ≫ w r) ≫ (pullback.fst p0 ((finiteCoefficientSpecStructure D R).app j)) := by rw [hW]
      _ = (finiteCoefficientBaseChangeTransition p0 h ≫ z r) ≫ (pullback.fst p0 ((finiteCoefficientSpecStructure D R).app j)) := by
        simpa only [Category.assoc] using! heq r
      _ = _ := by rw [← hZ,Category.assoc,hF]
  · rw [unitInverseWord_over _ _ _ _ _ _ (cartesianOperationMul_snd H O.mul O.mul_hom),
      unitInverseWordTarget_over _ _ (cartesianOperationOne_snd H O.one O.one_hom)]

end VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData
#print axioms VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData.unit_inverse_laws_eventually
