import RequestProject.Vasiu.OriginalCommonCoefficientOperationReadbacks
import RequestProject.Vasiu.CoefficientPairTransitionComparison
import RequestProject.Vasiu.CartesianOperationPullback

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Exact original readbacks survive further coefficient stages for the
SAME canonical pulled operations. -/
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
local notation "H" => finiteCoefficientBaseChangeTransition_isPullback p0 h

 theorem extended_one_readback :
    (finiteCoefficientSpecCone D R).π.app k ≫
      cartesianOperationOne H O.one O.one_hom ≫
        pullback.fst p0 ((finiteCoefficientSpecStructure D R).app k) =
      A.one ≫ e.inv ≫ pullback.fst _ _ := by
  rw [← finiteCoefficientBaseChangeTransition_fst p0 h]
  rw [← Category.assoc (cartesianOperationOne H O.one O.one_hom),cartesianOperationOne_fst]
  simp only [Category.assoc]
  rw [← Category.assoc,(finiteCoefficientSpecCone D R).w h]
  exact O.one_readback

 theorem extended_inv_readback :
    finiteCoefficientBaseChangeProjection p0 k ≫
      cartesianOperationInv H O.inv O.inv_hom ≫
        pullback.fst p0 ((finiteCoefficientSpecStructure D R).app k) =
      e.hom ≫ A.inv ≫ e.inv ≫ pullback.fst _ _ := by
  rw [← finiteCoefficientBaseChangeTransition_fst p0 h]
  rw [← Category.assoc (cartesianOperationInv H O.inv O.inv_hom),cartesianOperationInv_fst]
  simp only [Category.assoc]
  have hw := (finiteCoefficientBaseChangeCone p0).w h
  change finiteCoefficientBaseChangeProjection p0 k ≫ finiteCoefficientBaseChangeTransition p0 h =
    finiteCoefficientBaseChangeProjection p0 j at hw
  rw [← Category.assoc,hw]
  exact O.inv_readback

 theorem extended_mul_readback :
    finiteCoefficientBaseChangeProjection (pullback.fst p0 p0 ≫ p0) k ≫
      (relativeProductBaseChangeIso p0 ((finiteCoefficientSpecStructure D R).app k)).hom ≫
        cartesianOperationMul H O.mul O.mul_hom ≫
          pullback.fst p0 ((finiteCoefficientSpecStructure D R).app k) =
      (originalProductBaseChangeComparison p0
        (Spec.map (CommRingCat.ofHom (algebraMap D R))) A.hom e he).hom ≫
        A.mul ≫ e.inv ≫ pullback.fst _ _ := by
  rw [← finiteCoefficientBaseChangeTransition_fst p0 h]
  rw [← Category.assoc (cartesianOperationMul H O.mul O.mul_hom),cartesianOperationMul_fst]
  change finiteCoefficientBaseChangeProjection (pullback.fst p0 p0 ≫ p0) k ≫
      (relativeProductBaseChangeIso p0 ((finiteCoefficientSpecStructure D R).app k)).hom ≫
        (coefficientPairTransition p0 h ≫ O.mul) ≫
          pullback.fst p0 ((finiteCoefficientSpecStructure D R).app j) = _
  simp only [Category.assoc]
  rw [← Category.assoc (relativeProductBaseChangeIso p0 ((finiteCoefficientSpecStructure D R).app k)).hom,
    coefficientPairTransition_comparison]
  simp only [Category.assoc]
  have hw := (finiteCoefficientBaseChangeCone (pullback.fst p0 p0 ≫ p0)).w h
  change finiteCoefficientBaseChangeProjection (pullback.fst p0 p0 ≫ p0) k ≫
    finiteCoefficientBaseChangeTransition (pullback.fst p0 p0 ≫ p0) h =
    finiteCoefficientBaseChangeProjection (pullback.fst p0 p0 ≫ p0) j at hw
  rw [← Category.assoc,hw]
  exact O.mul_readback

def extend : A.OriginalCoefficientOperationData p0 e he k where
  one := cartesianOperationOne H O.one O.one_hom
  inv := cartesianOperationInv H O.inv O.inv_hom
  mul := cartesianOperationMul H O.mul O.mul_hom
  one_hom := cartesianOperationOne_snd H O.one O.one_hom
  inv_hom := cartesianOperationInv_snd H O.inv O.inv_hom
  mul_hom := cartesianOperationMul_snd H O.mul O.mul_hom
  one_readback := O.extended_one_readback h
  inv_readback := O.extended_inv_readback h
  mul_readback := O.extended_mul_readback h

end VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData
#print axioms VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData.extend
