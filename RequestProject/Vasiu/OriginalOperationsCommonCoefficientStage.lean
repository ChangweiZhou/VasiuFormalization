import RequestProject.Vasiu.FiniteCoefficientFiniteMorphismDescent
import RequestProject.Vasiu.OriginalProductBaseChangeComparison
import RequestProject.Crystalline.AbelianSchemeCore

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The SAME original identity, inverse and multiplication descend at ONE
actual finite coefficient stage. This first payload uses maps to the fixed
model; canonical pullback lifts give the operations over that stage. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
inductive OriginalOperationIndex
  | one | inv | mul
  deriving DecidableEq, Fintype

namespace AbelianSchemeCore
variable {R D : Type u} [CommRing R] [CommRing D] [Algebra D R]
  (A : AbelianSchemeCore (Spec (.of R)))
  {X0 : Scheme.{u}} (p0 : X0 ⟶ Spec (.of D))

def originalOperationSource : OriginalOperationIndex → Scheme.{u}
  | .one => Spec (.of D)
  | .inv => X0
  | .mul => pullback p0 p0

def originalOperationStructure : ∀ i, originalOperationSource p0 i ⟶ Spec (.of D)
  | .one => 𝟙 _
  | .inv => p0
  | .mul => pullback.fst p0 p0 ≫ p0

instance originalOperationStructure_qc [QuasiCompact p0] (i : OriginalOperationIndex) :
    QuasiCompact (originalOperationStructure p0 i) := by
  cases i <;> dsimp [originalOperationStructure] <;> infer_instance

instance originalOperationStructure_qs [QuasiSeparated p0] (i : OriginalOperationIndex) :
    QuasiSeparated (originalOperationStructure p0 i) := by
  cases i <;> dsimp [originalOperationStructure] <;> infer_instance

variable (e : pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≅ A.carrier)
    (he : e.inv ≫ pullback.snd _ _ = A.hom)

def originalOperationToFixedModel : ∀ i,
    pullback (originalOperationStructure p0 i)
      (Spec.map (CommRingCat.ofHom (algebraMap D R))) ⟶ X0
  | .one => pullback.snd _ _ ≫ A.one ≫ e.inv ≫ pullback.fst _ _
  | .inv => e.hom ≫ A.inv ≫ e.inv ≫ pullback.fst _ _
  | .mul => (originalProductBaseChangeComparison p0
      (Spec.map (CommRingCat.ofHom (algebraMap D R))) A.hom e he).hom ≫
        A.mul ≫ e.inv ≫ pullback.fst _ _

theorem originalOperationToFixedModel_over (i : OriginalOperationIndex) :
    originalOperationToFixedModel A p0 e he i ≫ p0 =
      pullback.fst _ _ ≫ originalOperationStructure p0 i := by
  have heh : e.hom ≫ A.hom = pullback.snd _ _ := by
    rw [← he,← Category.assoc,e.hom_inv_id,Category.id_comp]
  cases i with
  | one =>
    dsimp only [originalOperationToFixedModel,originalOperationStructure]
    simp only [Category.assoc]
    rw [pullback.condition,← Category.assoc e.inv,he,← Category.assoc A.one,A.one_hom,
      Category.id_comp]
    all_goals exact pullback.condition.symm
  | inv =>
    dsimp only [originalOperationToFixedModel,originalOperationStructure]
    simp only [Category.assoc]
    rw [pullback.condition,← Category.assoc e.inv,he,← Category.assoc A.inv,A.inv_hom,
      ← Category.assoc e.hom,heh]
  | mul =>
    let β := Spec.map (CommRingCat.ofHom (algebraMap D R))
    let p2 := pullback.fst p0 p0 ≫ p0
    let e2 := originalProductBaseChangeComparison p0 β A.hom e he
    change (e2.hom ≫ A.mul ≫ e.inv ≫ pullback.fst p0 β) ≫ p0 =
      pullback.fst p2 β ≫ p2
    calc
      (e2.hom ≫ A.mul ≫ e.inv ≫ pullback.fst p0 β) ≫ p0 =
          e2.hom ≫ A.mul ≫ e.inv ≫ pullback.snd p0 β ≫ β := by
        simpa only [Category.assoc] using! congrArg
          (fun z => e2.hom ≫ A.mul ≫ e.inv ≫ z)
          (pullback.condition (f := p0) (g := β))
      _ = e2.hom ≫ A.mul ≫ A.hom ≫ β := by rw [← Category.assoc e.inv,he]
      _ = e2.hom ≫ pullback.fst A.hom A.hom ≫ A.hom ≫ β := by
        rw [← Category.assoc A.mul,A.mul_hom,Category.assoc]
      _ = pullback.snd p2 β ≫ β := by
        simpa only [Category.assoc] using! congrArg (fun z => z ≫ β)
          (originalProductBaseChangeComparison_hom_structure p0 β A.hom e he)
      _ = pullback.fst p2 β ≫ p2 := pullback.condition.symm

theorem operations_descend_to_common_finite_coefficient_stage
    [QuasiCompact p0] [QuasiSeparated p0] [LocallyOfFinitePresentation p0] :
    ∃ j : (FiniteCoefficientIndex D R)ᵒᵖ,
      ∃ aE : ∀ i, finiteCoefficientBaseChangeObj (originalOperationStructure p0 i) j ⟶ X0,
        (∀ i, finiteCoefficientBaseChangeProjection (originalOperationStructure p0 i) j ≫
          aE i = originalOperationToFixedModel A p0 e he i) ∧
        (∀ i, aE i ≫ p0 = pullback.fst _ _ ≫ originalOperationStructure p0 i) := by
  exact exists_finite_coefficient_stage_morphism_family
    (originalOperationSource p0) (originalOperationStructure p0) p0
    (originalOperationToFixedModel A p0 e he) (originalOperationToFixedModel_over A p0 e he)

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.AbelianSchemeCore.originalOperationToFixedModel_over
#print axioms VasiuICM.AbelianSchemeCore.operations_descend_to_common_finite_coefficient_stage
