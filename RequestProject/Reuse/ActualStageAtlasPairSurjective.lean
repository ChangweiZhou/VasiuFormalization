import RequestProject.Reuse.ActualStageAtlasIntersectionPushout
import RequestProject.Vasiu.OriginalAffinePairDiagonalSurjective
import RequestProject.Vasiu.TensorLiftSurjectiveConjugation
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! Actual original separatedness produces surjectivity of the SAME stage
pair tensor map. Faithful scalar extension is the sole descent hypothesis. -/
set_option autoImplicit false
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.ActualStageAtlas.RingDiagram
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {D : Type u} [CommRing D] [Algebra D R]
  {B : ι → Type u} [∀ i, CommRing (B i)] [∀ i, Algebra D (B i)]
  (F : RingDiagram A U D B)
local instance actualStagePairSectionAlgebra (i : ι) : Algebra R Γ(A.carrier,(U i).1) :=
  A.hom.sectionsAlgebra (U i).1

/-- Canonical left-tensor comparison retaining the original R-action. -/
def stageOriginalLeftTensorEquiv (i : ι) : R ⊗[D] B i ≃ₐ[R] Γ(A.carrier,(U i).1) :=
  AlgEquiv.ofCommutes (e := (Algebra.TensorProduct.comm D R (B i)).toRingEquiv.trans
    (F.stageOriginalTensorIso i).commRingCatIsoToRingEquiv) (fun r => by
    exact congrArg (fun q : CommRingCat.of R ⟶ Γ(A.carrier,(U i).1) => q r)
      (F.stageOriginalTensorIso_right i))

theorem stageOriginalLeftTensorEquiv_naturality (i j : ι) (hji : (U j).1 ≤ (U i).1)
    (z : R ⊗[D] B i) :
    F.stageOriginalLeftTensorEquiv j
      (Algebra.TensorProduct.map (AlgHom.id R R) (F.stageRestriction ⟨(i,j),hji⟩) z) =
      A.affineAtlasRestriction (U i).1 (U j).1 hji (F.stageOriginalLeftTensorEquiv i z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r b =>
    exact congrArg (fun q : CommRingCat.of (B i ⊗[D] R) ⟶ Γ(A.carrier,(U j).1) =>
      q (b ⊗ₜ[D] r)) (F.stageOriginalTensorIso_naturality i j hji)
  | add x y hx hy => simp only [map_add,hx,hy]

/-- No stage pair-surjectivity certificate is assumed. -/
theorem stagePairDiagonal_surjective [Module.FaithfullyFlat D R] (i j k : ι)
    (hk : (U k).1 = (U i).1 ⊓ (U j).1) :
    Function.Surjective (Algebra.TensorProduct.lift
      (F.stageRestriction ⟨(i,k),hk.le.trans inf_le_left⟩)
      (F.stageRestriction ⟨(j,k),hk.le.trans inf_le_right⟩) (fun _ _ => Commute.all _ _)) := by
  let l := F.stageRestriction ⟨(i,k),hk.le.trans inf_le_left⟩
  let r := F.stageRestriction ⟨(j,k),hk.le.trans inf_le_right⟩
  let q := Algebra.TensorProduct.lift l r (fun _ _ => Commute.all _ _)
  have hfull : Function.Surjective (Algebra.TensorProduct.lift
      (Algebra.TensorProduct.map (AlgHom.id R R) l)
      (Algebra.TensorProduct.map (AlgHom.id R R) r) (fun _ _ => Commute.all _ _)) := by
    apply tensorLift_surjective_conjugation
      (Algebra.TensorProduct.map (AlgHom.id R R) l)
      (Algebra.TensorProduct.map (AlgHom.id R R) r)
      (A.affineAtlasRestriction (U i).1 (U k).1 (hk.le.trans inf_le_left))
      (A.affineAtlasRestriction (U j).1 (U k).1 (hk.le.trans inf_le_right))
      (F.stageOriginalLeftTensorEquiv i) (F.stageOriginalLeftTensorEquiv j)
      (F.stageOriginalLeftTensorEquiv k)
    · exact F.stageOriginalLeftTensorEquiv_naturality i k _
    · exact F.stageOriginalLeftTensorEquiv_naturality j k _
    · exact A.affineAtlasPairDiagonalMap_surjective (U i) (U j) (U k) hk
  have hs := tensorLift_leftCoefficient_surjective l r hfull
  have hs' : Function.Surjective (q.toLinearMap.lTensor R) := by
    convert hs using 1
    -- Mathlib v4.31: `convert` leaves the comparison of the two tensor maps.
    all_goals first
      | rfl
      | with_unfolding_all rfl
      | (funext x
         induction x using TensorProduct.induction_on with
         | zero => simp
         | tmul a b => rfl
         | add x y hx hy => simp only [map_add, hx, hy])
  exact (Module.FaithfullyFlat.lTensor_surjective_iff_surjective D R q.toLinearMap).mp hs'

end VasiuICM.ActualStageAtlas.RingDiagram
#print axioms VasiuICM.ActualStageAtlas.RingDiagram.stageOriginalLeftTensorEquiv_naturality
#print axioms VasiuICM.ActualStageAtlas.RingDiagram.stagePairDiagonal_surjective
