import RequestProject.Vasiu.OriginalTwoAxisRigidity
import RequestProject.Vasiu.PointedGroupMorphismDefectCancellation
import Mathlib.AlgebraicGeometry.Morphisms.Separated

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! A pointed morphism from the ORIGINAL relative-one abelian scheme to an
independently specified separated commutative group scheme preserves the
actual multiplication. This is proved by scheme-theoretic two-axis rigidity,
not by replacing the target group law with a transported one. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore

theorem pointed_morphism_multiplication_compatibility
    {S : Scheme.{u}} (A : AbelianSchemeCore S)
    [SmoothOfRelativeDimension 1 A.hom]
    (H : CommGroupSchemeOver S) [IsSeparated H.hom]
    (f : A.carrier ⟶ H.carrier) (hf : f ≫ H.hom = A.hom)
    (hpoint : A.one ≫ f = H.one) :
    A.mul ≫ f =
      pullback.lift (pullback.fst A.hom A.hom ≫ f) (pullback.snd A.hom A.hom ≫ f)
        (by simp only [Category.assoc,hf]; exact pullback.condition) ≫ H.mul := by
  let G := A.toCommGroupSchemeOver
  let δ := PointedGroupMorphismDefect.defect G H f hf
  letI : IsClosedImmersion (H.one ≫ H.hom) := by rw [H.one_hom]; infer_instance
  letI : IsClosedImmersion H.one := IsClosedImmersion.of_comp H.one H.hom
  have hδ : δ ≫ H.hom = pullback.snd A.hom A.hom ≫ A.hom :=
    (PointedGroupMorphismDefect.defect_over G H f hf).trans pullback.condition
  have hz := A.twoAxis_eq_base_identity H.hom H.one H.one_hom δ hδ
    (PointedGroupMorphismDefect.leftAxis_defect G H f hf hpoint)
    (PointedGroupMorphismDefect.rightAxis_defect G H f hf hpoint)
  exact PointedGroupMorphismDefect.multiplication_compatibility_of_defect_zero G H f hf hz

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.pointed_morphism_multiplication_compatibility
