import RequestProject.Vasiu.CoefficientStageCancelBaseChange

/-! Exact right-coefficient cancellation for already chosen stage maps.
This bridges actual restriction readbacks to right-oriented relative tensor
base change without silently identifying the two tensor orientations. -/
noncomputable section
universe u
open scoped TensorProduct
namespace VasiuICM
variable {R0 R B C : Type u} [CommRing R0] [CommRing R] [Algebra R0 R]
  [CommRing B] [Algebra R0 B] [CommRing C] [Algebra R0 C]

-- Native instances named once so nested subtype/tensor inference does not
-- repeatedly unfold the coefficient subalgebra and original algebra model.
local instance stageInnerCommRing (D : Subalgebra R0 R) : CommRing (D ⊗[R0] B) :=
  Algebra.TensorProduct.instCommRing (R := R0) (A := D) (B := B)
local instance stageInnerAlgebra (D : Subalgebra R0 R) : Algebra D (D ⊗[R0] B) :=
  Algebra.TensorProduct.leftAlgebra (R := R0) (S := D) (A := D) (B := B)
local instance stageRightCommRing (D : Subalgebra R0 R) :
    CommRing ((D ⊗[R0] B) ⊗[D] R) :=
  Algebra.TensorProduct.instCommRing (R := D) (A := D ⊗[R0] B) (B := R)
local instance stageLeftCommRing (D : Subalgebra R0 R) :
    CommRing (R ⊗[D] (D ⊗[R0] B)) :=
  Algebra.TensorProduct.instCommRing (R := D) (A := R) (B := D ⊗[R0] B)

def coefficientStageRightCancelEquiv (D : Subalgebra R0 R) :
    ((D ⊗[R0] B) ⊗[D] R) ≃+* R ⊗[R0] B :=
  (Algebra.TensorProduct.comm D (D ⊗[R0] B) R).toRingEquiv.trans
    (Algebra.TensorProduct.cancelBaseChange R0 D R R B).toRingEquiv

theorem coefficientStageRightCancelEquiv_tmul (D : Subalgebra R0 R)
    (y : D ⊗[R0] B) (r : R) :
    coefficientStageRightCancelEquiv D (y ⊗ₜ[D] r) = r • tensorCoefficientMap D y :=
  coefficientStage_cancelBaseChange_tmul D r y

/-- Exact conjugacy for the SAME stage and ambient maps, now in right
coefficient order required by RelativeTensorCoefficientBaseChange. -/
theorem coefficientStageRightCancelEquiv_intertwines
    (D : Subalgebra R0 R)
    (f : D ⊗[R0] B →ₐ[D] D ⊗[R0] C)
    (g : R ⊗[R0] B →ₐ[R] R ⊗[R0] C)
    (h : ∀ y, tensorCoefficientMap D (f y) = g (tensorCoefficientMap D y))
    (z : (D ⊗[R0] B) ⊗[D] R) :
    coefficientStageRightCancelEquiv (B := C) D
        (Algebra.TensorProduct.map f (AlgHom.id D R) z) =
      g (coefficientStageRightCancelEquiv (B := B) D z) := by
  change Algebra.TensorProduct.cancelBaseChange R0 D R R C
    (Algebra.TensorProduct.comm D (D ⊗[R0] C) R
      (Algebra.TensorProduct.map f (AlgHom.id D R) z)) =
    g (Algebra.TensorProduct.cancelBaseChange R0 D R R B
      (Algebra.TensorProduct.comm D (D ⊗[R0] B) R z))
  rw [Algebra.TensorProduct.comm_comp_map_apply]
  exact AlgHom.congr_fun (coefficientStage_cancelBaseChange_intertwines D f g h)
    (Algebra.TensorProduct.comm D (D ⊗[R0] B) R z)

end VasiuICM
#print axioms VasiuICM.coefficientStageRightCancelEquiv
#print axioms VasiuICM.coefficientStageRightCancelEquiv_intertwines
