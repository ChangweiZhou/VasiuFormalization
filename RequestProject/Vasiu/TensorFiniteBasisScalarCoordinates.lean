import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Maps

/-! Literal finite-basis scalar coordinates commute with the canonical
scalar algebra map on tensor products. No field extension algebraicity
hypothesis is used, and no specialization theorem is assumed. -/
noncomputable section
open scoped TensorProduct
namespace VasiuICM
variable {k A C D ι : Type*} [CommRing k] [CommRing A] [CommRing C] [CommRing D]
variable [Algebra k A] [Algebra k C] [Algebra k D]

theorem tensorBasis_scalarMap_repr (b : Module.Basis ι k A) (f : C →ₐ[k] D)
    (x : C ⊗[k] A) (i : ι) :
    (b.baseChange D).repr (Algebra.TensorProduct.map f (AlgHom.id k A) x) i =
      f ((b.baseChange C).repr x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c a => simp [Algebra.smul_def]
  | add x y hx hy => simp [hx,hy]

theorem tensorBasis_exists_nonzero_coordinate (b : Module.Basis ι k A)
    (x : C ⊗[k] A) (hx : x ≠ 0) :
    ∃ i, (b.baseChange C).repr x i ≠ 0 := by
  classical
  by_contra h
  have hall : ∀ i, (b.baseChange C).repr x i = 0 := by
    simpa only [not_exists, not_not] using! h
  apply hx
  apply (b.baseChange C).repr.injective
  ext i
  simpa using! hall i

end VasiuICM
#print axioms VasiuICM.tensorBasis_scalarMap_repr
#print axioms VasiuICM.tensorBasis_exists_nonzero_coordinate
