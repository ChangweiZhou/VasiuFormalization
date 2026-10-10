import Mathlib.RingTheory.TensorProduct.Maps

/-! # Tensor-square transport followed by a specified ring map

The universal tensor formulas are checked with all rings abstract so that
scheme-coordinate specializations can reuse them without reducing their
coordinate ring implementations.
-/
noncomputable section
namespace VasiuICM
open scoped TensorProduct
universe u v w z
variable {R : Type u} {B : Type v} {C : Type w} {D : Type z}
variable [CommRing R] [CommRing B] [CommRing C] [CommRing D]
variable [Algebra R B] [Algebra R C]

def tensorSquareComposite (f : B →ₐ[R] C) (m : C ⊗[R] C →+* D) :
    B ⊗[R] B →+* D :=
  m.comp (Algebra.TensorProduct.map (R := R) (S := R) f f).toRingHom

theorem tensorSquareComposite_left (f : B →ₐ[R] C) (m : C ⊗[R] C →+* D) (b : B) :
    tensorSquareComposite f m (Algebra.TensorProduct.includeLeftRingHom
      (R := R) (A := B) (B := B) b) =
      m (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := C) (B := C) (f b)) := by
  change m (Algebra.TensorProduct.map f f (b ⊗ₜ[R] (1 : B))) =
    m (f b ⊗ₜ[R] (1 : C))
  rw [Algebra.TensorProduct.map_tmul, map_one]

theorem tensorSquareComposite_right (f : B →ₐ[R] C) (m : C ⊗[R] C →+* D) (b : B) :
    tensorSquareComposite f m (Algebra.TensorProduct.includeRight
      (R := R) (A := B) (B := B) b) =
      m (Algebra.TensorProduct.includeRight (R := R) (A := C) (B := C) (f b)) := by
  change m (Algebra.TensorProduct.map f f ((1 : B) ⊗ₜ[R] b)) =
    m ((1 : C) ⊗ₜ[R] f b)
  rw [Algebra.TensorProduct.map_tmul, map_one]

end VasiuICM
