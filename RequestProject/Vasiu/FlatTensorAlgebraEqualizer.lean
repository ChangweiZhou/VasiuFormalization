import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Algebra.Equiv

/-! The native flat module equalizer equivalence upgraded to the literal
algebra equalizer, with its canonical tensor inclusion. -/
noncomputable section
open TensorProduct
namespace VasiuICM.FiniteGroupQuotient
variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
variable (f g : A →ₐ[R] B) [Module.Flat R S]

abbrev tensorAlgebraMap (f : A →ₐ[R] B) : S ⊗[R] A →ₐ[S] S ⊗[R] B :=
  Algebra.TensorProduct.map (AlgHom.id S S) f

def flatTensorEqualizerLinearEquiv :
    S ⊗[R] (AlgHom.equalizer f g) ≃ₗ[S]
      AlgHom.equalizer (tensorAlgebraMap R S f) (tensorAlgebraMap R S g) :=
  LinearMap.tensorEqLocusEquiv S S f.toLinearMap g.toLinearMap

theorem flatTensorEqualizerLinearEquiv_coe (x : S ⊗[R] (AlgHom.equalizer f g)) :
    (flatTensorEqualizerLinearEquiv R S f g x).val =
      Algebra.TensorProduct.map (AlgHom.id S S) (AlgHom.equalizer f g).val x := by
  change (LinearMap.tensorEqLocus S S f.toLinearMap g.toLinearMap x).val =
    (LinearMap.eqLocus f.toLinearMap g.toLinearMap).subtype.lTensor S x
  exact LinearMap.tensorEqLocus_coe S S f.toLinearMap g.toLinearMap x

/-- Flat scalar extension preserves the actual algebra equalizer. -/
def flatTensorEqualizerAlgEquiv :
    S ⊗[R] (AlgHom.equalizer f g) ≃ₐ[S]
      AlgHom.equalizer (tensorAlgebraMap R S f) (tensorAlgebraMap R S g) :=
  AlgEquiv.ofLinearEquiv (flatTensorEqualizerLinearEquiv R S f g)
    (by apply Subtype.ext; rw [flatTensorEqualizerLinearEquiv_coe, map_one]; rfl)
    (by intro x y; apply Subtype.ext
        change (flatTensorEqualizerLinearEquiv R S f g (x*y)).val =
          (flatTensorEqualizerLinearEquiv R S f g x).val *
            (flatTensorEqualizerLinearEquiv R S f g y).val
        rw [flatTensorEqualizerLinearEquiv_coe, map_mul,
          flatTensorEqualizerLinearEquiv_coe, flatTensorEqualizerLinearEquiv_coe])

@[simp] theorem flatTensorEqualizerAlgEquiv_tmul
    (s : S) (a : AlgHom.equalizer f g) :
    (flatTensorEqualizerAlgEquiv R S f g (s ⊗ₜ[R] a)).val = s ⊗ₜ[R] (a : A) := by
  exact (flatTensorEqualizerLinearEquiv_coe R S f g _).trans rfl

end VasiuICM.FiniteGroupQuotient
#print axioms VasiuICM.FiniteGroupQuotient.flatTensorEqualizerAlgEquiv
#print axioms VasiuICM.FiniteGroupQuotient.flatTensorEqualizerAlgEquiv_tmul
