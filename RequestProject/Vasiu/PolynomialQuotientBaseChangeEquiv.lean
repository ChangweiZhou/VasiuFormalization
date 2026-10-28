import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The actual scalar extension of a polynomial quotient is the quotient
by the mapped relation ideal. This uses native right exactness, not flatness. -/
noncomputable section
universe u v w
open scoped TensorProduct
namespace VasiuICM
variable {R0 : Type u} [CommRing R0] (R : Type v) [CommRing R] [Algebra R0 R]
variable (σ : Type w)

def polynomialQuotientBaseChangeEquiv (I : Ideal (MvPolynomial σ R0)) :
    R ⊗[R0] (MvPolynomial σ R0 ⧸ I) ≃ₐ[R]
      MvPolynomial σ R ⧸ I.map (MvPolynomial.map (algebraMap R0 R)) := by
  let f : MvPolynomial σ R0 →ₐ[R0] (MvPolynomial σ R0 ⧸ I) := Ideal.Quotient.mkₐ R0 I
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  let g : R ⊗[R0] MvPolynomial σ R0 →ₐ[R]
      R ⊗[R0] (MvPolynomial σ R0 ⧸ I) :=
    Algebra.TensorProduct.map (AlgHom.id R R) f
  have hg : Function.Surjective g := Algebra.FiniteType.baseChangeAux_surj R hf
  let e : R ⊗[R0] MvPolynomial σ R0 ≃ₐ[R] MvPolynomial σ R :=
    MvPolynomial.algebraTensorAlgEquiv R0 R
  have hkf : RingHom.ker f.toRingHom = I := by
    ext p
    exact Ideal.Quotient.eq_zero_iff_mem
  have hkg : RingHom.ker g.toRingHom =
      I.map (Algebra.TensorProduct.includeRight : MvPolynomial σ R0 →ₐ[R0]
        R ⊗[R0] MvPolynomial σ R0) := by
    have hh : RingHom.ker g.toRingHom = Ideal.map
        (Algebra.TensorProduct.includeRight : MvPolynomial σ R0 →ₐ[R0]
          R ⊗[R0] MvPolynomial σ R0).toRingHom (RingHom.ker f.toRingHom) :=
      Algebra.TensorProduct.lTensor_ker f hf
    rw [hkf] at hh
    exact hh
  have hmap : I.map (MvPolynomial.map (algebraMap R0 R)) =
      (RingHom.ker g.toRingHom).map e.toRingHom := by
    rw [hkg]
    change Ideal.map (MvPolynomial.map (algebraMap R0 R)) I =
      Ideal.map e.toRingHom (Ideal.map
        (Algebra.TensorProduct.includeRight : MvPolynomial σ R0 →ₐ[R0]
          R ⊗[R0] MvPolynomial σ R0).toRingHom I)
    rw [Ideal.map_map]
    congr 1
    apply RingHom.ext
    intro p
    change MvPolynomial.map (algebraMap R0 R) p =
      MvPolynomial.algebraTensorAlgEquiv R0 R (1 ⊗ₜ[R0] p)
    simp only [MvPolynomial.algebraTensorAlgEquiv_tmul,one_smul]
  exact (Ideal.quotientKerAlgEquivOfSurjective hg).symm.trans
    (Ideal.quotientEquivAlg (RingHom.ker g.toRingHom)
      (I.map (MvPolynomial.map (algebraMap R0 R))) e hmap)

end VasiuICM
#print axioms VasiuICM.polynomialQuotientBaseChangeEquiv
