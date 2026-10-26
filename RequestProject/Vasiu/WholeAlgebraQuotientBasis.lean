import RequestProject.Vasiu.WholeAlgebraQuotientTrace

/-! Actual quotient basis and entrywise reduction of multiplication matrices.
The basis comes from the actual quotient/base-change equivalence; no flatness
of R/I or matrix-comparison premise is used.
New adapter; focused verification recorded separately. -/
noncomputable section
open scoped TensorProduct
universe v
namespace VasiuICM
variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
  {ι : Type v}

/-- Base-change the supplied whole-algebra basis and transport to the literal quotient. -/
def quotientAlgebraBasis (I : Ideal R) (e : Module.Basis ι R B) :
    Module.Basis ι (R ⧸ I) (B ⧸ I.map (algebraMap R B)) :=
  (Algebra.TensorProduct.basis (R ⧸ I) e).map
    (quotientAlgebraBaseChangeEquiv R B I).toLinearEquiv.symm

@[simp] theorem quotientAlgebraBasis_apply (I : Ideal R)
    (e : Module.Basis ι R B) (i : ι) :
    quotientAlgebraBasis I e i =
      Ideal.Quotient.mk (I.map (algebraMap R B)) (e i) := by
  apply (quotientAlgebraBaseChangeEquiv R B I).injective
  change quotientAlgebraBaseChangeEquiv R B I
    ((quotientAlgebraBaseChangeEquiv R B I).symm
      (Algebra.TensorProduct.basis (R ⧸ I) e i)) = _
  rw [AlgEquiv.apply_symm_apply, Algebra.TensorProduct.basis_apply,
    quotientAlgebraBaseChangeEquiv_mk]

@[simp] theorem quotientAlgebraBasis_repr_mk (I : Ideal R)
    (e : Module.Basis ι R B) (b : B) (i : ι) :
    (quotientAlgebraBasis I e).repr
      (Ideal.Quotient.mk (I.map (algebraMap R B)) b) i =
        Ideal.Quotient.mk I (e.repr b i) := by
  change (Algebra.TensorProduct.basis (R ⧸ I) e).repr
    (quotientAlgebraBaseChangeEquiv R B I
      (Ideal.Quotient.mk (I.map (algebraMap R B)) b)) i = _
  rw [quotientAlgebraBaseChangeEquiv_mk]
  simp only [Algebra.TensorProduct.basis_repr_tmul, one_smul,
    Finsupp.mapRange_apply]
  rfl

/-- The SAME multiplication matrix reduces entrywise in the actual quotient basis. -/
theorem quotientAlgebraBasis_leftMulMatrix [Fintype ι] [DecidableEq ι]
    (I : Ideal R) (e : Module.Basis ι R B) (b : B) :
    Algebra.leftMulMatrix (quotientAlgebraBasis I e)
      (Ideal.Quotient.mk (I.map (algebraMap R B)) b) =
        (Algebra.leftMulMatrix e b).map (Ideal.Quotient.mk I) := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, quotientAlgebraBasis_apply,
    ← map_mul, quotientAlgebraBasis_repr_mk]
  rw [Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]

end VasiuICM
#print axioms VasiuICM.quotientAlgebraBasis_apply
#print axioms VasiuICM.quotientAlgebraBasis_repr_mk
#print axioms VasiuICM.quotientAlgebraBasis_leftMulMatrix

