import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! A genuinely produced finite field specialization of any finitely
generated coefficient subalgebra of a field, by a maximal ideal and the
native Zariski lemma. No algebraicity of the ambient field is assumed. -/
noncomputable section
universe u
namespace VasiuICM
variable (k K : Type u) [Field k] [Field K] [Algebra k K]

theorem fg_subalgebra_exists_finite_residue (C : Subalgebra k K) (hC : C.FG) :
    ∃ m : Ideal C, m.IsMaximal ∧ Module.Finite k (C ⧸ m) := by
  letI : Algebra.FiniteType k C := C.fg_iff_finiteType.mp hC
  obtain ⟨m,hm⟩ := Ideal.exists_maximal C
  letI : m.IsMaximal := hm
  letI : Field (C ⧸ m) := Ideal.Quotient.field m
  letI : Algebra.FiniteType k (C ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m) Ideal.Quotient.mk_surjective
  exact ⟨m,hm,finite_of_finite_type_of_isJacobsonRing k (C ⧸ m)⟩

end VasiuICM
#print axioms VasiuICM.fg_subalgebra_exists_finite_residue
