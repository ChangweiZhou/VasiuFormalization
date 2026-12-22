import Mathlib.RingTheory.Etale.Field
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Rank of a finite étale algebra over an algebraically closed field

The rank equals the number of field-valued algebra maps. The proof uses the
finite product of separable fields decomposition, identifies each field factor
with the ground field, and compares coordinate evaluations with the general
upper bound on the number of algebra maps. No group structure or basis of a
torsion group is inferred from this cardinality calculation.
-/

noncomputable section

namespace VasiuICM

variable (K C : Type*) [Field K] [IsAlgClosed K] [CommRing C] [Algebra K C]
  [Module.Finite K C] [Algebra.Etale K C]

/-- A finite étale algebra over an algebraically closed field has rank equal
to the number of its geometric points, including the zero algebra. -/
theorem finiteEtale_finrank_eq_card_algHom :
    Module.finrank K C = Nat.card (C →ₐ[K] K) := by
  classical
  obtain ⟨I, hI, F, hF, hKF, e, hfinsep⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod K C).mp inferInstance
  letI : Finite I := hI
  letI : ∀ i, Field (F i) := hF
  letI : ∀ i, Algebra K (F i) := hKF
  letI : ∀ i, Module.Finite K (F i) := fun i => (hfinsep i).1
  let eK (i : I) : K ≃ₐ[K] F i :=
    AlgEquiv.ofBijective (Algebra.ofId K (F i))
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := F i))
  let e' : C ≃ₐ[K] (I → K) :=
    e.trans (AlgEquiv.piCongrRight fun i => (eK i).symm)
  have hrank : Module.finrank K C = Nat.card I := by
    letI := Fintype.ofFinite I
    rw [e'.toLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card,
      Fintype.card_eq_nat_card]
  apply Nat.le_antisymm ?_ (card_algHom_le_finrank K C K)
  rw [hrank]
  let points : I → (C →ₐ[K] K) := fun i =>
    (Pi.evalAlgHom K (fun _ : I => K) i).comp e'.toAlgHom
  apply Nat.card_le_card_of_injective points
  intro i j hij
  by_contra hne
  have hp := congrArg (fun f : C →ₐ[K] K =>
    f (e'.symm (fun k => if k = i then 1 else 0))) hij
  have : (1 : K) = 0 := by
    simpa [points, hne, Ne.symm hne] using! hp
  exact one_ne_zero this

end VasiuICM
