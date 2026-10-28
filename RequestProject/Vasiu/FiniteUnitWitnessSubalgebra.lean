import Mathlib.RingTheory.FiniteType
import Mathlib.Algebra.Field.Basic

/-! Two nonzero field elements become actual units in one produced finitely
generated coefficient subalgebra. These witnesses survive every nonzero
field specialization; no algebraicity or separability is assumed. -/
noncomputable section
universe u
namespace VasiuICM
variable (k K : Type u) [Field k] [Field K] [Algebra k K]

theorem exists_fg_subalgebra_two_units (u v : K) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ C : Subalgebra k K, C.FG ∧
      ∃ c d : C, C.val c = u ∧ C.val d = v ∧ IsUnit c ∧ IsUnit d := by
  classical
  let T : Set K := {u,u⁻¹,v,v⁻¹}
  let C := Algebra.adjoin k T
  have hC : C.FG := Subalgebra.fg_def.mpr ⟨T,by simp [T],rfl⟩
  have huC : u ∈ C := Algebra.subset_adjoin (by simp [T])
  have huiC : u⁻¹ ∈ C := Algebra.subset_adjoin (by simp [T])
  have hvC : v ∈ C := Algebra.subset_adjoin (by simp [T])
  have hviC : v⁻¹ ∈ C := Algebra.subset_adjoin (by simp [T])
  let c : C := ⟨u,huC⟩
  let d : C := ⟨v,hvC⟩
  have hc : IsUnit c := IsUnit.of_mul_eq_one (⟨u⁻¹,huiC⟩ : C) (by
    apply Subtype.ext
    exact mul_inv_cancel₀ hu)
  have hd : IsUnit d := IsUnit.of_mul_eq_one (⟨v⁻¹,hviC⟩ : C) (by
    apply Subtype.ext
    exact mul_inv_cancel₀ hv)
  exact ⟨C,hC,c,d,rfl,rfl,hc,hd⟩

end VasiuICM
#print axioms VasiuICM.exists_fg_subalgebra_two_units
