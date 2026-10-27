import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Pure vector-space separation, with no finite-dimensionality or nonzero
residue assumption. The representation hypothesis is explicit here and must
be produced by geometry before applying this receiver. -/
noncomputable section
universe u v
namespace VasiuICM
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

 theorem ker_le_of_annihilating_duals_are_multiples
    (R : V →ₗ[K] K) (S : Submodule K V)
    (hdual : ∀ L : V →ₗ[K] K, (∀ s ∈ S, L s = 0) →
      ∃ a : K, L = a • R) :
    LinearMap.ker R ≤ S := by
  intro x hx
  by_contra hnot
  obtain ⟨L,hLx,hLS⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hzero : ∀ s ∈ S, L s = 0 := by
    intro s hs
    have hm : L s ∈ S.map L := ⟨s,hs,rfl⟩
    rw [hLS] at hm
    exact hm
  obtain ⟨a,rfl⟩ := hdual L hzero
  apply hLx
  change a * R x = 0
  change R x = 0 at hx
  rw [hx,mul_zero]

 theorem ker_eq_of_annihilating_duals_are_multiples
    (R : V →ₗ[K] K) (S : Submodule K V)
    (hR : ∀ s ∈ S, R s = 0)
    (hdual : ∀ L : V →ₗ[K] K, (∀ s ∈ S, L s = 0) →
      ∃ a : K, L = a • R) :
    LinearMap.ker R = S := by
  apply le_antisymm (ker_le_of_annihilating_duals_are_multiples R S hdual)
  intro s hs
  exact hR s hs

end VasiuICM
#print axioms VasiuICM.ker_le_of_annihilating_duals_are_multiples
#print axioms VasiuICM.ker_eq_of_annihilating_duals_are_multiples
