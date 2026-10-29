import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Order.CompleteLattice.Finset

/-! A finite comaximal ideal product is its intersection. -/
open scoped BigOperators
namespace VasiuICM

theorem finiteCoprimeIdealProduct {R ι : Type*} [CommRing R]
    (I : ι → Ideal R) (s : Finset ι)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → I i ⊔ I j = ⊤) :
    ∏ i ∈ s, I i = ⨅ i ∈ s, I i := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty => intro h; simp
  | @insert a s ha ih =>
    intro h
    have hrest : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → I i ⊔ I j = ⊤ := by
      intro i hi j hj hij
      exact h i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hc : I a ⊔ ∏ i ∈ s, I i = ⊤ :=
      Ideal.sup_prod_eq_top (fun i hi => h a (by simp) i (by simp [hi])
        (by intro e; subst i; exact ha hi))
    rw [Finset.prod_insert ha, Ideal.mul_eq_inf_of_coprime hc, ih hrest]
    exact (Finset.iInf_insert a s I).symm

end VasiuICM
#print axioms VasiuICM.finiteCoprimeIdealProduct
