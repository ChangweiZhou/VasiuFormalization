import Mathlib.RingTheory.Adjoin.FG

noncomputable section
universe u v
namespace VasiuICM
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- ONE finite coefficient stage containing a finite family of already chosen
finite stages and an existing coefficient algebra, also for an empty family. -/
theorem finite_coefficient_stages_common_upper_bound
    {ι : Type*} [Fintype ι] (A : Subalgebra R S) (hA : A.FG)
    (B : ι → Subalgebra R S) (hB : ∀ i, (B i).FG) :
    ∃ D : Subalgebra R S, A ≤ D ∧ D.FG ∧ ∀ i, B i ≤ D := by
  classical
  have hs (F : Finset ι) : (F.sup B).FG := by
    induction F using Finset.induction_on with
    | empty => simpa using! (Subalgebra.fg_bot : (⊥ : Subalgebra R S).FG)
    | @insert i F hi ih => simpa only [Finset.sup_insert] using! (hB i).sup ih
  refine ⟨A ⊔ Finset.univ.sup B,le_sup_left,hA.sup (hs _),?_⟩
  intro i
  exact (Finset.le_sup (f := B) (Finset.mem_univ i)).trans le_sup_right

end VasiuICM
#print axioms VasiuICM.finite_coefficient_stages_common_upper_bound
