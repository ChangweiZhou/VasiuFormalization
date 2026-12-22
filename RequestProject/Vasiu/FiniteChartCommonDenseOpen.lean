import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.Topology.Irreducible

/-! A finite collection of nonempty opens on an irreducible actual scheme
has a produced common dense open. This is not a reduction of an arbitrary
scheme to its irreducible components. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM
variable {X : Scheme.{u}} [IrreducibleSpace X] {ι : Type v}
  (U : ι → X.Opens)

theorem finiteChart_commonOpen_nonempty (s : Finset ι)
    (hU : ∀ i ∈ s, (U i : Set X).Nonempty) :
    ((s.inf U : X.Opens) : Set X).Nonempty := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using! (Set.univ_nonempty : (Set.univ : Set X).Nonempty)
  | @insert i s hi ih =>
    have hiU := hU i (Finset.mem_insert_self i s)
    have hsU := ih (fun j hj => hU j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.inf_insert,Opens.coe_inf] using!
      nonempty_preirreducible_inter (U i).isOpen (s.inf U).isOpen hiU hsU

theorem finiteChart_commonOpen_dominant (s : Finset ι)
    (hU : ∀ i ∈ s, (U i : Set X).Nonempty) :
    IsDominant (s.inf U).ι := by
  constructor
  change Dense (Set.range (s.inf U).ι)
  rw [Scheme.Opens.range_ι]
  exact (s.inf U).isOpen.dense (finiteChart_commonOpen_nonempty U s hU)

end VasiuICM
#print axioms VasiuICM.finiteChart_commonOpen_dominant
