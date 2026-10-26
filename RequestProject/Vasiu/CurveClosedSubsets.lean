import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober

/-! Narrow finite-closed-subset adapter. Uses native finite
irreducible decomposition, as in arithmetic-cohomology CurveClosedComplement
(bacd8e777db85d54809ede1730f61c6b8a5e5809,
blob 5a2d66e3c491af4b6ccbfdb9968dc174210d4ea2). Unlike that donor,
the input is actual closedness of nongeneric points, not a global dimension API. -/
open Set TopologicalSpace
namespace VasiuICM.RationalExtension

theorem finite_closed_of_generic_not_mem
    {X : Type*} [TopologicalSpace X] [QuasiSober X] [IrreducibleSpace X]
    [NoetherianSpace X]
    (hclosed : ∀ x : X, x ≠ genericPoint X → IsClosed ({x} : Set X))
    {Z : Set X} (hZ : IsClosed Z) (havoid : genericPoint X ∉ Z) : Z.Finite := by
  obtain ⟨S, hSf, hSc, hSi, hZS⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  have hsub : ∀ Y ∈ S, Y ⊆ Z := by
    intro Y hY
    rw [hZS]
    exact subset_sUnion_of_mem hY
  rw [hZS]
  apply hSf.sUnion
  intro Y hY
  have hgen := (hSi Y hY).isGenericPoint_genericPoint (hSc Y hY)
  have hne : (hSi Y hY).genericPoint ≠ genericPoint X := by
    intro he
    apply havoid
    rw [← he]
    exact hsub Y hY hgen.mem
  have hsingle : Y = {(hSi Y hY).genericPoint} :=
    hgen.def.symm.trans (hclosed _ hne).closure_eq
  rw [hsingle]
  exact Set.finite_singleton _

end VasiuICM.RationalExtension

#print axioms VasiuICM.RationalExtension.finite_closed_of_generic_not_mem
