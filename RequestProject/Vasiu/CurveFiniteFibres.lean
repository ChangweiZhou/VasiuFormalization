import RequestProject.Vasiu.CurveClosedSubsets

/-! A closed map from a noetherian integral curve has finite fibres if its
original generic image is not closed. This is a topological intermediate. -/
open Set TopologicalSpace
namespace VasiuICM.RationalExtension

theorem finite_fibres_of_generic_image_not_closed
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [QuasiSober X] [IrreducibleSpace X] [NoetherianSpace X]
    (f : X → Y) (hf : Continuous f) (hc : IsClosedMap f)
    (hpoints : ∀ x : X, x ≠ genericPoint X → IsClosed ({x} : Set X))
    (hgeneric : ¬ IsClosed ({f (genericPoint X)} : Set Y)) :
    ∀ y : Y, (f ⁻¹' {y}).Finite := by
  intro y
  by_cases hy : y = f (genericPoint X)
  · apply (Set.finite_singleton (genericPoint X)).subset
    intro x hx
    by_contra hne
    have hcl := hc {x} (hpoints x hne)
    simp only [Set.image_singleton] at hcl
    have he : f x = f (genericPoint X) := (Set.mem_singleton_iff.mp hx).trans hy
    exact hgeneric (he ▸ hcl)
  · by_cases hn : (f ⁻¹' {y}).Nonempty
    · obtain ⟨x, hx⟩ := hn
      have hne : x ≠ genericPoint X := by
        intro he
        exact hy ((Set.mem_singleton_iff.mp hx).symm.trans (congrArg f he))
      have hcl := hc {x} (hpoints x hne)
      simp only [Set.image_singleton] at hcl
      have hycl : IsClosed ({y} : Set Y) := (Set.mem_singleton_iff.mp hx) ▸ hcl
      exact finite_closed_of_generic_not_mem hpoints (hycl.preimage hf)
        (fun hg => hy (Set.mem_singleton_iff.mp hg).symm)
    · exact Set.not_nonempty_iff_eq_empty.mp hn ▸ Set.finite_empty

end VasiuICM.RationalExtension

#print axioms VasiuICM.RationalExtension.finite_fibres_of_generic_image_not_closed
