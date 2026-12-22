import RequestProject.Vasiu.FiniteCoefficientMorphismEqualityDescent

/-! Finitely many equalities of the SAME actual stage morphisms become true
at ONE later coefficient stage. Source schemes may vary, as required for
identity, inverse, commutativity and associativity equations. -/
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
variable {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]

theorem finite_coefficient_stage_morphism_family_eventually_equal
    {ι : Type v} [Fintype ι] (X : ι → Scheme.{u})
    (p : ∀ r, X r ⟶ Spec (.of D)) [∀ r, QuasiCompact (p r)]
    {Y : Scheme.{u}} (q : Y ⟶ Spec (.of D)) [LocallyOfFiniteType q]
    (i : (FiniteCoefficientIndex D R)ᵒᵖ)
    (a b : ∀ r, finiteCoefficientBaseChangeObj (p r) i ⟶ Y)
    (ha : ∀ r, a r ≫ q = pullback.fst _ _ ≫ p r)
    (hb : ∀ r, b r ≫ q = pullback.fst _ _ ≫ p r)
    (hab : ∀ r, finiteCoefficientBaseChangeProjection (p r) i ≫ a r =
      finiteCoefficientBaseChangeProjection (p r) i ≫ b r) :
    ∃ (j : (FiniteCoefficientIndex D R)ᵒᵖ) (h : j ⟶ i),
      ∀ r, finiteCoefficientBaseChangeTransition (p r) h ≫ a r =
        finiteCoefficientBaseChangeTransition (p r) h ≫ b r := by
  classical
  choose k hk heq using fun r =>
    finite_coefficient_stage_morphisms_eventually_equal (p r) q i
      (a r) (b r) (ha r) (hb r) (hab r)
  obtain ⟨j,hj⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image k)
  let l := IsCofiltered.min j i
  let h : l ⟶ i := IsCofiltered.minToRight j i
  let h' : ∀ r, l ⟶ k r := fun r => IsCofiltered.minToLeft j i ≫
    (hj (Finset.mem_image_of_mem k (Finset.mem_univ r))).some
  refine ⟨l,h,fun r => ?_⟩
  have hh : h' r ≫ hk r = h := Subsingleton.elim _ _
  have H := congrArg (fun z => (finiteCoefficientBaseChangeDiagram (p r)).map (h' r) ≫ z)
    (heq r)
  change (finiteCoefficientBaseChangeDiagram (p r)).map (h' r) ≫
      ((finiteCoefficientBaseChangeDiagram (p r)).map (hk r) ≫ a r) =
    (finiteCoefficientBaseChangeDiagram (p r)).map (h' r) ≫
      ((finiteCoefficientBaseChangeDiagram (p r)).map (hk r) ≫ b r) at H
  change (finiteCoefficientBaseChangeDiagram (p r)).map h ≫ a r =
    (finiteCoefficientBaseChangeDiagram (p r)).map h ≫ b r
  simpa only [← Category.assoc,← Functor.map_comp,hh] using! H

end VasiuICM
#print axioms VasiuICM.finite_coefficient_stage_morphism_family_eventually_equal
