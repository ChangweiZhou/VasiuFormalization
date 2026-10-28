import RequestProject.Vasiu.FiniteCoefficientMorphismDescent

/-! A finite collection of actual morphisms descends at ONE coefficient
stage; each output is the canonical restriction of its individually descended
map, and each retains the exact original readback. -/
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
variable {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]

theorem exists_finite_coefficient_stage_morphism_family
    {ι : Type v} [Fintype ι] (X : ι → Scheme.{u})
    (p : ∀ i, X i ⟶ Spec (.of D))
    [∀ i, QuasiCompact (p i)] [∀ i, QuasiSeparated (p i)]
    {Y : Scheme.{u}} (q : Y ⟶ Spec (.of D)) [LocallyOfFinitePresentation q]
    (a : ∀ i, pullback (p i) (Spec.map (CommRingCat.ofHom (algebraMap D R))) ⟶ Y)
    (ha : ∀ i, a i ≫ q = pullback.fst _ _ ≫ p i) :
    ∃ j : (FiniteCoefficientIndex D R)ᵒᵖ,
      ∃ aE : ∀ i, finiteCoefficientBaseChangeObj (p i) j ⟶ Y,
        (∀ i, finiteCoefficientBaseChangeProjection (p i) j ≫ aE i = a i) ∧
        (∀ i, aE i ≫ q = pullback.fst _ _ ≫ p i) := by
  classical
  choose E hE b hread hb using fun i =>
    exists_finite_coefficient_stage_morphism (p i) q (a i) (ha i)
  let k : ι → (FiniteCoefficientIndex D R)ᵒᵖ := fun i => op ⟨E i,hE i⟩
  obtain ⟨j,hj⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image k)
  let h : ∀ i, j ⟶ k i := fun i =>
    (hj (Finset.mem_image_of_mem k (Finset.mem_univ i))).some
  refine ⟨j,(fun i => finiteCoefficientBaseChangeTransition (p i) (h i) ≫ b i),?_,?_⟩
  · intro i
    rw [← Category.assoc]
    have hw := (finiteCoefficientBaseChangeCone (R := R) (p i)).w (h i)
    change finiteCoefficientBaseChangeProjection (p i) j ≫
      finiteCoefficientBaseChangeTransition (p i) (h i) =
      finiteCoefficientBaseChangeProjection (p i) (k i) at hw
    rw [hw]
    exact hread i
  · intro i
    rw [Category.assoc,hb i,← Category.assoc]
    exact congrArg (fun z => z ≫ p i)
      (finiteCoefficientBaseChangeTransition_fst (p i) (h i))

end VasiuICM
#print axioms VasiuICM.exists_finite_coefficient_stage_morphism_family
