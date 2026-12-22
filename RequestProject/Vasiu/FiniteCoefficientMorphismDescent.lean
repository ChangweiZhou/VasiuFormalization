import RequestProject.Vasiu.FiniteCoefficientBaseChangeQcqs

/-! Genuine morphism descent from the ACTUAL coefficient tower, with all
limit, affine-transition and qcqs hypotheses constructed by preceding files. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
variable {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]

 theorem exists_finite_coefficient_stage_morphism
    {X Y : Scheme.{u}} (p : X ⟶ Spec (.of D)) (q : Y ⟶ Spec (.of D))
    [QuasiCompact p] [QuasiSeparated p] [LocallyOfFinitePresentation q]
    (a : pullback p (Spec.map (CommRingCat.ofHom (algebraMap D R))) ⟶ Y)
    (ha : a ≫ q = pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≫ p) :
    ∃ E : Subalgebra D R, ∃ hE : E.FG,
      ∃ aE : pullback p (Spec.map (CommRingCat.ofHom (algebraMap D E))) ⟶ Y,
        finiteCoefficientBaseChangeProjection p (op ⟨E,hE⟩) ≫ aE = a ∧
        aE ≫ q = pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap D E))) ≫ p := by
  obtain ⟨i,g,hg,hgp⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (finiteCoefficientBaseChangeDiagram (R := R) p) (finiteCoefficientBaseChangeToFixedBase p) q
    (finiteCoefficientBaseChangeCone p) (finiteCoefficientBaseChangeConeIsLimit p) a
    (by simpa only [ha] using! finiteCoefficientBaseChangeCone_toFixedBase (R := R) p)
  exact ⟨i.unop.1,i.unop.2,g,hg,hgp⟩

end VasiuICM
#print axioms VasiuICM.exists_finite_coefficient_stage_morphism
