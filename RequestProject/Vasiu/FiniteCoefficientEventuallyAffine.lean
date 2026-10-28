import RequestProject.Vasiu.FiniteCoefficientBaseChangeQcqs

/-! Eventual affineness of the ACTUAL coefficient base changes, using the
proved limit cone. No finite-stage affine model is supplied. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
variable {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]
  {X : Scheme.{u}} (p : X ⟶ Spec (.of D))

theorem finiteCoefficient_eventually_isAffine [QuasiCompact p] [QuasiSeparated p]
    [IsAffine (pullback p (Spec.map (CommRingCat.ofHom (algebraMap D R))))] :
    ∃ E : Subalgebra D R, E.FG ∧
      IsAffine (pullback p (Spec.map (CommRingCat.ofHom (algebraMap D E)))) := by
  letI : IsAffine (finiteCoefficientBaseChangeCone (R := R) p).pt := by
    change IsAffine (pullback p (Spec.map (CommRingCat.ofHom (algebraMap D R))) : Scheme)
    infer_instance
  obtain ⟨i,hi⟩ := Scheme.exists_isAffine_of_isLimit
    (finiteCoefficientBaseChangeDiagram (R := R) p)
    (finiteCoefficientBaseChangeCone (R := R) p)
    (finiteCoefficientBaseChangeConeIsLimit (R := R) p)
  exact ⟨i.unop.1,i.unop.2,hi⟩

end VasiuICM
#print axioms VasiuICM.finiteCoefficient_eventually_isAffine
