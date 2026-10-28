import RequestProject.Vasiu.FiniteCoefficientBaseChangeQcqs

/-! Emptiness of the actual limit of a quasi-compact coefficient tower is
already witnessed at a finite coefficient stage. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
variable {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]
  {X : Scheme.{u}} (p : X ⟶ Spec (.of D))

theorem finiteCoefficient_eventually_isEmpty [QuasiCompact p]
    [IsEmpty (pullback p (Spec.map (CommRingCat.ofHom (algebraMap D R))) : Scheme)] :
    ∃ E : Subalgebra D R, E.FG ∧
      IsEmpty (pullback p (Spec.map (CommRingCat.ofHom (algebraMap D E))) : Scheme) := by
  classical
  by_contra h
  have hne (i : (FiniteCoefficientIndex D R)ᵒᵖ) :
      Nonempty ((finiteCoefficientBaseChangeDiagram (R := R) p).obj i) := by
    rcases isEmpty_or_nonempty ((finiteCoefficientBaseChangeDiagram (R := R) p).obj i) with hi | hi
    · exact (h ⟨i.unop.1,i.unop.2,hi⟩).elim
    · exact hi
  letI (i : (FiniteCoefficientIndex D R)ᵒᵖ) :
      Nonempty ((finiteCoefficientBaseChangeDiagram (R := R) p).obj i) := hne i
  letI : IsEmpty (finiteCoefficientBaseChangeCone (R := R) p).pt := by
    change IsEmpty (pullback p (Spec.map (CommRingCat.ofHom (algebraMap D R))) : Scheme)
    infer_instance
  have hlim := Scheme.nonempty_of_isLimit (finiteCoefficientBaseChangeDiagram (R := R) p)
    (finiteCoefficientBaseChangeCone (R := R) p) (finiteCoefficientBaseChangeConeIsLimit (R := R) p)
  exact isEmptyElim (Classical.choice hlim)

end VasiuICM
#print axioms VasiuICM.finiteCoefficient_eventually_isEmpty
