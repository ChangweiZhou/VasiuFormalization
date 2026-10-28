import RequestProject.Vasiu.FiniteCoefficientBaseChangeLimit

/-! Actual qcqs hypotheses and the fixed-base structural maps of the
coefficient tower, derived from the given qcqs scheme morphism. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
variable {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]
  {X : Scheme.{u}} (p : X ⟶ Spec (.of D))

instance finiteCoefficientBaseChangeDiagram_compact [QuasiCompact p]
    (i : (FiniteCoefficientIndex D R)ᵒᵖ) :
    CompactSpace ((finiteCoefficientBaseChangeDiagram p).obj i) := by
  change CompactSpace (pullback p ((finiteCoefficientSpecStructure D R).app i) : Scheme)
  infer_instance

instance finiteCoefficientBaseChangeDiagram_quasiSeparated [QuasiSeparated p]
    (i : (FiniteCoefficientIndex D R)ᵒᵖ) :
    QuasiSeparatedSpace ((finiteCoefficientBaseChangeDiagram p).obj i) := by
  change QuasiSeparatedSpace (pullback p ((finiteCoefficientSpecStructure D R).app i) : Scheme)
  exact quasiSeparatedSpace_of_quasiSeparated (pullback.snd p ((finiteCoefficientSpecStructure D R).app i))

def finiteCoefficientBaseChangeToFixedBase :
    finiteCoefficientBaseChangeDiagram (R := R) p ⟶
      (Functor.const (FiniteCoefficientIndex D R)ᵒᵖ).obj (Spec (.of D)) where
  app i := pullback.fst _ _ ≫ p
  naturality {i j} h := by
    change finiteCoefficientBaseChangeTransition p h ≫ (pullback.fst _ _ ≫ p) =
      (pullback.fst _ _ ≫ p) ≫ 𝟙 _
    rw [Category.comp_id,← Category.assoc,finiteCoefficientBaseChangeTransition_fst]

theorem finiteCoefficientBaseChangeCone_toFixedBase :
    (finiteCoefficientBaseChangeCone (R := R) p).π ≫ finiteCoefficientBaseChangeToFixedBase p =
      (Functor.const (FiniteCoefficientIndex D R)ᵒᵖ).map
        (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≫ p) := by
  ext i
  change finiteCoefficientBaseChangeProjection p i ≫ (pullback.fst _ _ ≫ p) =
    pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≫ p
  rw [← Category.assoc,finiteCoefficientBaseChangeProjection_fst]

end VasiuICM
#print axioms VasiuICM.finiteCoefficientBaseChangeDiagram_quasiSeparated
#print axioms VasiuICM.finiteCoefficientBaseChangeCone_toFixedBase
