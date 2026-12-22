import RequestProject.Vasiu.FiniteCoefficientSpecStructure

/-! The actual coefficient inverse system of a fixed scheme model. Every
object is a literal pullback and every transition retains both projections. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
variable {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]
  {X : Scheme.{u}} (p : X ⟶ Spec (.of D))

abbrev finiteCoefficientBaseChangeObj (i : (FiniteCoefficientIndex D R)ᵒᵖ) : Scheme.{u} :=
  pullback p ((finiteCoefficientSpecStructure D R).app i)

theorem finiteCoefficientSpecStructure_naturality {i j : (FiniteCoefficientIndex D R)ᵒᵖ}
    (h : i ⟶ j) :
    (finiteCoefficientSpecDiagram D R).map h ≫ (finiteCoefficientSpecStructure D R).app j =
      (finiteCoefficientSpecStructure D R).app i := by
  simpa only [Functor.const_obj_map,Category.comp_id] using!
    (finiteCoefficientSpecStructure D R).naturality h

def finiteCoefficientBaseChangeTransition {i j : (FiniteCoefficientIndex D R)ᵒᵖ}
    (h : i ⟶ j) : finiteCoefficientBaseChangeObj p i ⟶ finiteCoefficientBaseChangeObj p j :=
  pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ (finiteCoefficientSpecDiagram D R).map h) (by
      rw [Category.assoc,finiteCoefficientSpecStructure_naturality]
      exact pullback.condition)

@[reassoc (attr := simp)]
theorem finiteCoefficientBaseChangeTransition_fst {i j : (FiniteCoefficientIndex D R)ᵒᵖ}
    (h : i ⟶ j) :
    finiteCoefficientBaseChangeTransition p h ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst ..

@[reassoc (attr := simp)]
theorem finiteCoefficientBaseChangeTransition_snd {i j : (FiniteCoefficientIndex D R)ᵒᵖ}
    (h : i ⟶ j) :
    finiteCoefficientBaseChangeTransition p h ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ (finiteCoefficientSpecDiagram D R).map h :=
  pullback.lift_snd ..

def finiteCoefficientBaseChangeDiagram : (FiniteCoefficientIndex D R)ᵒᵖ ⥤ Scheme.{u} where
  obj := finiteCoefficientBaseChangeObj p
  map := fun h => finiteCoefficientBaseChangeTransition p h
  map_id i := by
    apply pullback.hom_ext <;> simp
  map_comp h k := by
    apply pullback.hom_ext <;> simp [Category.assoc]

def finiteCoefficientBaseChangeStructure :
    finiteCoefficientBaseChangeDiagram (R := R) p ⟶ finiteCoefficientSpecDiagram D R where
  app i := pullback.snd _ _
  naturality {i j} h := finiteCoefficientBaseChangeTransition_snd p h

theorem finiteCoefficientBaseChangeTransition_isPullback
    {i j : (FiniteCoefficientIndex D R)ᵒᵖ} (h : i ⟶ j) :
    IsPullback (finiteCoefficientBaseChangeTransition p h) (pullback.snd _ _)
      (pullback.snd _ _) ((finiteCoefficientSpecDiagram D R).map h) := by
  have H : IsPullback
      (finiteCoefficientBaseChangeTransition p h ≫ pullback.fst _ _)
      (pullback.snd p ((finiteCoefficientSpecStructure D R).app i)) p
      ((finiteCoefficientSpecDiagram D R).map h ≫ (finiteCoefficientSpecStructure D R).app j) := by
    rw [finiteCoefficientBaseChangeTransition_fst,finiteCoefficientSpecStructure_naturality]
    exact IsPullback.of_hasPullback _ _
  exact H.of_right (finiteCoefficientBaseChangeTransition_snd p h)
    (IsPullback.of_hasPullback _ _)

instance finiteCoefficientBaseChangeDiagram_affineHom
    {i j : (FiniteCoefficientIndex D R)ᵒᵖ} (h : i ⟶ j) :
    IsAffineHom ((finiteCoefficientBaseChangeDiagram p).map h) :=
  MorphismProperty.of_isPullback (finiteCoefficientBaseChangeTransition_isPullback p h).flip
    (inferInstance : IsAffineHom ((finiteCoefficientSpecDiagram D R).map h))

end VasiuICM
#print axioms VasiuICM.finiteCoefficientBaseChangeTransition_isPullback
#print axioms VasiuICM.finiteCoefficientBaseChangeDiagram
