import RequestProject.Vasiu.FiniteCoefficientBaseChangeDiagram
import Mathlib.CategoryTheory.Filtered.Connected

/-! The actual base change of any fixed scheme is the LIMIT of its finite
coefficient base changes. Native connected-limit/pullback preservation is
applied to proved Cartesian squares, not assumed as a model property. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
variable {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]
  {X : Scheme.{u}} (p : X ⟶ Spec (.of D))

theorem finiteCoefficientSpecCone_structure_app (i : (FiniteCoefficientIndex D R)ᵒᵖ) :
    (finiteCoefficientSpecCone D R).π.app i ≫ (finiteCoefficientSpecStructure D R).app i =
      Spec.map (CommRingCat.ofHom (algebraMap D R)) :=
  NatTrans.congr_app (finiteCoefficientSpecCone_structure D R) i

def finiteCoefficientBaseChangeProjection (i : (FiniteCoefficientIndex D R)ᵒᵖ) :
    pullback p (Spec.map (CommRingCat.ofHom (algebraMap D R))) ⟶
      finiteCoefficientBaseChangeObj p i :=
  pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ (finiteCoefficientSpecCone D R).π.app i) (by
      rw [Category.assoc,finiteCoefficientSpecCone_structure_app]
      exact pullback.condition)

@[reassoc (attr := simp)]
theorem finiteCoefficientBaseChangeProjection_fst (i : (FiniteCoefficientIndex D R)ᵒᵖ) :
    finiteCoefficientBaseChangeProjection p i ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst ..

@[reassoc (attr := simp)]
theorem finiteCoefficientBaseChangeProjection_snd (i : (FiniteCoefficientIndex D R)ᵒᵖ) :
    finiteCoefficientBaseChangeProjection p i ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ (finiteCoefficientSpecCone D R).π.app i :=
  pullback.lift_snd ..

def finiteCoefficientBaseChangeCone : Cone (finiteCoefficientBaseChangeDiagram (R := R) p) where
  pt := pullback p (Spec.map (CommRingCat.ofHom (algebraMap D R)))
  π :=
    { app := finiteCoefficientBaseChangeProjection p
      naturality := fun i j h => by
        dsimp only [Functor.const_obj_map,Category.id_comp]
        change finiteCoefficientBaseChangeProjection p j =
          finiteCoefficientBaseChangeProjection p i ≫ finiteCoefficientBaseChangeTransition p h
        apply pullback.hom_ext
        · simp only [Category.assoc, finiteCoefficientBaseChangeTransition_fst,
            finiteCoefficientBaseChangeProjection_fst]
        · simp only [Category.assoc, finiteCoefficientBaseChangeTransition_snd,
            finiteCoefficientBaseChangeProjection_snd_assoc,
            finiteCoefficientBaseChangeProjection_snd]
          rw [(finiteCoefficientSpecCone D R).w h] }

theorem finiteCoefficientBaseChangeProjection_isPullback (i : (FiniteCoefficientIndex D R)ᵒᵖ) :
    IsPullback (finiteCoefficientBaseChangeProjection p i) (pullback.snd _ _)
      (pullback.snd _ _) ((finiteCoefficientSpecCone D R).π.app i) := by
  have H : IsPullback
      (finiteCoefficientBaseChangeProjection p i ≫ pullback.fst _ _)
      (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap D R)))) p
      ((finiteCoefficientSpecCone D R).π.app i ≫ (finiteCoefficientSpecStructure D R).app i) := by
    rw [finiteCoefficientBaseChangeProjection_fst,finiteCoefficientSpecCone_structure_app]
    exact IsPullback.of_hasPullback _ _
  exact H.of_right (finiteCoefficientBaseChangeProjection_snd p i)
    (IsPullback.of_hasPullback _ _)

def finiteCoefficientBaseChangeConeIsLimit : IsLimit (finiteCoefficientBaseChangeCone (R := R) p) := by
  letI : IsConnected (FiniteCoefficientIndex D R)ᵒᵖ := IsCofiltered.isConnected _
  let α := finiteCoefficientBaseChangeStructure (R := R) p
  let cF := finiteCoefficientBaseChangeCone (R := R) p
  let cG := finiteCoefficientSpecCone D R
  let f : (Cones.postcompose α).obj cF ⟶ cG :=
    { hom := pullback.snd _ _
      w := fun i => (finiteCoefficientBaseChangeProjection_snd p i).symm }
  exact isLimitOfIsPullbackOfIsConnected α cF cG f
    (fun i => finiteCoefficientBaseChangeProjection_isPullback p i)
    (finiteCoefficientSpecConeIsLimit D R)

end VasiuICM
#print axioms VasiuICM.finiteCoefficientBaseChangeProjection_isPullback
#print axioms VasiuICM.finiteCoefficientBaseChangeConeIsLimit
