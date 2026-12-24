import RequestProject.Conditional.AE3AffineGroupHopfPilot
import RequestProject.Conditional.AE3GlobalAmalgamation

/-!
# Represented equalizer effectivity

This module turns the represented amalgamation pilot's *actual* compatible-
family equalizer into the public affine-group descent package.  It removes the
four independent choices in `AffineGroupDescentEffectivity`: the descended
group, its coordinate comparison, and all local pullbacks are constructed.

The remaining boundary is the standard one.  The equalizer must carry the
finite-type Hopf structure recorded by `EqualizerHopfDescent`, and the
canonical evaluations must preserve its counit and comultiplication.  The
latter conditions pin that Hopf structure to the local represented groups;
they are not a renamed supplier of a descended affine group.
-/

namespace VasiuICM

universe uR uI uA

open scoped TensorProduct

namespace AE3RepresentedAmalgamPilot

variable (P : AE3RepresentedAmalgamPilot.{uR, uI, uA})

/-- The represented pilot's local groups, read as the local represented data
of its algebra-level finite amalgamation diagram.  The coordinate comparison
is the identity and is therefore constructed, not supplied. -/
def localDescentData : P.toDiagram.LocalAffineGroupDescentData where
  LocalAffineGroup := P.localGroup
  localCoordEquiv := fun _ => AlgEquiv.refl

/-- The pilot equalizer subalgebra is exactly the public diagram equalizer
subalgebra.  Both were defined by the same compatibility equations. -/
theorem globalCoordinateSubalgebra_eq :
    P.toDiagram.globalCoordinateSubalgebra = P.equalizerSubalgebra := by
  ext a
  rfl

/-- Canonical algebra equivalence between the public diagram equalizer and the
represented pilot equalizer. -/
-- Lean v4.37: instance search no longer unfolds `toDiagram` to see that the diagram's base ring
-- is `P.R`, so the equalizer's `P.R`-algebra structure is supplied here (it is the same one).
local instance diagramEqualizerAlgebra : Algebra P.R P.toDiagram.Equalizer :=
  (inferInstance : Algebra P.toDiagram.R P.toDiagram.Equalizer)

def diagramEqualizerEquiv :
    P.toDiagram.Equalizer ≃ₐ[P.R] P.Equalizer where
  toFun a := ⟨a.1, a.2⟩
  invFun a := ⟨a.1, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coordinate comparison for the constructed descended group.  It is the
canonical identity-on-functions equivalence; `algebra_compat` is used only to
identify the Hopf algebra's algebra structure with the equalizer's existing
subalgebra structure. -/
noncomputable def descendedCoordinateEquiv (Q : P.EqualizerHopfDescent) :
    P.toDiagram.Equalizer ≃ₐ[P.R] (P.descendedAffineGroup Q).Coord where
  toFun a := ⟨a.1, a.2⟩
  invFun a := ⟨a.1, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    rw [Q.algebra_compat]
    rfl

/-- The canonical evaluation from the equalizer Hopf algebra to one local
coordinate Hopf algebra.  Its underlying function is literal evaluation; the
only type-level transport is `algebra_compat`. -/
noncomputable def descendedEvaluationAlgHom
    (Q : P.EqualizerHopfDescent) (i : P.Index) :
    (P.descendedAffineGroup Q).Coord →ₐ[P.R] (P.localGroup i).Coord where
  toFun a := a.1 i
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by
    rw [Q.algebra_compat]
    rfl

/-- Exact compatibility needed to make the canonical chart evaluations into
bialgebra morphisms.

The Hopf structure and finite type are already carried by `Q`.  These two
equalities say that it is the structure inherited from the represented local
groups, rather than an unrelated Hopf structure on the same underlying
algebra. -/
structure EqualizerEvaluationCompatibility (Q : P.EqualizerHopfDescent) : Prop where
  counit : ∀ i : P.Index,
      (Coalgebra.counit (R := P.R) : (P.localGroup i).Coord →ₗ[P.R] P.R) ∘ₗ
          (P.descendedEvaluationAlgHom Q i).toLinearMap =
        (Coalgebra.counit (R := P.R) :
          (P.descendedAffineGroup Q).Coord →ₗ[P.R] P.R)
  comul : ∀ i : P.Index,
      TensorProduct.map (P.descendedEvaluationAlgHom Q i).toLinearMap
          (P.descendedEvaluationAlgHom Q i).toLinearMap ∘ₗ
          (Coalgebra.comul (R := P.R) :
            (P.descendedAffineGroup Q).Coord →ₗ[P.R]
              (P.descendedAffineGroup Q).Coord ⊗[P.R]
                (P.descendedAffineGroup Q).Coord) =
        (Coalgebra.comul (R := P.R) :
          (P.localGroup i).Coord →ₗ[P.R]
            (P.localGroup i).Coord ⊗[P.R] (P.localGroup i).Coord) ∘ₗ
          (P.descendedEvaluationAlgHom Q i).toLinearMap

/-- Each local pullback is the canonical equalizer evaluation, bundled as a
bialgebra morphism using the two exact compatibility equalities. -/
noncomputable def equalizerEvaluationBialgHom
    (Q : P.EqualizerHopfDescent)
    (hQ : P.EqualizerEvaluationCompatibility Q) (i : P.Index) :
    (P.descendedAffineGroup Q).Coord →ₐc[P.R] (P.localGroup i).Coord := by
  letI : HopfAlgebra P.R P.Equalizer := Q.hopf
  exact
    { __ := P.descendedEvaluationAlgHom Q i
      map_smul' := map_smul (P.descendedEvaluationAlgHom Q i)
      counit_comp := hQ.counit i
      map_comp_comul := hQ.comul i }

@[simp]
theorem descendedCoordinateEquiv_apply
    (Q : P.EqualizerHopfDescent) (a : P.toDiagram.Equalizer) :
    (P.descendedCoordinateEquiv Q a).1 = a.1 :=
  rfl

@[simp]
theorem equalizerEvaluationBialgHom_apply
    (Q : P.EqualizerHopfDescent)
    (hQ : P.EqualizerEvaluationCompatibility Q)
    (i : P.Index) (a : (P.descendedAffineGroup Q).Coord) :
    P.equalizerEvaluationBialgHom Q hQ i a = a.1 i :=
  rfl

@[simp]
theorem descendedEvaluationAlgHom_apply
    (Q : P.EqualizerHopfDescent) (i : P.Index)
    (a : (P.descendedAffineGroup Q).Coord) :
    P.descendedEvaluationAlgHom Q i a = a.1 i :=
  rfl

/-- **Constructed represented descent effectivity.**

Unlike `AffineGroupDescentEffectivity`, this constructor accepts no descended
affine group, no coordinate equivalence, and no family of local pullbacks.
They are respectively the affine group represented by the actual equalizer,
the canonical equalizer equivalence, and the canonical evaluation bialgebra
maps. -/
noncomputable def toAffineGroupDescentEffectivity
    (Q : P.EqualizerHopfDescent)
    (hQ : P.EqualizerEvaluationCompatibility Q) :
    P.toDiagram.AffineGroupDescentEffectivity P.localDescentData where
  DescendedAffineGroup := P.descendedAffineGroup Q
  coordinateEquiv := P.descendedCoordinateEquiv Q
  localPullback := P.equalizerEvaluationBialgHom Q hQ
  localPullback_coord := by
    intro i a
    change (P.descendedCoordinateEquiv Q a).1 i = a.1 i
    rw [P.descendedCoordinateEquiv_apply]

/-- The descended group produced by represented equalizer effectivity is
definitionally the group represented by the compatible-family equalizer. -/
@[simp]
theorem toAffineGroupDescentEffectivity_descendedGroup
    (Q : P.EqualizerHopfDescent)
    (hQ : P.EqualizerEvaluationCompatibility Q) :
    (P.toAffineGroupDescentEffectivity Q hQ).DescendedAffineGroup =
      P.descendedAffineGroup Q :=
  rfl

end AE3RepresentedAmalgamPilot

/-! ## Adapter to the corrected global package -/

namespace CorrectedAE3Global.GlobalAmalgamationData

universe u

open scoped PiLocalizationBase
open PiLocalizationBase PiLocalizedAE3Group QuotientBaseGeometry
  ComponentAE3Groups OverlapAE3Groups

variable (A : AE3RepresentedAmalgamPilot.{u, u, u})
variable (O : Type u) [CommRing O] (pi : O)
variable (R0 : Type u) [CommRing R0] [Algebra O R0]
variable [Algebra O A.R] [Algebra R0 A.R] [IsScalarTower O R0 A.R]
variable [IsNoetherianRing A.R]
variable (M0 : Type u) [AddCommGroup M0] [Module R0 M0]
variable (I : ComponentIdealFamily A.R A.Index)
variable (H : PiLocalizedAE3Group.SourceData O pi R0 M0)
variable (C : ComponentClosureData O pi R0 A.R M0 A.Index I H)

local instance : Algebra O A.toDiagram.R := by
  change Algebra O A.R
  infer_instance

local instance : Algebra R0 A.toDiagram.R := by
  change Algebra R0 A.R
  infer_instance

local instance : IsScalarTower O R0 A.toDiagram.R := by
  change IsScalarTower O R0 A.R
  infer_instance

local instance : IsNoetherianRing A.toDiagram.R := by
  change IsNoetherianRing A.R
  infer_instance

variable (P : CorrectedAE3Global.INDTwoComponentData A.toDiagram O pi R0 M0 I H C)

/-- Build the corrected global amalgamation package for a diagram that is
actually produced by a represented pilot.

The adapter has no `localData_of_overlap` or `effectivity_of_overlap` argument:
the former is the pilot's represented local data and the latter is constructed
from its compatible-family equalizer.  The caller still has to construct the
represented pilot from the component closures and overlap identifications,
prove the exact equalizer Hopf descent, and provide the later smooth/reductive
descent and closed-embedding theorems. -/
noncomputable def ofRepresentedEqualizer
    (Q : A.EqualizerHopfDescent)
    (hQ : A.EqualizerEvaluationCompatibility Q)
    (localGroups_eq_components : ∀ i : A.Index,
      (A.localGroup i).Coord ≃+* (C.HLocal i).toAffineGroup.Coord)
    (descent : A.toDiagram.QuotientCoverDescentTheorems
      A.localDescentData (A.toAffineGroupDescentEffectivity Q hQ))
    (componentwise : A.toDiagram.ComponentwiseClosedEmbeddingData
      A.localDescentData)
    (closedEmbedding : A.toDiagram.ComponentwiseClosedEmbeddingTheorem
      A.localDescentData (A.toAffineGroupDescentEffectivity Q hQ)
      componentwise) :
    CorrectedAE3Global.GlobalAmalgamationData
      A.toDiagram O pi R0 M0 I H C P where
  localData_of_overlap := fun _ => A.localDescentData
  localGroups_eq_components := fun _ => localGroups_eq_components
  effectivity_of_overlap := fun _ => A.toAffineGroupDescentEffectivity Q hQ
  descent_of_overlap := fun _ => descent
  componentwiseEmbedding_of_overlap := fun _ => componentwise
  closedEmbeddingTheorem_of_overlap := fun _ => closedEmbedding

end CorrectedAE3Global.GlobalAmalgamationData

end VasiuICM
