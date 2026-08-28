import RequestProject.Conditional.AE3RepresentedFamilyHopfCompatibility
import RequestProject.Conditional.AE3RepresentedQuotientPatching

/-!
# Pairwise Milnor data of the represented `n`-chart diagram

For the two-chart quotient-indexed diagram,
`AE3RepresentedQuotientPatching` proves that each constructed restriction
becomes bijective after base change to the overlap, and computes its kernel:
the left restriction `B_left → Q` has kernel `I_right · B_left`, and
symmetrically.  Those are the two pairwise inputs of Milnor patching.

The proofs use nothing about the two distinguished charts beyond the data that
the represented `n`-chart diagram carries at *every* ordered pair `(i, j)`:
the two component closures and the full big-cell evidence `F.overlapEvidence i j`.
This file therefore records the same statements for the represented `n`-chart
diagram, at every ordered pair of charts:

* `restrictLeft_baseChange_bijective` / `restrictRight_baseChange_bijective`;
* `ker_restrictLeftAlgHom : ker (rl i j) = I j · B i`;
* `ker_restrictRightAlgHom : ker (rr i j) = I i · B j`;
* `restrictLeftAlgHom_surjective` / `restrictRightAlgHom_surjective`.

These are the pairwise half of the `n`-chart patching obligation; the chartwise
half (surjectivity of the chart evaluations of the equalizer and the
computation of their kernels) is what the `n`-chart descent still takes as an
explicit hypothesis, since for more than two charts it is no longer implied by
the pairwise data alone.
-/

namespace VasiuICM

universe u

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1000000

open scoped TensorProduct PiLocalizationBase
open PiLocalizationBase PiLocalizedAE3Group QuotientBaseGeometry
  ComponentAE3Groups OverlapAE3Groups TwoIdealAlgebraPatching

namespace AE3RepresentedComponentPiClosure

variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable (π : O) (hπ : Irreducible π)
variable (R₀ : Type u) [CommRing R₀] [Algebra O R₀]
variable (R : Type u) [CommRing R] [Algebra O R] [Algebra R₀ R]
variable [IsScalarTower O R₀ R] [IsReduced R] [IsNoetherianRing R]
variable [Module.FaithfullyFlat O R]
variable (M₀ : Type u) [AddCommGroup M₀] [Module R₀ M₀]
variable (G : PiLocalizedAE3Group.FreeSourceData O π R₀ M₀)
variable (Chart : Type u)
variable (I : ComponentIdealFamily R Chart)
variable (h : ∀ i, HasHopfClosure O π hπ R₀ R M₀ G Chart I i)

attribute [local instance] chartCoordRAlgebra overlapCoordRAlgebra
  chartCoordScalarTower overlapCoordScalarTower

namespace QuotientIndexedFamilyDiagram

variable (F : QuotientIndexedFamilyDiagram O π hπ R₀ R M₀ G Chart I h)

/-- The constructed left restriction becomes an equivalence after base change
to the overlap, at every ordered pair of charts. -/
theorem restrictLeft_baseChange_bijective (i j : Chart) :
    letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I i j
    Function.Bijective
      ((quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h i j).baseChange
        (componentToOverlapLeft I.ideal i j).toRingHom rfl) := by
  let C := AE3RepresentedComponentPiClosure.toComponentClosureData
    O π hπ R₀ R M₀ G Chart I h
  let A := AE3RepresentedComponentPiClosure.commonAmbientData
    O π hπ R₀ R M₀ G Chart I h i j
  letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I i j
  let e := AffineGroupHopf.ClosedSubgroup.transportQuotientEquiv
    A.leftEquiv
    (LeftPulledGroup O π R₀ R M₀ Chart I G.toSourceData C i j)
  exact AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionHom_baseChange_bijective
    (C.HLocal i) (OverlapRing R Chart I i j) e

/-- The constructed right restriction likewise becomes an equivalence after
base change to the overlap, at every ordered pair of charts. -/
theorem restrictRight_baseChange_bijective (i j : Chart) :
    letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I i j
    Function.Bijective
      ((quotientRestrictRightData O π hπ R₀ R M₀ G Chart I h i j
          (F.overlapEvidence i j)).baseChange
        (componentToOverlapRight I.ideal i j).toRingHom rfl) := by
  let C := AE3RepresentedComponentPiClosure.toComponentClosureData
    O π hπ R₀ R M₀ G Chart I h
  let A := AE3RepresentedComponentPiClosure.commonAmbientData
    O π hπ R₀ R M₀ G Chart I h i j
  letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I i j
  let e := AffineGroupHopf.ClosedSubgroup.transportQuotientEquiv
    A.rightEquiv
    (RightPulledGroup O π R₀ R M₀ Chart I G.toSourceData C i j)
  have heq :
      LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData C A =
        RightOverlapGroup O π R₀ R M₀ Chart I G.toSourceData C A :=
    representedFullOverlapEquality O π hπ R₀ R M₀ G Chart I h i j
      (F.overlapEvidence i j)
  let cast :
      (RightOverlapGroup O π R₀ R M₀ Chart I G.toSourceData C A).toAffineGroup.Coord
        ≃ₐ[OverlapRing R Chart I i j]
      (LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData C A).toAffineGroup.Coord :=
    AlgEquiv.cast
      (A := fun K : A.Ambient.ClosedSubgroup => K.toAffineGroup.Coord) heq.symm
  exact AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionHom_baseChange_bijective
    (C.HLocal j) (OverlapRing R Chart I i j) (e.trans cast)

/-- **The left restriction kernel.**  At every ordered pair of charts, the
kernel of the constructed restriction `B i → Q i j` is the *other* chart ideal
times `B i`. -/
theorem ker_restrictLeftAlgHom (i j : Chart) :
    LinearMap.ker
        (restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h i j).toLinearMap =
      I.ideal j • (⊤ : Submodule R (chartAlgebra O π hπ R₀ R M₀ G Chart I h i)) := by
  letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I i j
  let composite : componentBase I.ideal i →+*
      overlapAlgebra O π hπ R₀ R M₀ G Chart I h i j :=
    (algebraMap (OverlapRing R Chart I i j)
        (overlapAlgebra O π hπ R₀ R M₀ G Chart I h i j)).comp
      (algebraMap (componentBase I.ideal i) (OverlapRing R Chart I i j))
  letI : Algebra (componentBase I.ideal i)
      (overlapAlgebra O π hπ R₀ R M₀ G Chart I h i j) := composite.toAlgebra
  letI : IsScalarTower (componentBase I.ideal i) (OverlapRing R Chart I i j)
      (overlapAlgebra O π hπ R₀ R M₀ G Chart I h i j) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let e := quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h i j
  have hk := ker_scalarExtensionLinear_eq_smul_of_baseChange_injective
    (e := e)
    (componentToOverlapLeft_surjective I.ideal i j)
    (restrictLeft_baseChange_bijective O π hπ R₀ R M₀ G Chart I h i j).injective
  calc
    LinearMap.ker
        (restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h i j).toLinearMap =
        (LinearMap.ker
          (scalarExtensionLinear
            (algebraMap (componentBase I.ideal i) (OverlapRing R Chart I i j))
            e rfl)).restrictScalars R := by
          ext x
          rfl
    _ = (RingHom.ker
          (algebraMap (componentBase I.ideal i) (OverlapRing R Chart I i j)) •
          (⊤ : Submodule (componentBase I.ideal i)
            (chartAlgebra O π hπ R₀ R M₀ G Chart I h i))).restrictScalars R :=
      congrArg (Submodule.restrictScalars R) hk
    _ = I.ideal j • (⊤ : Submodule R (chartAlgebra O π hπ R₀ R M₀ G Chart I h i)) :=
      quotientFactorKernel_smul_left (I.ideal i) (I.ideal j)
        (chartAlgebra O π hπ R₀ R M₀ G Chart I h i)

/-- **The right restriction kernel.**  At every ordered pair of charts, the
kernel of the constructed restriction `B j → Q i j` is the other chart ideal
times `B j`. -/
theorem ker_restrictRightAlgHom (i j : Chart) :
    LinearMap.ker
        (restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h F i j).toLinearMap =
      I.ideal i • (⊤ : Submodule R (chartAlgebra O π hπ R₀ R M₀ G Chart I h j)) := by
  letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I i j
  let composite : componentBase I.ideal j →+*
      overlapAlgebra O π hπ R₀ R M₀ G Chart I h i j :=
    (algebraMap (OverlapRing R Chart I i j)
        (overlapAlgebra O π hπ R₀ R M₀ G Chart I h i j)).comp
      (algebraMap (componentBase I.ideal j) (OverlapRing R Chart I i j))
  letI : Algebra (componentBase I.ideal j)
      (overlapAlgebra O π hπ R₀ R M₀ G Chart I h i j) := composite.toAlgebra
  letI : IsScalarTower (componentBase I.ideal j) (OverlapRing R Chart I i j)
      (overlapAlgebra O π hπ R₀ R M₀ G Chart I h i j) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let e := quotientRestrictRightData O π hπ R₀ R M₀ G Chart I h i j
    (F.overlapEvidence i j)
  have hk := ker_scalarExtensionLinear_eq_smul_of_baseChange_injective
    (e := e)
    (componentToOverlapRight_surjective I.ideal i j)
    (restrictRight_baseChange_bijective O π hπ R₀ R M₀ G Chart I h F i j).injective
  calc
    LinearMap.ker
        (restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h F i j).toLinearMap =
        (LinearMap.ker
          (scalarExtensionLinear
            (algebraMap (componentBase I.ideal j) (OverlapRing R Chart I i j))
            e rfl)).restrictScalars R := by
          ext x
          rfl
    _ = (RingHom.ker
          (algebraMap (componentBase I.ideal j) (OverlapRing R Chart I i j)) •
          (⊤ : Submodule (componentBase I.ideal j)
            (chartAlgebra O π hπ R₀ R M₀ G Chart I h j))).restrictScalars R :=
      congrArg (Submodule.restrictScalars R) hk
    _ = I.ideal i • (⊤ : Submodule R (chartAlgebra O π hπ R₀ R M₀ G Chart I h j)) :=
      quotientFactorKernel_smul (I.ideal i) (I.ideal j)
        (chartAlgebra O π hπ R₀ R M₀ G Chart I h j)

/-- The constructed left restrictions are surjective. -/
theorem restrictLeftAlgHom_surjective (i j : Chart) :
    Function.Surjective (restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h i j) :=
  quotientRestrictLeft_surjective O π hπ R₀ R M₀ G Chart I h i j

/-- The constructed right restrictions are surjective. -/
theorem restrictRightAlgHom_surjective (i j : Chart) :
    Function.Surjective (restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h F i j) :=
  quotientRestrictRight_surjective O π hπ R₀ R M₀ G Chart I h i j
    (F.overlapEvidence i j)

end QuotientIndexedFamilyDiagram

end AE3RepresentedComponentPiClosure

end VasiuICM
