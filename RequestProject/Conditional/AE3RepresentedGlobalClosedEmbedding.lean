import RequestProject.Concrete.GeneralLinearCoordinate
import RequestProject.Conditional.AE3RepresentedQuotientPatching
import RequestProject.Conditional.AE3RepresentedQuotientAffineGroup
import RequestProject.Conditional.AE3RepresentedQuotientRestrictions

/-!
# The represented quotient equalizer inside the global general linear group

This module constructs the contravariant coordinate map from the integral
represented `GL` to the actual two-chart coordinate equalizer.  Its only
compatibility input is the literal equality of the two chart composites on
the represented overlap.  A concrete kernel-lifting condition then proves
surjectivity of the coordinate map.
-/

namespace VasiuICM

universe u

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1000000

open scoped TensorProduct PiLocalizationBase
open PiLocalizationBase PiLocalizedAE3Group QuotientBaseGeometry
  ComponentAE3Groups OverlapAE3Groups

/-- Abstract entrywise extensionality for represented general linear coordinate
maps, kept out of the quotient-overlap namespaces so applications can treat the
two maps as opaque parameters. -/
theorem generalLinearCoordinateAlgHom_eq_of_entry
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {f g : GeneralLinearCoordinate.Coordinate ι R →ₐ[R] B}
    (hentry : ∀ i j,
      f (GeneralLinearCoordinate.entry ι R i j) =
        g (GeneralLinearCoordinate.entry ι R i j)) :
    f = g :=
  GeneralLinearCoordinate.algHom_ext_entry ι R hentry

namespace AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartDiagram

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
variable (h : ∀ i,
  AE3RepresentedComponentPiClosure.HasHopfClosure
    O π hπ R₀ R M₀ G Chart I i)
variable (D : AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartDiagram
  O π hπ R₀ R M₀ G Chart I h)

noncomputable local instance globalEmbeddingLeftCoordRAlgebra : Algebra R D.leftGroup.Coord :=
  (quotientLocalScalarMap O π hπ R₀ R M₀ G Chart I h D.left).toAlgebra

noncomputable local instance globalEmbeddingRightCoordRAlgebra : Algebra R D.rightGroup.Coord :=
  (quotientLocalScalarMap O π hπ R₀ R M₀ G Chart I h D.right).toAlgebra

noncomputable local instance globalEmbeddingOverlapCoordRAlgebra : Algebra R D.overlapGroup.Coord :=
  (quotientOverlapScalarMap O π hπ R₀ R M₀ G Chart I h D.left D.right).toAlgebra

noncomputable local instance globalEmbeddingLeftAmbientRAlgebra :
    Algebra R (AE3RepresentedComponentPiClosure.integralAmbient
      O π R₀ R M₀ G Chart I D.left).Coord :=
  ((algebraMap (componentBase I.ideal D.left)
      (AE3RepresentedComponentPiClosure.integralAmbient
        O π R₀ R M₀ G Chart I D.left).Coord).comp
    (componentQuotient I.ideal D.left)).toAlgebra

noncomputable local instance globalEmbeddingRightAmbientRAlgebra :
    Algebra R (AE3RepresentedComponentPiClosure.integralAmbient
      O π R₀ R M₀ G Chart I D.right).Coord :=
  ((algebraMap (componentBase I.ideal D.right)
      (AE3RepresentedComponentPiClosure.integralAmbient
        O π R₀ R M₀ G Chart I D.right).Coord).comp
    (componentQuotient I.ideal D.right)).toAlgebra

noncomputable local instance globalEmbeddingLeftAmbientScalarTower :
    IsScalarTower R (componentBase I.ideal D.left)
      (AE3RepresentedComponentPiClosure.integralAmbient
        O π R₀ R M₀ G Chart I D.left).Coord :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

noncomputable local instance globalEmbeddingRightAmbientScalarTower :
    IsScalarTower R (componentBase I.ideal D.right)
      (AE3RepresentedComponentPiClosure.integralAmbient
        O π R₀ R M₀ G Chart I D.right).Coord :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

/-- The global integral represented general linear ambient. -/
noncomputable def globalIntegralAmbient : AffineGroupHopf.{u, u} R :=
  GeneralLinearCoordinate.affineGroup G.Index R

/-- The global ambient coordinate ring mapped to the left component quotient. -/
noncomputable def ambientToLeft :
    GeneralLinearCoordinate.Coordinate G.Index R →ₐ[R]
      D.leftGroup.Coord :=
  ((AE3RepresentedComponentPiClosure.closedSubgroup
      O π hπ R₀ R M₀ G Chart I D.left (h D.left)).ideal.mkAlgHom.restrictScalars R).comp
    (GeneralLinearCoordinate.coordinateMap G.Index R
      (componentBase I.ideal D.left))

/-- The global ambient coordinate ring mapped to the right component quotient. -/
noncomputable def ambientToRight :
    GeneralLinearCoordinate.Coordinate G.Index R →ₐ[R]
      D.rightGroup.Coord :=
  ((AE3RepresentedComponentPiClosure.closedSubgroup
      O π hπ R₀ R M₀ G Chart I D.right (h D.right)).ideal.mkAlgHom.restrictScalars R).comp
    (GeneralLinearCoordinate.coordinateMap G.Index R
      (componentBase I.ideal D.right))

/-- Coefficient change on represented `GL` is surjective along a surjective
base map. -/
theorem coordinateMap_surjective_of_algebraMap_surjective
    {S : Type u} [CommRing S] [Algebra R S]
    (hRS : Function.Surjective (algebraMap R S)) :
    Function.Surjective (GeneralLinearCoordinate.coordinateMap G.Index R S) := by
  intro y
  obtain ⟨z, rfl⟩ :=
    (GeneralLinearCoordinate.coordinateBaseChangeEquiv G.Index R S).surjective y
  obtain ⟨x, rfl⟩ := Algebra.TensorProduct.includeRight_surjective
    (R := R) (S := S) (T := GeneralLinearCoordinate.Coordinate G.Index R) hRS z
  refine ⟨x, ?_⟩
  simpa using! (GeneralLinearCoordinate.coordinateBaseChangeEquiv_tmul
    G.Index R S 1 x).symm

/-- The left chart coordinate map from the global ambient is surjective. -/
theorem ambientToLeft_surjective :
    Function.Surjective (ambientToLeft O π hπ R₀ R M₀ G Chart I h D) := by
  simpa only [ambientToLeft, AlgHom.coe_comp, Function.comp_apply] using!
    (AE3RepresentedComponentPiClosure.closedSubgroup
      O π hπ R₀ R M₀ G Chart I D.left (h D.left)).ideal.mkAlgHom_surjective.comp
      (coordinateMap_surjective_of_algebraMap_surjective
        O π R₀ R M₀ G
        (S := componentBase I.ideal D.left) Ideal.Quotient.mk_surjective)

/-- The right chart coordinate map from the global ambient is surjective. -/
theorem ambientToRight_surjective :
    Function.Surjective (ambientToRight O π hπ R₀ R M₀ G Chart I h D) := by
  simpa only [ambientToRight, AlgHom.coe_comp, Function.comp_apply] using!
    (AE3RepresentedComponentPiClosure.closedSubgroup
      O π hπ R₀ R M₀ G Chart I D.right (h D.right)).ideal.mkAlgHom_surjective.comp
      (coordinateMap_surjective_of_algebraMap_surjective
        O π R₀ R M₀ G
        (S := componentBase I.ideal D.right) Ideal.Quotient.mk_surjective)

/-- **Obligation: the two constructed ambient quotient maps agree on the
represented overlap.**

This is the compatibility input consumed (as the explicit hypothesis
`hcompat`) by `ambientCoordinateMap` below.  It is recorded here as a named
statement, not as a theorem: unfolding the two chart restrictions leaves the
comparison of the *left* and *right* transports of the common ambient across
the `AlgEquiv.cast` supplied by `representedFullOverlapEquality`, which is
exactly the represented overlap-comparison boundary described in
`docs/AE3_P2_QUOTIENT_AMALGAM_DESCENT_PROGRESS_REPORT.md`. -/
def AmbientChartCompatibility : Prop :=
  ∀ a : GeneralLinearCoordinate.Coordinate G.Index R,
    D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h
        (ambientToLeft O π hπ R₀ R M₀ G Chart I h D a) =
        D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h
          (ambientToRight O π hπ R₀ R M₀ G Chart I h D a)

/-- The exact contracted-kernel condition for the two ambient chart quotient
maps.  This is the Milnor lifting statement, not a proxy for global
effectivity. -/
def AmbientKernelMapCondition : Prop :=
  Ideal.map
      (ambientToRight O π hπ R₀ R M₀ G Chart I h D).toRingHom
      (RingHom.ker
        (ambientToLeft O π hπ R₀ R M₀ G Chart I h D).toRingHom) =
    RingHom.ker
      (D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom

/-- The complete, source-faithful effectivity input for the global two-chart
comparison.  Its fields are the literal overlap transport equality and the
literal contracted-kernel equality exposed by the constructed maps. -/
structure AmbientGlobalEffectivity where
  chartCompatibility : AmbientChartCompatibility O π hπ R₀ R M₀ G Chart I h D
  kernelMapCondition : AmbientKernelMapCondition O π hπ R₀ R M₀ G Chart I h D

/- **Withdrawn claim.**  The following was stated as a theorem whose proof was
a `simp only`/`unfold` normalization.  That proof does not close the goal: both
sides normalize to quotient classes of the two ambient transports, and their
equality still needs the overlap comparison across `AlgEquiv.cast`.  It is kept
here, commented out, and replaced by the honest statement
`AmbientChartCompatibility` above.

theorem ambientChartCompatibility
    (a : GeneralLinearCoordinate.Coordinate G.Index R) :
    D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h
        (ambientToLeft O π hπ R₀ R M₀ G Chart I h D a) =
      D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h
        (ambientToRight O π hπ R₀ R M₀ G Chart I h D a) := by
  simp only [ambientToLeft, ambientToRight, AlgHom.comp_apply,
    restrictLeftAlgHom, restrictRightAlgHom]
  unfold QuotientIndexedTwoChartDiagram.restrictLeft
    QuotientIndexedTwoChartDiagram.restrictRight
    AE3RepresentedComponentPiClosure.quotientRestrictLeft
    AE3RepresentedComponentPiClosure.quotientRestrictRight
  simp only [AE3RepresentedComponentPiClosure.quotientRestrictLeftData,
    AE3RepresentedComponentPiClosure.quotientRestrictRightData,
    AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionHom_mkAlgHom,
    AffineGroupHopf.ClosedSubgroup.transportQuotientEquiv_mkAlgHom]
-/

/-- The actual global ambient coordinate map into the compatible-coordinate
equalizer.  The input is the literal overlap equality of the two already
constructed chart quotient maps. -/
noncomputable def ambientCoordinateMap
    (hcompat : ∀ a : GeneralLinearCoordinate.Coordinate G.Index R,
      D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h
          (ambientToLeft O π hπ R₀ R M₀ G Chart I h D a) =
        D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h
          (ambientToRight O π hπ R₀ R M₀ G Chart I h D a)) :
    GeneralLinearCoordinate.Coordinate G.Index R →ₐ[R]
      D.coordinateEqualizer where
  toFun a := ⟨
    (ambientToLeft O π hπ R₀ R M₀ G Chart I h D a,
      ambientToRight O π hπ R₀ R M₀ G Chart I h D a),
    hcompat a⟩
  map_one' := by
    apply Subtype.ext
    apply Prod.ext
    · exact (ambientToLeft O π hπ R₀ R M₀ G Chart I h D).map_one
    · exact (ambientToRight O π hπ R₀ R M₀ G Chart I h D).map_one
  map_mul' x y := by
    apply Subtype.ext
    apply Prod.ext
    · exact (ambientToLeft O π hπ R₀ R M₀ G Chart I h D).map_mul x y
    · exact (ambientToRight O π hπ R₀ R M₀ G Chart I h D).map_mul x y
  map_zero' := by
    apply Subtype.ext
    apply Prod.ext
    · exact (ambientToLeft O π hπ R₀ R M₀ G Chart I h D).map_zero
    · exact (ambientToRight O π hπ R₀ R M₀ G Chart I h D).map_zero
  map_add' x y := by
    apply Subtype.ext
    apply Prod.ext
    · exact (ambientToLeft O π hπ R₀ R M₀ G Chart I h D).map_add x y
    · exact (ambientToRight O π hπ R₀ R M₀ G Chart I h D).map_add x y
  commutes' r := by
    apply Subtype.ext
    apply Prod.ext
    · exact (ambientToLeft O π hπ R₀ R M₀ G Chart I h D).commutes r
    · exact (ambientToRight O π hπ R₀ R M₀ G Chart I h D).commutes r

@[simp]
theorem evaluateLeftData_ambientCoordinateMap
    (hcompat) (a : GeneralLinearCoordinate.Coordinate G.Index R) :
    D.evaluateLeftData O π hπ R₀ R M₀ G Chart I h
        (ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat a) =
      ambientToLeft O π hπ R₀ R M₀ G Chart I h D a :=
  rfl

@[simp]
theorem evaluateRightData_ambientCoordinateMap
    (hcompat) (a : GeneralLinearCoordinate.Coordinate G.Index R) :
    D.evaluateRightData O π hπ R₀ R M₀ G Chart I h
        (ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat a) =
      ambientToRight O π hπ R₀ R M₀ G Chart I h D a :=
  rfl

/-- The kernel of the represented global coordinate map is the intersection
of the two ambient chart kernels.  This is purely the kernel calculation for
the constructed compatible pair; it does not identify either kernel with a
component ideal. -/
theorem ker_ambientCoordinateMap
    (hcompat)
    : RingHom.ker
        (ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat).toRingHom =
      RingHom.ker
        (ambientToLeft O π hπ R₀ R M₀ G Chart I h D).toRingHom ⊓
      RingHom.ker
        (ambientToRight O π hπ R₀ R M₀ G Chart I h D).toRingHom := by
  ext a
  constructor
  · intro ha
    change ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat a = 0 at ha
    constructor
    · change ambientToLeft O π hπ R₀ R M₀ G Chart I h D a = 0
      have hp := congrArg (fun x : D.coordinateEqualizer => x.1.1) ha
      simpa using! hp
    · change ambientToRight O π hπ R₀ R M₀ G Chart I h D a = 0
      have hp := congrArg (fun x : D.coordinateEqualizer => x.1.2) ha
      simpa using! hp
  · intro ha
    rcases ha with ⟨haLeft, haRight⟩
    change ambientToLeft O π hπ R₀ R M₀ G Chart I h D a = 0 at haLeft
    change ambientToRight O π hπ R₀ R M₀ G Chart I h D a = 0 at haRight
    apply Subtype.ext
    apply Prod.ext
    · exact haLeft
    · exact haRight

/-- Conversely, surjectivity of the global coordinate map forces the exact
contracted-ideal equation used by the Milnor lifting criterion.  Together
with `ambientCoordinateMap_surjective_of_kernel_map_eq`, this identifies the
remaining global comparison obligation with surjectivity itself. -/
theorem kernel_map_eq_of_ambientCoordinateMap_surjective
    (hcompat)
    (hsurj : Function.Surjective
      (ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat)) :
    Ideal.map
        (ambientToRight O π hπ R₀ R M₀ G Chart I h D).toRingHom
        (RingHom.ker
          (ambientToLeft O π hπ R₀ R M₀ G Chart I h D).toRingHom) =
      RingHom.ker
        (D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h
        (ambientToRight O π hπ R₀ R M₀ G Chart I h D a) = 0
    rw [← hcompat a]
    change ambientToLeft O π hπ R₀ R M₀ G Chart I h D a = 0 at ha
    rw [ha, map_zero]
  · intro c hc
    change D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h c = 0 at hc
    have hcompatZero :
      D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h 0 =
        D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h c := by
      rw [map_zero, hc]
    let x : D.coordinateEqualizer := ⟨(0, c), hcompatZero⟩
    obtain ⟨a, ha⟩ := hsurj x
    have haLeft : ambientToLeft O π hπ R₀ R M₀ G Chart I h D a = 0 := by
      have hp := congrArg (fun y : D.coordinateEqualizer => y.1.1) ha
      simpa [x] using! hp
    have haRight : ambientToRight O π hπ R₀ R M₀ G Chart I h D a = c := by
      have hp := congrArg (fun y : D.coordinateEqualizer => y.1.2) ha
      simpa [x] using! hp
    rw [← haRight]
    exact Ideal.mem_map_of_mem _ haLeft

/-- Surjectivity of the global coordinate map from the exact Milnor
kernel-lifting step: an element in the kernel on the right chart can be lifted
while fixing the already chosen left lift. -/
theorem ambientCoordinateMap_surjective_of_kernel_lifting
    (hcompat)
    (hkerLift : ∀ c : D.rightGroup.Coord,
      D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h c = 0 →
      ∃ a : GeneralLinearCoordinate.Coordinate G.Index R,
        ambientToLeft O π hπ R₀ R M₀ G Chart I h D a = 0 ∧
        ambientToRight O π hπ R₀ R M₀ G Chart I h D a = c) :
    Function.Surjective
      (ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat) := by
  intro x
  obtain ⟨a₀, ha₀⟩ := ambientToLeft_surjective O π hπ R₀ R M₀ G Chart I h D x.1.1
  let c := x.1.2 - ambientToRight O π hπ R₀ R M₀ G Chart I h D a₀
  have hc : D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h c = 0 := by
    rw [map_sub, ← hcompat a₀, ha₀]
    exact sub_eq_zero.mpr x.2.symm
  obtain ⟨a₁, ha₁l, ha₁r⟩ := hkerLift c hc
  refine ⟨a₀ + a₁, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change ambientToLeft O π hπ R₀ R M₀ G Chart I h D (a₀ + a₁) = x.1.1
    rw [map_add, ha₀, ha₁l, add_zero]
  · change ambientToRight O π hπ R₀ R M₀ G Chart I h D (a₀ + a₁) = x.1.2
    rw [map_add, ha₁r]
    change ambientToRight O π hπ R₀ R M₀ G Chart I h D a₀ +
      (x.1.2 - ambientToRight O π hπ R₀ R M₀ G Chart I h D a₀) = x.1.2
    abel

/-- Ideal-theoretic Milnor criterion for the global coordinate map to be
surjective.  This isolates the exact contracted-ideal statement still needed:
the right-chart image of the kernel of the left chart quotient is precisely
the kernel of restriction to the overlap. -/
theorem ambientCoordinateMap_surjective_of_kernel_map_eq
    (hcompat)
    (hkerMap :
      Ideal.map
          (ambientToRight O π hπ R₀ R M₀ G Chart I h D).toRingHom
          (RingHom.ker
            (ambientToLeft O π hπ R₀ R M₀ G Chart I h D).toRingHom) =
        RingHom.ker
          (D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom) :
    Function.Surjective
      (ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat) := by
  apply ambientCoordinateMap_surjective_of_kernel_lifting
    O π hπ R₀ R M₀ G Chart I h D hcompat
  intro c hc
  have hcmem : c ∈ RingHom.ker
      (D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom := hc
  rw [← hkerMap] at hcmem
  obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective
    (ambientToRight O π hπ R₀ R M₀ G Chart I h D).toRingHom
    (ambientToRight_surjective O π hπ R₀ R M₀ G Chart I h D)).mp hcmem
  exact ⟨a, ha, rfl⟩

/-- The represented global comparison is surjective exactly when the
contracted-ideal equation holds.  This equivalence isolates the remaining
effectivity input in its sharpest form. -/
theorem ambientCoordinateMap_surjective_iff_kernel_map_eq
    (hcompat) :
    Function.Surjective
        (ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat) ↔
      Ideal.map
          (ambientToRight O π hπ R₀ R M₀ G Chart I h D).toRingHom
          (RingHom.ker
            (ambientToLeft O π hπ R₀ R M₀ G Chart I h D).toRingHom) =
        RingHom.ker
          (D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom := by
  constructor
  · exact kernel_map_eq_of_ambientCoordinateMap_surjective
      O π hπ R₀ R M₀ G Chart I h D hcompat
  · exact ambientCoordinateMap_surjective_of_kernel_map_eq
      O π hπ R₀ R M₀ G Chart I h D hcompat

/-- The bundled global-effectivity input produces the surjective ambient
coordinate map into the actual compatible-coordinate equalizer. -/
theorem AmbientGlobalEffectivity.coordinateMap_surjective
    (E : AmbientGlobalEffectivity O π hπ R₀ R M₀ G Chart I h D) :
    Function.Surjective
      (ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D E.chartCompatibility) :=
  ambientCoordinateMap_surjective_of_kernel_map_eq
    O π hπ R₀ R M₀ G Chart I h D E.chartCompatibility E.kernelMapCondition

end AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartDiagram

namespace AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram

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
variable (h : ∀ i,
  AE3RepresentedComponentPiClosure.HasHopfClosure
    O π hπ R₀ R M₀ G Chart I i)
variable (D : AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram
  O π hπ R₀ R M₀ G Chart I h)

noncomputable local instance reducedGlobalEmbeddingLeftCoordRAlgebra :
    Algebra R D.leftGroup.Coord :=
  (quotientLocalScalarMap O π hπ R₀ R M₀ G Chart I h D.left).toAlgebra

noncomputable local instance reducedGlobalEmbeddingRightCoordRAlgebra :
    Algebra R D.rightGroup.Coord :=
  (quotientLocalScalarMap O π hπ R₀ R M₀ G Chart I h D.right).toAlgebra

noncomputable local instance reducedGlobalEmbeddingOverlapCoordRAlgebra :
    Algebra R D.overlapGroup.Coord :=
  (quotientOverlapScalarMap O π hπ R₀ R M₀ G Chart I h D.left D.right).toAlgebra

noncomputable local instance reducedGlobalEmbeddingChartCoordAlgebra
    (s : QuotientIndexedTwoChartDiagram.Side) :
    Algebra
      (chartBase O π hπ R₀ R M₀ G Chart I h D s)
      (chartCoord O π hπ R₀ R M₀ G Chart I h D s) := by
  cases s <;> simp only [chartBase, chartCoord] <;> infer_instance

noncomputable local instance reducedGlobalEmbeddingLeftCoordScalarTower :
    IsScalarTower R (componentBase I.ideal D.left) D.leftGroup.Coord :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

noncomputable local instance reducedGlobalEmbeddingRightCoordScalarTower :
    IsScalarTower R (componentBase I.ideal D.right) D.rightGroup.Coord :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

noncomputable local instance reducedGlobalEmbeddingLeftAmbientRAlgebra :
    Algebra R (AE3RepresentedComponentPiClosure.integralAmbient
      O π R₀ R M₀ G Chart I D.left).Coord :=
  ((algebraMap (componentBase I.ideal D.left)
      (AE3RepresentedComponentPiClosure.integralAmbient
        O π R₀ R M₀ G Chart I D.left).Coord).comp
    (componentQuotient I.ideal D.left)).toAlgebra

noncomputable local instance reducedGlobalEmbeddingRightAmbientRAlgebra :
    Algebra R (AE3RepresentedComponentPiClosure.integralAmbient
      O π R₀ R M₀ G Chart I D.right).Coord :=
  ((algebraMap (componentBase I.ideal D.right)
      (AE3RepresentedComponentPiClosure.integralAmbient
        O π R₀ R M₀ G Chart I D.right).Coord).comp
    (componentQuotient I.ideal D.right)).toAlgebra

noncomputable local instance reducedGlobalEmbeddingLeftAmbientScalarTower :
    IsScalarTower R (componentBase I.ideal D.left)
      (AE3RepresentedComponentPiClosure.integralAmbient
        O π R₀ R M₀ G Chart I D.left).Coord :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

noncomputable local instance reducedGlobalEmbeddingRightAmbientScalarTower :
    IsScalarTower R (componentBase I.ideal D.right)
      (AE3RepresentedComponentPiClosure.integralAmbient
        O π R₀ R M₀ G Chart I D.right).Coord :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

/-- The global integral represented general linear ambient on the reduced
overlap route. -/
noncomputable def globalIntegralAmbient : AffineGroupHopf.{u, u} R :=
  GeneralLinearCoordinate.affineGroup G.Index R

/-- The global ambient coordinate ring mapped to the left reduced component
quotient. -/
noncomputable def ambientToLeft :
    GeneralLinearCoordinate.Coordinate G.Index R →ₐ[R]
      D.leftGroup.Coord :=
  ((AE3RepresentedComponentPiClosure.closedSubgroup
      O π hπ R₀ R M₀ G Chart I D.left (h D.left)).ideal.mkAlgHom.restrictScalars R).comp
    (GeneralLinearCoordinate.coordinateMap G.Index R
      (componentBase I.ideal D.left))

/-- The global ambient coordinate ring mapped to the right reduced component
quotient. -/
noncomputable def ambientToRight :
    GeneralLinearCoordinate.Coordinate G.Index R →ₐ[R]
      D.rightGroup.Coord :=
  ((AE3RepresentedComponentPiClosure.closedSubgroup
      O π hπ R₀ R M₀ G Chart I D.right (h D.right)).ideal.mkAlgHom.restrictScalars R).comp
    (GeneralLinearCoordinate.coordinateMap G.Index R
      (componentBase I.ideal D.right))

/-- Coefficient change on represented `GL` is surjective along a surjective
base map. -/
theorem coordinateMap_surjective_of_algebraMap_surjective
    {S : Type u} [CommRing S] [Algebra R S]
    (hRS : Function.Surjective (algebraMap R S)) :
    Function.Surjective (GeneralLinearCoordinate.coordinateMap G.Index R S) := by
  intro y
  obtain ⟨z, rfl⟩ :=
    (GeneralLinearCoordinate.coordinateBaseChangeEquiv G.Index R S).surjective y
  obtain ⟨x, rfl⟩ := Algebra.TensorProduct.includeRight_surjective
    (R := R) (S := S) (T := GeneralLinearCoordinate.Coordinate G.Index R) hRS z
  refine ⟨x, ?_⟩
  simpa using! (GeneralLinearCoordinate.coordinateBaseChangeEquiv_tmul
    G.Index R S 1 x).symm

/-- The left reduced chart coordinate map from the global ambient is
surjective. -/
theorem ambientToLeft_surjective :
    Function.Surjective (ambientToLeft O π hπ R₀ R M₀ G Chart I h D) := by
  simpa only [ambientToLeft, AlgHom.coe_comp, Function.comp_apply] using!
    (AE3RepresentedComponentPiClosure.closedSubgroup
      O π hπ R₀ R M₀ G Chart I D.left (h D.left)).ideal.mkAlgHom_surjective.comp
      (coordinateMap_surjective_of_algebraMap_surjective
        O π R₀ R M₀ G
        (S := componentBase I.ideal D.left) Ideal.Quotient.mk_surjective)

/-- The right reduced chart coordinate map from the global ambient is
surjective. -/
theorem ambientToRight_surjective :
    Function.Surjective (ambientToRight O π hπ R₀ R M₀ G Chart I h D) := by
  simpa only [ambientToRight, AlgHom.coe_comp, Function.comp_apply] using!
    (AE3RepresentedComponentPiClosure.closedSubgroup
      O π hπ R₀ R M₀ G Chart I D.right (h D.right)).ideal.mkAlgHom_surjective.comp
      (coordinateMap_surjective_of_algebraMap_surjective
        O π R₀ R M₀ G
        (S := componentBase I.ideal D.right) Ideal.Quotient.mk_surjective)

/-- The left ambient quotient map preserves the identity section after
quotienting the global base to the left component base. -/
theorem ambientToLeft_counit :
    (D.leftGroup.counitAlgHom.restrictScalars R).comp
        (ambientToLeft O π hπ R₀ R M₀ G Chart I h D) =
      (componentQuotientAlgHom I.ideal D.left).comp
        (GeneralLinearCoordinate.counitAlgHom G.Index R) := by
  apply GeneralLinearCoordinate.algHom_ext_entry G.Index R
  intro i j
  change Coalgebra.counit (R := componentBase I.ideal D.left)
      ((AE3RepresentedComponentPiClosure.closedSubgroup
        O π hπ R₀ R M₀ G Chart I D.left (h D.left)).ideal.mkAlgHom
        (GeneralLinearCoordinate.coordinateMap G.Index R
          (componentBase I.ideal D.left)
          (GeneralLinearCoordinate.entry G.Index R i j))) =
    (componentQuotientAlgHom I.ideal D.left)
      (GeneralLinearCoordinate.counitAlgHom G.Index R
        (GeneralLinearCoordinate.entry G.Index R i j))
  rw [GeneralLinearCoordinate.coordinateMap_entry, HopfIdeal.counit_mk]
  change GeneralLinearCoordinate.counitAlgHom G.Index (componentBase I.ideal D.left)
      (GeneralLinearCoordinate.entry G.Index (componentBase I.ideal D.left) i j) =
    (componentQuotientAlgHom I.ideal D.left)
      (GeneralLinearCoordinate.counitAlgHom G.Index R
        (GeneralLinearCoordinate.entry G.Index R i j))
  rw [GeneralLinearCoordinate.counitAlgHom_entry,
    GeneralLinearCoordinate.counitAlgHom_entry]
  split <;> simp

/-- The right ambient quotient map preserves the identity section after
quotienting the global base to the right component base. -/
theorem ambientToRight_counit :
    (D.rightGroup.counitAlgHom.restrictScalars R).comp
        (ambientToRight O π hπ R₀ R M₀ G Chart I h D) =
      (componentQuotientAlgHom I.ideal D.right).comp
        (GeneralLinearCoordinate.counitAlgHom G.Index R) := by
  apply GeneralLinearCoordinate.algHom_ext_entry G.Index R
  intro i j
  change Coalgebra.counit (R := componentBase I.ideal D.right)
      ((AE3RepresentedComponentPiClosure.closedSubgroup
        O π hπ R₀ R M₀ G Chart I D.right (h D.right)).ideal.mkAlgHom
        (GeneralLinearCoordinate.coordinateMap G.Index R
          (componentBase I.ideal D.right)
          (GeneralLinearCoordinate.entry G.Index R i j))) =
    (componentQuotientAlgHom I.ideal D.right)
      (GeneralLinearCoordinate.counitAlgHom G.Index R
        (GeneralLinearCoordinate.entry G.Index R i j))
  rw [GeneralLinearCoordinate.coordinateMap_entry, HopfIdeal.counit_mk]
  change GeneralLinearCoordinate.counitAlgHom G.Index (componentBase I.ideal D.right)
      (GeneralLinearCoordinate.entry G.Index (componentBase I.ideal D.right) i j) =
    (componentQuotientAlgHom I.ideal D.right)
      (GeneralLinearCoordinate.counitAlgHom G.Index R
        (GeneralLinearCoordinate.entry G.Index R i j))
  rw [GeneralLinearCoordinate.counitAlgHom_entry,
    GeneralLinearCoordinate.counitAlgHom_entry]
  split <;> simp

/-- Reduced-route overlap compatibility for the two constructed ambient
quotient maps. -/
def AmbientChartCompatibility : Prop :=
  ∀ a : GeneralLinearCoordinate.Coordinate G.Index R,
    D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h
        (ambientToLeft O π hπ R₀ R M₀ G Chart I h D a) =
      D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h
        (ambientToRight O π hπ R₀ R M₀ G Chart I h D a)

/-- The left ambient-to-overlap composite as a fixed ring homomorphism. -/
noncomputable def leftOverlapCompositeRingHom :
    GeneralLinearCoordinate.Coordinate G.Index R →+*
      D.overlapGroup.Coord :=
  (D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom.comp
    (ambientToLeft O π hπ R₀ R M₀ G Chart I h D).toRingHom

/-- The right ambient-to-overlap composite as a fixed ring homomorphism. -/
noncomputable def rightOverlapCompositeRingHom :
    GeneralLinearCoordinate.Coordinate G.Index R →+*
      D.overlapGroup.Coord :=
  (D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom.comp
    (ambientToRight O π hπ R₀ R M₀ G Chart I h D).toRingHom

/-- The left ambient-to-overlap composite as a fixed `R`-algebra homomorphism. -/
noncomputable def leftOverlapCompositeAlgHom :
    GeneralLinearCoordinate.Coordinate G.Index R →ₐ[R]
      D.overlapGroup.Coord :=
  (D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h).comp
    (ambientToLeft O π hπ R₀ R M₀ G Chart I h D)

/-- The right ambient-to-overlap composite as a fixed `R`-algebra homomorphism. -/
noncomputable def rightOverlapCompositeAlgHom :
    GeneralLinearCoordinate.Coordinate G.Index R →ₐ[R]
      D.overlapGroup.Coord :=
  (D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h).comp
    (ambientToRight O π hπ R₀ R M₀ G Chart I h D)

/-- The left reduced overlap composite restricted to the polynomial
matrix-coordinate subalgebra. -/
noncomputable def leftOverlapPolynomialEval :
    GeneralLinearCoordinate.MatrixPolynomial G.Index R →
      D.overlapGroup.Coord :=
  fun p =>
    D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h
      (ambientToLeft O π hπ R₀ R M₀ G Chart I h D
        (algebraMap
          (GeneralLinearCoordinate.MatrixPolynomial G.Index R)
          (GeneralLinearCoordinate.Coordinate G.Index R) p))

theorem leftOverlapCompositeRingHom_algebraMap_eq_leftOverlapPolynomialEval
    (p : GeneralLinearCoordinate.MatrixPolynomial G.Index R) :
    leftOverlapCompositeRingHom O π hπ R₀ R M₀ G Chart I h D
        (algebraMap
          (GeneralLinearCoordinate.MatrixPolynomial G.Index R)
          (GeneralLinearCoordinate.Coordinate G.Index R) p) =
      leftOverlapPolynomialEval O π hπ R₀ R M₀ G Chart I h D p :=
  rfl

theorem leftOverlapCompositeAlgHom_algebraMap_eq_leftOverlapPolynomialEval
    (p : GeneralLinearCoordinate.MatrixPolynomial G.Index R) :
    leftOverlapCompositeAlgHom O π hπ R₀ R M₀ G Chart I h D
        (algebraMap
          (GeneralLinearCoordinate.MatrixPolynomial G.Index R)
          (GeneralLinearCoordinate.Coordinate G.Index R) p) =
      leftOverlapPolynomialEval O π hπ R₀ R M₀ G Chart I h D p :=
  rfl

/-- The right reduced overlap composite restricted to the polynomial
matrix-coordinate subalgebra. -/
noncomputable def rightOverlapPolynomialEval :
    GeneralLinearCoordinate.MatrixPolynomial G.Index R →
      D.overlapGroup.Coord :=
  fun p =>
    D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h
      (ambientToRight O π hπ R₀ R M₀ G Chart I h D
        (algebraMap
          (GeneralLinearCoordinate.MatrixPolynomial G.Index R)
          (GeneralLinearCoordinate.Coordinate G.Index R) p))

/-- The right polynomial-coordinate evaluation induced by the named right
`AlgHom` composite. -/
noncomputable def rightOverlapNamedPolynomialEval :
    GeneralLinearCoordinate.MatrixPolynomial G.Index R →
      D.overlapGroup.Coord :=
  fun p =>
    rightOverlapCompositeAlgHom O π hπ R₀ R M₀ G Chart I h D
      (algebraMap
        (GeneralLinearCoordinate.MatrixPolynomial G.Index R)
        (GeneralLinearCoordinate.Coordinate G.Index R) p)

/-- The left reduced overlap composite sends a global represented `GL`
coordinate entry to the corresponding coordinate class in the chosen common
overlap quotient. -/
theorem restrictLeftAlgHom_ambientToLeft_entry (p q : G.Index) :
    D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h
        (ambientToLeft O π hπ R₀ R M₀ G Chart I h D
          (GeneralLinearCoordinate.entry G.Index R p q)) =
      (LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData
        (AE3RepresentedComponentPiClosure.toComponentClosureData
          O π hπ R₀ R M₀ G Chart I h)
        (AE3RepresentedComponentPiClosure.commonAmbientData
          O π hπ R₀ R M₀ G Chart I h D.left D.right)).ideal.mkAlgHom
        (GeneralLinearCoordinate.entry G.Index
          (OverlapRing R Chart I D.left D.right) p q) := by
  change quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h D.left D.right
      ((AE3RepresentedComponentPiClosure.closedSubgroup
          O π hπ R₀ R M₀ G Chart I D.left (h D.left)).ideal.mkAlgHom
        (GeneralLinearCoordinate.coordinateMap G.Index R
          (componentBase I.ideal D.left)
          (GeneralLinearCoordinate.entry G.Index R p q))) =
    (LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData
      (AE3RepresentedComponentPiClosure.toComponentClosureData
        O π hπ R₀ R M₀ G Chart I h)
      (AE3RepresentedComponentPiClosure.commonAmbientData
        O π hπ R₀ R M₀ G Chart I h D.left D.right)).ideal.mkAlgHom
      (GeneralLinearCoordinate.entry G.Index
        (OverlapRing R Chart I D.left D.right) p q)
  exact AE3RepresentedComponentPiClosure.quotientRestrictLeftData_mk_coordinateMap_entry
    O π hπ R₀ R M₀ G Chart I h D.left D.right p q

/-- The right reduced overlap composite sends a global represented `GL`
coordinate entry to the same coordinate class in the chosen common overlap
quotient, using the reduced overlap equality and nilpotent-thickening
comparison. -/
theorem restrictRightAlgHom_ambientToRight_entry (p q : G.Index) :
    D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h
        (ambientToRight O π hπ R₀ R M₀ G Chart I h D
          (GeneralLinearCoordinate.entry G.Index R p q)) =
      (LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData
        (AE3RepresentedComponentPiClosure.toComponentClosureData
          O π hπ R₀ R M₀ G Chart I h)
        (AE3RepresentedComponentPiClosure.commonAmbientData
          O π hπ R₀ R M₀ G Chart I h D.left D.right)).ideal.mkAlgHom
        (GeneralLinearCoordinate.entry G.Index
          (OverlapRing R Chart I D.left D.right) p q) := by
  change quotientRestrictRightDataOfReduced O π hπ R₀ R M₀ G Chart I h
      D.left D.right D.reducedOverlap D.thickening
      ((AE3RepresentedComponentPiClosure.closedSubgroup
          O π hπ R₀ R M₀ G Chart I D.right (h D.right)).ideal.mkAlgHom
        (GeneralLinearCoordinate.coordinateMap G.Index R
          (componentBase I.ideal D.right)
          (GeneralLinearCoordinate.entry G.Index R p q))) =
    (LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData
      (AE3RepresentedComponentPiClosure.toComponentClosureData
        O π hπ R₀ R M₀ G Chart I h)
      (AE3RepresentedComponentPiClosure.commonAmbientData
        O π hπ R₀ R M₀ G Chart I h D.left D.right)).ideal.mkAlgHom
      (GeneralLinearCoordinate.entry G.Index
        (OverlapRing R Chart I D.left D.right) p q)
  exact AE3RepresentedComponentPiClosure.quotientRestrictRightDataOfReduced_mk_coordinateMap_entry
    O π hπ R₀ R M₀ G Chart I h D.left D.right D.reducedOverlap D.thickening p q

-- Mathlib Dec 2026: instance search on polynomial rings needs Mathlib default transparency.
set_option backward.isDefEq.respectTransparency true in
/-- Pointwise polynomial-level compatibility of the two reduced overlap
composites before localizing the represented `GL` coordinate ring at the
determinant. -/
theorem restrictAlgHom_ambientToLeft_eq_ambientToRight_matrixPolynomial_apply
    (p : GeneralLinearCoordinate.MatrixPolynomial G.Index R) :
    D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h
        (ambientToLeft O π hπ R₀ R M₀ G Chart I h D
          (algebraMap
            (GeneralLinearCoordinate.MatrixPolynomial G.Index R)
            (GeneralLinearCoordinate.Coordinate G.Index R) p)) =
      D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h
        (ambientToRight O π hπ R₀ R M₀ G Chart I h D
          (algebraMap
            (GeneralLinearCoordinate.MatrixPolynomial G.Index R)
            (GeneralLinearCoordinate.Coordinate G.Index R) p)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      change
        D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h
            (ambientToLeft O π hπ R₀ R M₀ G Chart I h D
              (algebraMap R (GeneralLinearCoordinate.Coordinate G.Index R) a)) =
          D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h
            (ambientToRight O π hπ R₀ R M₀ G Chart I h D
              (algebraMap R (GeneralLinearCoordinate.Coordinate G.Index R) a))
      erw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | add p q hp hq =>
      calc
        D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h
            (ambientToLeft O π hπ R₀ R M₀ G Chart I h D
              (algebraMap
                (GeneralLinearCoordinate.MatrixPolynomial G.Index R)
                (GeneralLinearCoordinate.Coordinate G.Index R) (p + q))) =
            D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h
              (ambientToLeft O π hπ R₀ R M₀ G Chart I h D
                (algebraMap
                  (GeneralLinearCoordinate.MatrixPolynomial G.Index R)
                  (GeneralLinearCoordinate.Coordinate G.Index R) p)) +
            D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h
              (ambientToLeft O π hπ R₀ R M₀ G Chart I h D
                (algebraMap
                  (GeneralLinearCoordinate.MatrixPolynomial G.Index R)
                  (GeneralLinearCoordinate.Coordinate G.Index R) q)) := by
              rw [map_add, map_add, map_add]
        _ =
            D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h
              (ambientToRight O π hπ R₀ R M₀ G Chart I h D
                (algebraMap
                  (GeneralLinearCoordinate.MatrixPolynomial G.Index R)
                  (GeneralLinearCoordinate.Coordinate G.Index R) p)) +
            D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h
              (ambientToRight O π hπ R₀ R M₀ G Chart I h D
                (algebraMap
                  (GeneralLinearCoordinate.MatrixPolynomial G.Index R)
                  (GeneralLinearCoordinate.Coordinate G.Index R) q)) := by
              rw [hp, hq]
        _ =
            D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h
              (ambientToRight O π hπ R₀ R M₀ G Chart I h D
                (algebraMap
                  (GeneralLinearCoordinate.MatrixPolynomial G.Index R)
                  (GeneralLinearCoordinate.Coordinate G.Index R) (p + q))) := by
              rw [map_add, map_add, map_add]
  | mul_X p pq hp =>
      have hX :
          D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h
              (ambientToLeft O π hπ R₀ R M₀ G Chart I h D
                (algebraMap
                  (GeneralLinearCoordinate.MatrixPolynomial G.Index R)
                  (GeneralLinearCoordinate.Coordinate G.Index R)
                  (MvPolynomial.X pq))) =
            D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h
              (ambientToRight O π hπ R₀ R M₀ G Chart I h D
                (algebraMap
                  (GeneralLinearCoordinate.MatrixPolynomial G.Index R)
                  (GeneralLinearCoordinate.Coordinate G.Index R)
                  (MvPolynomial.X pq))) := by
        change
          D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h
              (ambientToLeft O π hπ R₀ R M₀ G Chart I h D
                (GeneralLinearCoordinate.entry G.Index R pq.1 pq.2)) =
            D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h
              (ambientToRight O π hπ R₀ R M₀ G Chart I h D
                (GeneralLinearCoordinate.entry G.Index R pq.1 pq.2))
        exact
          (restrictLeftAlgHom_ambientToLeft_entry
            O π hπ R₀ R M₀ G Chart I h D pq.1 pq.2).trans
            (restrictRightAlgHom_ambientToRight_entry
              O π hπ R₀ R M₀ G Chart I h D pq.1 pq.2).symm
      calc
        D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h
            (ambientToLeft O π hπ R₀ R M₀ G Chart I h D
              (algebraMap
                (GeneralLinearCoordinate.MatrixPolynomial G.Index R)
                (GeneralLinearCoordinate.Coordinate G.Index R) (p * MvPolynomial.X pq))) =
            D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h
              (ambientToLeft O π hπ R₀ R M₀ G Chart I h D
                (algebraMap
                  (GeneralLinearCoordinate.MatrixPolynomial G.Index R)
                  (GeneralLinearCoordinate.Coordinate G.Index R) p)) *
            D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h
              (ambientToLeft O π hπ R₀ R M₀ G Chart I h D
                (algebraMap
                  (GeneralLinearCoordinate.MatrixPolynomial G.Index R)
                  (GeneralLinearCoordinate.Coordinate G.Index R)
                  (MvPolynomial.X pq))) := by
              rw [map_mul, map_mul, map_mul]
        _ =
            D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h
              (ambientToRight O π hπ R₀ R M₀ G Chart I h D
                (algebraMap
                  (GeneralLinearCoordinate.MatrixPolynomial G.Index R)
                  (GeneralLinearCoordinate.Coordinate G.Index R) p)) *
            D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h
              (ambientToRight O π hπ R₀ R M₀ G Chart I h D
                (algebraMap
                  (GeneralLinearCoordinate.MatrixPolynomial G.Index R)
                  (GeneralLinearCoordinate.Coordinate G.Index R)
                  (MvPolynomial.X pq))) := by
              rw [hp, hX]
        _ =
            D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h
              (ambientToRight O π hπ R₀ R M₀ G Chart I h D
                (algebraMap
                  (GeneralLinearCoordinate.MatrixPolynomial G.Index R)
                  (GeneralLinearCoordinate.Coordinate G.Index R) (p * MvPolynomial.X pq))) := by
              rw [map_mul, map_mul, map_mul]

/-- The left and right polynomial-coordinate evaluations agree before
localizing the represented `GL` coordinate algebra. -/
theorem leftOverlapPolynomialEval_eq_rightOverlapPolynomialEval
    (p : GeneralLinearCoordinate.MatrixPolynomial G.Index R) :
    leftOverlapPolynomialEval O π hπ R₀ R M₀ G Chart I h D p =
      rightOverlapPolynomialEval O π hπ R₀ R M₀ G Chart I h D p := by
  exact restrictAlgHom_ambientToLeft_eq_ambientToRight_matrixPolynomial_apply
    O π hπ R₀ R M₀ G Chart I h D p

/-- The two reduced overlap composites agree on every global matrix-coordinate
entry. -/
theorem restrictAlgHom_ambientToLeft_eq_ambientToRight_entry
    (i j : G.Index) :
    D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h
        (ambientToLeft O π hπ R₀ R M₀ G Chart I h D
          (GeneralLinearCoordinate.entry G.Index R i j)) =
      D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h
        (ambientToRight O π hπ R₀ R M₀ G Chart I h D
          (GeneralLinearCoordinate.entry G.Index R i j)) :=
  (restrictLeftAlgHom_ambientToLeft_entry
    O π hπ R₀ R M₀ G Chart I h D i j).trans
    (restrictRightAlgHom_ambientToRight_entry
      O π hπ R₀ R M₀ G Chart I h D i j).symm

/-- Abstract conversion from equality of two maps into the overlap coordinate
ring, together with pointwise identifications with the left and right reduced
chart composites, to the chart compatibility predicate. -/
theorem ambientChartCompatibility_of_pointwise_identified_maps
    (f g : GeneralLinearCoordinate.Coordinate G.Index R →ₐ[R]
      D.overlapGroup.Coord)
    (hfg : f = g)
    (hf : ∀ a,
      f a =
        D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h
          (ambientToLeft O π hπ R₀ R M₀ G Chart I h D a))
    (hg : ∀ a,
      g a =
        D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h
          (ambientToRight O π hπ R₀ R M₀ G Chart I h D a)) :
    AmbientChartCompatibility O π hπ R₀ R M₀ G Chart I h D := by
  intro a
  exact (hf a).symm.trans ((congrArg (fun φ => φ a) hfg).trans (hg a))

/-- If two abstract maps into the overlap coordinate ring are pointwise the left
and right reduced chart composites, then the checked entrywise overlap equality
extends to the chart compatibility predicate. -/
theorem ambientChartCompatibility_of_entry_identified_maps
    (f g : GeneralLinearCoordinate.Coordinate G.Index R →ₐ[R]
      D.overlapGroup.Coord)
    (hf : ∀ a,
      f a =
        D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h
          (ambientToLeft O π hπ R₀ R M₀ G Chart I h D a))
    (hg : ∀ a,
      g a =
        D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h
          (ambientToRight O π hπ R₀ R M₀ G Chart I h D a)) :
    AmbientChartCompatibility O π hπ R₀ R M₀ G Chart I h D := by
  apply ambientChartCompatibility_of_pointwise_identified_maps
    O π hπ R₀ R M₀ G Chart I h D f g
  · apply generalLinearCoordinateAlgHom_eq_of_entry
    intro i j
    exact
      (hf (GeneralLinearCoordinate.entry G.Index R i j)).trans
        ((restrictAlgHom_ambientToLeft_eq_ambientToRight_entry
          O π hπ R₀ R M₀ G Chart I h D i j).trans
          (hg (GeneralLinearCoordinate.entry G.Index R i j)).symm)
  · exact hf
  · exact hg

/-- The right ambient-to-overlap composite packaged so that its underlying
function is the literal composite, with no structural unfolding required. -/
noncomputable def rightOverlapComposite :
    GeneralLinearCoordinate.Coordinate G.Index R →+*
      D.overlapGroup.Coord where
  toFun a :=
    D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h
      (ambientToRight O π hπ R₀ R M₀ G Chart I h D a)
  map_one' := by simp only [map_one]
  map_mul' a b := by simp only [map_mul]
  map_zero' := by simp only [map_zero]
  map_add' a b := by simp only [map_add]

set_option maxHeartbeats 100000 in
theorem rightOverlapComposite_apply (a : GeneralLinearCoordinate.Coordinate G.Index R) :
    rightOverlapComposite O π hπ R₀ R M₀ G Chart I h D a =
      D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h
        (ambientToRight O π hπ R₀ R M₀ G Chart I h D a) := rfl

/-- The left ambient-to-overlap composite packaged the same way. -/
noncomputable def leftOverlapComposite :
    GeneralLinearCoordinate.Coordinate G.Index R →+*
      D.overlapGroup.Coord where
  toFun a :=
    D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h
      (ambientToLeft O π hπ R₀ R M₀ G Chart I h D a)
  map_one' := by simp only [map_one]
  map_mul' a b := by simp only [map_mul]
  map_zero' := by simp only [map_zero]
  map_add' a b := by simp only [map_add]

set_option maxHeartbeats 100000 in
theorem leftOverlapComposite_apply (a : GeneralLinearCoordinate.Coordinate G.Index R) :
    leftOverlapComposite O π hπ R₀ R M₀ G Chart I h D a =
      D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h
        (ambientToLeft O π hπ R₀ R M₀ G Chart I h D a) := rfl

/-- The two reduced overlap composites agree on the whole represented `GL`
coordinate algebra: they agree on the polynomial matrix-coordinate subalgebra,
and the coordinate algebra is the localization of that subalgebra at the
universal determinant. -/
theorem leftOverlapComposite_eq_rightOverlapComposite
    (x : GeneralLinearCoordinate.Coordinate G.Index R) :
    leftOverlapComposite O π hπ R₀ R M₀ G Chart I h D x =
      rightOverlapComposite O π hπ R₀ R M₀ G Chart I h D x := by
  refine GeneralLinearCoordinate.coordinate_ext_apply G.Index R
    (leftOverlapComposite O π hπ R₀ R M₀ G Chart I h D)
    (rightOverlapComposite O π hπ R₀ R M₀ G Chart I h D) ?_ x
  intro p
  rw [leftOverlapComposite_apply, rightOverlapComposite_apply]
  exact restrictAlgHom_ambientToLeft_eq_ambientToRight_matrixPolynomial_apply
    O π hπ R₀ R M₀ G Chart I h D p

/-- **Reduced-route ambient chart compatibility.** -/
theorem ambientChartCompatibility :
    AmbientChartCompatibility O π hπ R₀ R M₀ G Chart I h D := by
  intro a
  rw [← leftOverlapComposite_apply O π hπ R₀ R M₀ G Chart I h D a,
    ← rightOverlapComposite_apply O π hπ R₀ R M₀ G Chart I h D a]
  exact leftOverlapComposite_eq_rightOverlapComposite
    O π hπ R₀ R M₀ G Chart I h D a

/-- Reduced-route contracted-kernel condition for global ambient effectivity. -/
def AmbientKernelMapCondition : Prop :=
  Ideal.map
      (ambientToRight O π hπ R₀ R M₀ G Chart I h D).toRingHom
      (RingHom.ker
        (ambientToLeft O π hπ R₀ R M₀ G Chart I h D).toRingHom) =
    RingHom.ker
      (D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom

/-- The reduced-route global ambient effectivity input. -/
structure AmbientGlobalEffectivity where
  chartCompatibility : AmbientChartCompatibility O π hπ R₀ R M₀ G Chart I h D
  kernelMapCondition : AmbientKernelMapCondition O π hπ R₀ R M₀ G Chart I h D

/-- The chart-compatibility field of the reduced global effectivity input is
now a theorem, so the contracted kernel condition is the only remaining
mathematical input. -/
def AmbientGlobalEffectivity.ofKernelMapCondition
    (hker : AmbientKernelMapCondition O π hπ R₀ R M₀ G Chart I h D) :
    AmbientGlobalEffectivity O π hπ R₀ R M₀ G Chart I h D where
  chartCompatibility := ambientChartCompatibility O π hπ R₀ R M₀ G Chart I h D
  kernelMapCondition := hker

/-- The image of the right chart ideal already dies in the right chart
coordinate ring: the right chart base is `R / I_right`. -/
theorem rightIdeal_le_ker_ambientToRight :
    Ideal.map (algebraMap R (GeneralLinearCoordinate.Coordinate G.Index R))
        (I.ideal D.right) ≤
      RingHom.ker (ambientToRight O π hπ R₀ R M₀ G Chart I h D).toRingHom := by
  rw [Ideal.map_le_iff_le_comap]
  intro r hr
  simp only [Ideal.mem_comap, RingHom.mem_ker]
  show ambientToRight O π hπ R₀ R M₀ G Chart I h D
      (algebraMap R (GeneralLinearCoordinate.Coordinate G.Index R) r) = 0
  rw [AlgHom.commutes]
  show ((algebraMap (componentBase I.ideal D.right)
      (quotientLocalGroup O π hπ R₀ R M₀ G Chart I h D.right).Coord).comp
      (componentQuotient I.ideal D.right)) r = 0
  rw [RingHom.comp_apply,
    show componentQuotient I.ideal D.right r = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]

/-- **The reduced-route contracted kernel condition is a theorem.**

The overlap chart is the left chart base-changed along `R/I_left → R/(I_left +
I_right)`, so a left coordinate dying on the overlap comes from `I_right`; and
`I_right` already dies on the right chart.  Combined with the proved chart
compatibility this identifies the extension of the left kernel with the kernel
of the right restriction. -/
theorem ambientKernelMapCondition :
    AmbientKernelMapCondition O π hπ R₀ R M₀ G Chart I h D := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h
        (ambientToRight O π hπ R₀ R M₀ G Chart I h D a) = 0
    rw [← ambientChartCompatibility O π hπ R₀ R M₀ G Chart I h D a]
    change ambientToLeft O π hπ R₀ R M₀ G Chart I h D a = 0 at ha
    rw [ha, map_zero]
  · intro c hc
    obtain ⟨a, rfl⟩ := ambientToRight_surjective O π hπ R₀ R M₀ G Chart I h D c
    have hc0 : D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h
        (ambientToRight O π hπ R₀ R M₀ G Chart I h D a) = 0 := hc
    have h0 : D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h
        (ambientToLeft O π hπ R₀ R M₀ G Chart I h D a) = 0 := by
      rw [ambientChartCompatibility O π hπ R₀ R M₀ G Chart I h D a]
      exact hc0
    have hmem : ambientToLeft O π hπ R₀ R M₀ G Chart I h D a ∈
        Ideal.map (quotientLocalScalarMap O π hπ R₀ R M₀ G Chart I h D.left)
          (I.ideal D.right) :=
      AE3RepresentedComponentPiClosure.ker_quotientRestrictLeft_le
        O π hπ R₀ R M₀ G Chart I h D.left D.right h0
    have hmapeq :
        (ambientToLeft O π hπ R₀ R M₀ G Chart I h D).toRingHom.comp
            (algebraMap R (GeneralLinearCoordinate.Coordinate G.Index R)) =
          quotientLocalScalarMap O π hπ R₀ R M₀ G Chart I h D.left := by
      ext r
      exact (ambientToLeft O π hπ R₀ R M₀ G Chart I h D).commutes r
    have hmap :
        Ideal.map (ambientToLeft O π hπ R₀ R M₀ G Chart I h D).toRingHom
            (Ideal.map (algebraMap R (GeneralLinearCoordinate.Coordinate G.Index R))
              (I.ideal D.right)) =
          Ideal.map (quotientLocalScalarMap O π hπ R₀ R M₀ G Chart I h D.left)
            (I.ideal D.right) := by
      rw [Ideal.map_map, hmapeq]
    rw [← hmap] at hmem
    obtain ⟨b, hb, hba⟩ := (Ideal.mem_map_iff_of_surjective
      (ambientToLeft O π hπ R₀ R M₀ G Chart I h D).toRingHom
      (ambientToLeft_surjective O π hπ R₀ R M₀ G Chart I h D)).mp hmem
    have hbR : ambientToRight O π hπ R₀ R M₀ G Chart I h D b = 0 :=
      rightIdeal_le_ker_ambientToRight O π hπ R₀ R M₀ G Chart I h D hb
    have hkerL : a - b ∈ RingHom.ker
        (ambientToLeft O π hπ R₀ R M₀ G Chart I h D).toRingHom := by
      simp only [RingHom.mem_ker, map_sub]
      exact sub_eq_zero.mpr hba.symm
    have hres := Ideal.mem_map_of_mem
      (ambientToRight O π hπ R₀ R M₀ G Chart I h D).toRingHom hkerL
    have hval : (ambientToRight O π hπ R₀ R M₀ G Chart I h D).toRingHom (a - b) =
        ambientToRight O π hπ R₀ R M₀ G Chart I h D a := by
      rw [map_sub]
      change ambientToRight O π hπ R₀ R M₀ G Chart I h D a -
        ambientToRight O π hπ R₀ R M₀ G Chart I h D b = _
      rw [hbR, sub_zero]
    rw [hval] at hres
    exact hres

/-- **The reduced global ambient effectivity input is now unconditional.**

Both of its fields are theorems: chart compatibility on the represented `GL`
coordinate algebra, and the contracted kernel condition. -/
def ambientGlobalEffectivity :
    AmbientGlobalEffectivity O π hπ R₀ R M₀ G Chart I h D where
  chartCompatibility := ambientChartCompatibility O π hπ R₀ R M₀ G Chart I h D
  kernelMapCondition := ambientKernelMapCondition O π hπ R₀ R M₀ G Chart I h D

/-- The reduced global ambient coordinate map into the actual reduced
compatible-coordinate equalizer. -/
noncomputable def ambientCoordinateMap
    (hcompat : ∀ a : GeneralLinearCoordinate.Coordinate G.Index R,
      D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h
          (ambientToLeft O π hπ R₀ R M₀ G Chart I h D a) =
        D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h
          (ambientToRight O π hπ R₀ R M₀ G Chart I h D a)) :
    GeneralLinearCoordinate.Coordinate G.Index R →ₐ[R]
      D.coordinateEqualizer where
  toFun a := ⟨
    (ambientToLeft O π hπ R₀ R M₀ G Chart I h D a,
      ambientToRight O π hπ R₀ R M₀ G Chart I h D a),
    hcompat a⟩
  map_one' := by
    apply Subtype.ext
    apply Prod.ext
    · exact (ambientToLeft O π hπ R₀ R M₀ G Chart I h D).map_one
    · exact (ambientToRight O π hπ R₀ R M₀ G Chart I h D).map_one
  map_mul' x y := by
    apply Subtype.ext
    apply Prod.ext
    · exact (ambientToLeft O π hπ R₀ R M₀ G Chart I h D).map_mul x y
    · exact (ambientToRight O π hπ R₀ R M₀ G Chart I h D).map_mul x y
  map_zero' := by
    apply Subtype.ext
    apply Prod.ext
    · exact (ambientToLeft O π hπ R₀ R M₀ G Chart I h D).map_zero
    · exact (ambientToRight O π hπ R₀ R M₀ G Chart I h D).map_zero
  map_add' x y := by
    apply Subtype.ext
    apply Prod.ext
    · exact (ambientToLeft O π hπ R₀ R M₀ G Chart I h D).map_add x y
    · exact (ambientToRight O π hπ R₀ R M₀ G Chart I h D).map_add x y
  commutes' r := by
    apply Subtype.ext
    apply Prod.ext
    · exact (ambientToLeft O π hπ R₀ R M₀ G Chart I h D).commutes r
    · exact (ambientToRight O π hπ R₀ R M₀ G Chart I h D).commutes r

@[simp]
theorem evaluateLeftData_ambientCoordinateMap
    (hcompat) (a : GeneralLinearCoordinate.Coordinate G.Index R) :
    D.evaluateLeftData O π hπ R₀ R M₀ G Chart I h
        (ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat a) =
      ambientToLeft O π hπ R₀ R M₀ G Chart I h D a :=
  rfl

@[simp]
theorem evaluateRightData_ambientCoordinateMap
    (hcompat) (a : GeneralLinearCoordinate.Coordinate G.Index R) :
    D.evaluateRightData O π hπ R₀ R M₀ G Chart I h
        (ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat a) =
      ambientToRight O π hπ R₀ R M₀ G Chart I h D a :=
  rfl

/-- The two selected component quotient maps are jointly injective on the
global base for the reduced two-chart diagram. -/
theorem componentQuotient_left_right_jointlyInjective {r r' : R}
    (hleft : componentQuotient I.ideal D.left r =
      componentQuotient I.ideal D.left r')
    (hright : componentQuotient I.ideal D.right r =
      componentQuotient I.ideal D.right r') :
    r = r' := by
  have hL : r - r' ∈ I.ideal D.left := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact hleft
  have hR : r - r' ∈ I.ideal D.right := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact hright
  have hsub : r - r' ∈ I.ideal D.left ⊓ I.ideal D.right := ⟨hL, hR⟩
  rw [I.selected_inf_eq_bot D.left D.right D.exhaustive] at hsub
  exact sub_eq_zero.mp hsub

/-- The reduced global ambient equalizer map preserves the identity section.
The proof checks the equality after quotienting `R` to each component base,
then uses the zero-intersection joint injectivity of the two base quotient
maps. -/
theorem ambientCoordinateMap_counit
    [Module.Flat R D.coordinateEqualizer]
    (hcompat) :
    ((descendedAffineGroupOfFlat O π hπ R₀ R M₀ G Chart I h D).counitAlgHom).comp
        (ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat) =
      GeneralLinearCoordinate.counitAlgHom G.Index R := by
  apply AlgHom.ext
  intro a
  apply componentQuotient_left_right_jointlyInjective
    O π hπ R₀ R M₀ G Chart I h D
  ·
      calc
        componentQuotient I.ideal D.left
            (((descendedAffineGroupOfFlat O π hπ R₀ R M₀ G Chart I h D).counitAlgHom)
              (ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat a))
            =
          D.leftGroup.counitAlgHom
            (D.evaluateLeftData O π hπ R₀ R M₀ G Chart I h
              (ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat a)) := by
            simpa using!
              (chartBaseMap_descendedAffineGroupOfFlat_counit
                O π hπ R₀ R M₀ G Chart I h D
                (ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat a)
                QuotientIndexedTwoChartDiagram.Side.left)
        _ = D.leftGroup.counitAlgHom
            (ambientToLeft O π hπ R₀ R M₀ G Chart I h D a) := by
            rw [evaluateLeftData_ambientCoordinateMap]
        _ = componentQuotient I.ideal D.left
            (GeneralLinearCoordinate.counitAlgHom G.Index R a) := by
            have hleft := congrArg (fun f => f a)
              (ambientToLeft_counit O π hπ R₀ R M₀ G Chart I h D)
            simpa [AlgHom.comp_apply, componentQuotientAlgHom_apply] using! hleft
  ·
      calc
        componentQuotient I.ideal D.right
            (((descendedAffineGroupOfFlat O π hπ R₀ R M₀ G Chart I h D).counitAlgHom)
              (ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat a))
            =
          D.rightGroup.counitAlgHom
            (D.evaluateRightData O π hπ R₀ R M₀ G Chart I h
              (ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat a)) := by
            simpa using!
              (chartBaseMap_descendedAffineGroupOfFlat_counit
                O π hπ R₀ R M₀ G Chart I h D
                (ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat a)
                QuotientIndexedTwoChartDiagram.Side.right)
        _ = D.rightGroup.counitAlgHom
            (ambientToRight O π hπ R₀ R M₀ G Chart I h D a) := by
            rw [evaluateRightData_ambientCoordinateMap]
        _ = componentQuotient I.ideal D.right
            (GeneralLinearCoordinate.counitAlgHom G.Index R a) := by
            have hright := congrArg (fun f => f a)
              (ambientToRight_counit O π hπ R₀ R M₀ G Chart I h D)
            simpa [AlgHom.comp_apply, componentQuotientAlgHom_apply] using! hright

/-- Tensor evaluation of two elements coming from the reduced ambient
coordinate map is the native tensor of their component ambient images. -/
theorem tensorEvaluation_ambientCoordinateMap_tmul
    (hcompat) (s : QuotientIndexedTwoChartDiagram.Side)
    (a b : GeneralLinearCoordinate.Coordinate G.Index R) :
    CrossBaseTensorDescent.tensorEvaluation
        (chartBase O π hπ R₀ R M₀ G Chart I h D)
        (chartCoord O π hπ R₀ R M₀ G Chart I h D)
        D.coordinateEqualizer
        (chartBaseMap O π hπ R₀ R M₀ G Chart I h D)
        (chartEvaluation O π hπ R₀ R M₀ G Chart I h D)
        s
        ((ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat a) ⊗ₜ[R]
          (ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat b)) =
      match s with
      | QuotientIndexedTwoChartDiagram.Side.left =>
          ambientToLeft O π hπ R₀ R M₀ G Chart I h D a
            ⊗ₜ[chartBase O π hπ R₀ R M₀ G Chart I h D
              QuotientIndexedTwoChartDiagram.Side.left]
          ambientToLeft O π hπ R₀ R M₀ G Chart I h D b
      | QuotientIndexedTwoChartDiagram.Side.right =>
          ambientToRight O π hπ R₀ R M₀ G Chart I h D a
            ⊗ₜ[chartBase O π hπ R₀ R M₀ G Chart I h D
              QuotientIndexedTwoChartDiagram.Side.right]
          ambientToRight O π hπ R₀ R M₀ G Chart I h D b := by
  cases s <;>
    rw [CrossBaseTensorDescent.tensorEvaluation_tmul] <;>
    rfl

set_option maxHeartbeats 900000 in
/-- Entrywise comultiplication compatibility after evaluating the reduced
ambient coordinate map on a native chart.  This is the component calculation
behind the global bialgebra comultiplication equation. -/
theorem tensorEvaluation_ambientCoordinateMap_comul_entry
    (hcompat) (s : QuotientIndexedTwoChartDiagram.Side)
    (i j : G.Index) :
    CrossBaseTensorDescent.tensorEvaluation
        (chartBase O π hπ R₀ R M₀ G Chart I h D)
        (chartCoord O π hπ R₀ R M₀ G Chart I h D)
        D.coordinateEqualizer
        (chartBaseMap O π hπ R₀ R M₀ G Chart I h D)
        (chartEvaluation O π hπ R₀ R M₀ G Chart I h D)
        s
        ((Algebra.TensorProduct.map
          (ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat)
          (ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat))
          (GeneralLinearCoordinate.comulAlgHom G.Index R
            (GeneralLinearCoordinate.entry G.Index R i j))) =
      chartComul O π hπ R₀ R M₀ G Chart I h D s
        (match s with
        | QuotientIndexedTwoChartDiagram.Side.left =>
            ambientToLeft O π hπ R₀ R M₀ G Chart I h D
              (GeneralLinearCoordinate.entry G.Index R i j)
        | QuotientIndexedTwoChartDiagram.Side.right =>
            ambientToRight O π hπ R₀ R M₀ G Chart I h D
              (GeneralLinearCoordinate.entry G.Index R i j)) := by
  cases s with
  | left =>
      rw [GeneralLinearCoordinate.comulAlgHom_entry]
      simp only [map_sum, Algebra.TensorProduct.map_tmul]
      simp_rw [tensorEvaluation_ambientCoordinateMap_tmul]
      change (∑ r,
          ((AE3RepresentedComponentPiClosure.closedSubgroup
            O π hπ R₀ R M₀ G Chart I D.left (h D.left)).ideal.mkAlgHom
              (GeneralLinearCoordinate.coordinateMap G.Index R
                (componentBase I.ideal D.left)
                (GeneralLinearCoordinate.entry G.Index R i r))) ⊗ₜ[
                  chartBase O π hπ R₀ R M₀ G Chart I h D
                    QuotientIndexedTwoChartDiagram.Side.left]
          ((AE3RepresentedComponentPiClosure.closedSubgroup
            O π hπ R₀ R M₀ G Chart I D.left (h D.left)).ideal.mkAlgHom
              (GeneralLinearCoordinate.coordinateMap G.Index R
                (componentBase I.ideal D.left)
                (GeneralLinearCoordinate.entry G.Index R r j)))) =
        chartComul O π hπ R₀ R M₀ G Chart I h D
          QuotientIndexedTwoChartDiagram.Side.left
          ((AE3RepresentedComponentPiClosure.closedSubgroup
            O π hπ R₀ R M₀ G Chart I D.left (h D.left)).ideal.mkAlgHom
              (GeneralLinearCoordinate.coordinateMap G.Index R
                (componentBase I.ideal D.left)
                (GeneralLinearCoordinate.entry G.Index R i j)))
      simp_rw [GeneralLinearCoordinate.coordinateMap_entry]
      change (∑ r,
          ((AE3RepresentedComponentPiClosure.closedSubgroup
            O π hπ R₀ R M₀ G Chart I D.left (h D.left)).ideal.mkAlgHom
              (GeneralLinearCoordinate.entry G.Index (componentBase I.ideal D.left) i r)) ⊗ₜ[
                componentBase I.ideal D.left]
          ((AE3RepresentedComponentPiClosure.closedSubgroup
            O π hπ R₀ R M₀ G Chart I D.left (h D.left)).ideal.mkAlgHom
              (GeneralLinearCoordinate.entry G.Index (componentBase I.ideal D.left) r j))) = _
      let K := (AE3RepresentedComponentPiClosure.closedSubgroup
        O π hπ R₀ R M₀ G Chart I D.left (h D.left)).ideal
      have hK := HopfIdeal.comul_mk K
        (GeneralLinearCoordinate.entry G.Index (componentBase I.ideal D.left) i j)
      change Coalgebra.comul (R := componentBase I.ideal D.left)
          (K.mkAlgHom
            (GeneralLinearCoordinate.entry G.Index (componentBase I.ideal D.left) i j)) =
        TensorProduct.map K.mkLin K.mkLin
          (GeneralLinearCoordinate.comulAlgHom G.Index (componentBase I.ideal D.left)
            (GeneralLinearCoordinate.entry G.Index (componentBase I.ideal D.left) i j)) at hK
      rw [GeneralLinearCoordinate.comulAlgHom_entry] at hK
      -- Mathlib v4.31: `simp` no longer pushes the quotient maps through the sum.
      rw [map_sum] at hK
      simp only [TensorProduct.map_tmul] at hK
      exact hK.symm
  | right =>
      rw [GeneralLinearCoordinate.comulAlgHom_entry]
      simp only [map_sum, Algebra.TensorProduct.map_tmul]
      simp_rw [tensorEvaluation_ambientCoordinateMap_tmul]
      change (∑ r,
          ((AE3RepresentedComponentPiClosure.closedSubgroup
            O π hπ R₀ R M₀ G Chart I D.right (h D.right)).ideal.mkAlgHom
              (GeneralLinearCoordinate.coordinateMap G.Index R
                (componentBase I.ideal D.right)
                (GeneralLinearCoordinate.entry G.Index R i r))) ⊗ₜ[
                  chartBase O π hπ R₀ R M₀ G Chart I h D
                    QuotientIndexedTwoChartDiagram.Side.right]
          ((AE3RepresentedComponentPiClosure.closedSubgroup
            O π hπ R₀ R M₀ G Chart I D.right (h D.right)).ideal.mkAlgHom
              (GeneralLinearCoordinate.coordinateMap G.Index R
                (componentBase I.ideal D.right)
                (GeneralLinearCoordinate.entry G.Index R r j)))) =
        chartComul O π hπ R₀ R M₀ G Chart I h D
          QuotientIndexedTwoChartDiagram.Side.right
          ((AE3RepresentedComponentPiClosure.closedSubgroup
            O π hπ R₀ R M₀ G Chart I D.right (h D.right)).ideal.mkAlgHom
              (GeneralLinearCoordinate.coordinateMap G.Index R
                (componentBase I.ideal D.right)
                (GeneralLinearCoordinate.entry G.Index R i j)))
      simp_rw [GeneralLinearCoordinate.coordinateMap_entry]
      change (∑ r,
          ((AE3RepresentedComponentPiClosure.closedSubgroup
            O π hπ R₀ R M₀ G Chart I D.right (h D.right)).ideal.mkAlgHom
              (GeneralLinearCoordinate.entry G.Index (componentBase I.ideal D.right) i r)) ⊗ₜ[
                componentBase I.ideal D.right]
          ((AE3RepresentedComponentPiClosure.closedSubgroup
            O π hπ R₀ R M₀ G Chart I D.right (h D.right)).ideal.mkAlgHom
              (GeneralLinearCoordinate.entry G.Index (componentBase I.ideal D.right) r j))) = _
      let K := (AE3RepresentedComponentPiClosure.closedSubgroup
        O π hπ R₀ R M₀ G Chart I D.right (h D.right)).ideal
      have hK := HopfIdeal.comul_mk K
        (GeneralLinearCoordinate.entry G.Index (componentBase I.ideal D.right) i j)
      change Coalgebra.comul (R := componentBase I.ideal D.right)
          (K.mkAlgHom
            (GeneralLinearCoordinate.entry G.Index (componentBase I.ideal D.right) i j)) =
        TensorProduct.map K.mkLin K.mkLin
          (GeneralLinearCoordinate.comulAlgHom G.Index (componentBase I.ideal D.right)
            (GeneralLinearCoordinate.entry G.Index (componentBase I.ideal D.right) i j)) at hK
      rw [GeneralLinearCoordinate.comulAlgHom_entry] at hK
      -- Mathlib v4.31: `simp` no longer pushes the quotient maps through the sum.
      rw [map_sum] at hK
      simp only [TensorProduct.map_tmul] at hK
      exact hK.symm

/-- Flatness of the reduced coordinate equalizer and the already proved native
chart comparison bijectivity make tensor evaluation jointly injective for the
reduced global tensor square. -/
theorem tensorEvaluationsJointlyInjective_of_flat
    [Module.Flat R D.coordinateEqualizer] :
    CrossBaseTensorDescent.TensorEvaluationsJointlyInjective
      (chartBase O π hπ R₀ R M₀ G Chart I h D)
      (chartCoord O π hπ R₀ R M₀ G Chart I h D)
      D.coordinateEqualizer
      (chartBaseMap O π hπ R₀ R M₀ G Chart I h D)
      (chartEvaluation O π hπ R₀ R M₀ G Chart I h D) := by
  obtain ⟨hleftCoord, hrightCoord⟩ :=
    D.nativeCoordinateComparisons_bijective O π hπ R₀ R M₀ G Chart I h
  exact
    CrossBaseTensorDescent.tensorEvaluationsJointlyInjective_of_twoIdeal_flat
      (chartBase O π hπ R₀ R M₀ G Chart I h D)
      (chartCoord O π hπ R₀ R M₀ G Chart I h D)
      D.coordinateEqualizer
      (chartBaseMap O π hπ R₀ R M₀ G Chart I h D)
      (chartEvaluation O π hπ R₀ R M₀ G Chart I h D)
      (I.ideal D.left) (I.ideal D.right)
      (I.selected_inf_eq_bot D.left D.right D.exhaustive)
      QuotientIndexedTwoChartDiagram.Side.left
      QuotientIndexedTwoChartDiagram.Side.right
      (nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D
        QuotientIndexedTwoChartDiagram.Side.left).toAddMonoidHom
      (nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D
        QuotientIndexedTwoChartDiagram.Side.right).toAddMonoidHom
      (nativeTensorComparison_injective_of_coordinate_bijective
        O π hπ R₀ R M₀ G Chart I h D
        QuotientIndexedTwoChartDiagram.Side.left hleftCoord)
      (nativeTensorComparison_injective_of_coordinate_bijective
        O π hπ R₀ R M₀ G Chart I h D
        QuotientIndexedTwoChartDiagram.Side.right hrightCoord)
      (fun z => (nativeTensorComparison_one_tmul
        O π hπ R₀ R M₀ G Chart I h D
        QuotientIndexedTwoChartDiagram.Side.left z).symm)
      (fun z => (nativeTensorComparison_one_tmul
        O π hπ R₀ R M₀ G Chart I h D
        QuotientIndexedTwoChartDiagram.Side.right z).symm)

/-- The reduced global ambient coordinate map preserves comultiplication.  The
proof is entrywise on the represented general linear coordinate algebra, and
then uses flat tensor-evaluation joint injectivity to descend the two native
chart calculations to the global tensor square. -/
theorem ambientCoordinateMap_comul
    [Module.Flat R D.coordinateEqualizer]
    (hcompat) :
    (Algebra.TensorProduct.map
        (ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat)
        (ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat)).comp
        (GeneralLinearCoordinate.comulAlgHom G.Index R) =
      ((descendedAffineGroupOfFlat O π hπ R₀ R M₀ G Chart I h D).comulAlgHom).comp
        (ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat) := by
  apply GeneralLinearCoordinate.algHom_ext_entry G.Index R
  intro i j
  apply tensorEvaluationsJointlyInjective_of_flat
    O π hπ R₀ R M₀ G Chart I h D
  intro s
  calc
    CrossBaseTensorDescent.tensorEvaluation
        (chartBase O π hπ R₀ R M₀ G Chart I h D)
        (chartCoord O π hπ R₀ R M₀ G Chart I h D)
        D.coordinateEqualizer
        (chartBaseMap O π hπ R₀ R M₀ G Chart I h D)
        (chartEvaluation O π hπ R₀ R M₀ G Chart I h D)
        s
        (((Algebra.TensorProduct.map
          (ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat)
          (ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat)).comp
          (GeneralLinearCoordinate.comulAlgHom G.Index R))
          (GeneralLinearCoordinate.entry G.Index R i j))
        =
      chartComul O π hπ R₀ R M₀ G Chart I h D s
        (match s with
        | QuotientIndexedTwoChartDiagram.Side.left =>
            ambientToLeft O π hπ R₀ R M₀ G Chart I h D
              (GeneralLinearCoordinate.entry G.Index R i j)
        | QuotientIndexedTwoChartDiagram.Side.right =>
            ambientToRight O π hπ R₀ R M₀ G Chart I h D
              (GeneralLinearCoordinate.entry G.Index R i j)) := by
          -- Mathlib v4.31: both sides agree definitionally; `simp` now overshoots.
          first
            | exact tensorEvaluation_ambientCoordinateMap_comul_entry
                O π hπ R₀ R M₀ G Chart I h D hcompat s i j
            | simpa only [AlgHom.comp_apply] using!
                tensorEvaluation_ambientCoordinateMap_comul_entry
                  O π hπ R₀ R M₀ G Chart I h D hcompat s i j
    _ =
      chartComul O π hπ R₀ R M₀ G Chart I h D s
        (chartEvaluation O π hπ R₀ R M₀ G Chart I h D s
          (ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat
            (GeneralLinearCoordinate.entry G.Index R i j))) := by
          cases s <;> rfl
    _ =
      CrossBaseTensorDescent.tensorEvaluation
        (chartBase O π hπ R₀ R M₀ G Chart I h D)
        (chartCoord O π hπ R₀ R M₀ G Chart I h D)
        D.coordinateEqualizer
        (chartBaseMap O π hπ R₀ R M₀ G Chart I h D)
        (chartEvaluation O π hπ R₀ R M₀ G Chart I h D)
        s
        ((((descendedAffineGroupOfFlat O π hπ R₀ R M₀ G Chart I h D).comulAlgHom).comp
          (ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat))
          (GeneralLinearCoordinate.entry G.Index R i j)) := by
          simpa [AlgHom.comp_apply] using!
            (tensorEvaluation_descendedAffineGroupOfFlat_comul
              O π hπ R₀ R M₀ G Chart I h D
              (ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat
                (GeneralLinearCoordinate.entry G.Index R i j)) s).symm

/-- The reduced global ambient coordinate map as an actual bialgebra homomorphism
from the represented integral `GL` to the descended affine group. -/
noncomputable def ambientCoordinateBialgHom
    [Module.Flat R D.coordinateEqualizer]
    (hcompat : AmbientChartCompatibility O π hπ R₀ R M₀ G Chart I h D) :
    (globalIntegralAmbient O π R₀ R M₀ G).Coord →ₐc[R]
      (descendedAffineGroupOfFlat O π hπ R₀ R M₀ G Chart I h D).Coord :=
  BialgHom.ofAlgHom
    (ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat)
    (ambientCoordinateMap_counit O π hπ R₀ R M₀ G Chart I h D hcompat)
    (ambientCoordinateMap_comul O π hπ R₀ R M₀ G Chart I h D hcompat)

theorem ker_ambientCoordinateMap
    (hcompat)
    : RingHom.ker
        (ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat).toRingHom =
      RingHom.ker
        (ambientToLeft O π hπ R₀ R M₀ G Chart I h D).toRingHom ⊓
      RingHom.ker
        (ambientToRight O π hπ R₀ R M₀ G Chart I h D).toRingHom := by
  ext a
  constructor
  · intro ha
    change ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat a = 0 at ha
    constructor
    · change ambientToLeft O π hπ R₀ R M₀ G Chart I h D a = 0
      have hp := congrArg (fun x : D.coordinateEqualizer => x.1.1) ha
      simpa using! hp
    · change ambientToRight O π hπ R₀ R M₀ G Chart I h D a = 0
      have hp := congrArg (fun x : D.coordinateEqualizer => x.1.2) ha
      simpa using! hp
  · intro ha
    rcases ha with ⟨haLeft, haRight⟩
    change ambientToLeft O π hπ R₀ R M₀ G Chart I h D a = 0 at haLeft
    change ambientToRight O π hπ R₀ R M₀ G Chart I h D a = 0 at haRight
    apply Subtype.ext
    apply Prod.ext
    · exact haLeft
    · exact haRight

theorem ambientCoordinateMap_surjective_of_kernel_lifting
    (hcompat)
    (hkerLift : ∀ c : D.rightGroup.Coord,
      D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h c = 0 →
      ∃ a : GeneralLinearCoordinate.Coordinate G.Index R,
        ambientToLeft O π hπ R₀ R M₀ G Chart I h D a = 0 ∧
        ambientToRight O π hπ R₀ R M₀ G Chart I h D a = c) :
    Function.Surjective
      (ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat) := by
  intro x
  obtain ⟨a₀, ha₀⟩ := ambientToLeft_surjective O π hπ R₀ R M₀ G Chart I h D x.1.1
  let c := x.1.2 - ambientToRight O π hπ R₀ R M₀ G Chart I h D a₀
  have hc : D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h c = 0 := by
    rw [map_sub, ← hcompat a₀, ha₀]
    exact sub_eq_zero.mpr x.2.symm
  obtain ⟨a₁, ha₁l, ha₁r⟩ := hkerLift c hc
  refine ⟨a₀ + a₁, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change ambientToLeft O π hπ R₀ R M₀ G Chart I h D (a₀ + a₁) = x.1.1
    rw [map_add, ha₀, ha₁l, add_zero]
  · change ambientToRight O π hπ R₀ R M₀ G Chart I h D (a₀ + a₁) = x.1.2
    rw [map_add, ha₁r]
    change ambientToRight O π hπ R₀ R M₀ G Chart I h D a₀ +
      (x.1.2 - ambientToRight O π hπ R₀ R M₀ G Chart I h D a₀) = x.1.2
    abel

theorem ambientCoordinateMap_surjective_of_kernel_map_eq
    (hcompat)
    (hkerMap :
      Ideal.map
          (ambientToRight O π hπ R₀ R M₀ G Chart I h D).toRingHom
          (RingHom.ker
            (ambientToLeft O π hπ R₀ R M₀ G Chart I h D).toRingHom) =
        RingHom.ker
          (D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom) :
    Function.Surjective
      (ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat) := by
  apply ambientCoordinateMap_surjective_of_kernel_lifting
    O π hπ R₀ R M₀ G Chart I h D hcompat
  intro c hc
  have hcmem : c ∈ RingHom.ker
      (D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom := hc
  rw [← hkerMap] at hcmem
  obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective
    (ambientToRight O π hπ R₀ R M₀ G Chart I h D).toRingHom
    (ambientToRight_surjective O π hπ R₀ R M₀ G Chart I h D)).mp hcmem
  exact ⟨a, ha, rfl⟩

theorem ambientCoordinateMap_surjective_iff_kernel_map_eq
    (hcompat) :
    Function.Surjective
        (ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D hcompat) ↔
      Ideal.map
          (ambientToRight O π hπ R₀ R M₀ G Chart I h D).toRingHom
          (RingHom.ker
            (ambientToLeft O π hπ R₀ R M₀ G Chart I h D).toRingHom) =
        RingHom.ker
          (D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom := by
  constructor
  · intro hsurj
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h
          (ambientToRight O π hπ R₀ R M₀ G Chart I h D a) = 0
      rw [← hcompat a]
      change ambientToLeft O π hπ R₀ R M₀ G Chart I h D a = 0 at ha
      rw [ha, map_zero]
    · intro c hc
      change D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h c = 0 at hc
      have hcompatZero :
        D.restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h 0 =
          D.restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h c := by
        rw [map_zero, hc]
      let x : D.coordinateEqualizer := ⟨(0, c), hcompatZero⟩
      obtain ⟨a, ha⟩ := hsurj x
      have haLeft : ambientToLeft O π hπ R₀ R M₀ G Chart I h D a = 0 := by
        have hp := congrArg (fun y : D.coordinateEqualizer => y.1.1) ha
        simpa [x] using! hp
      have haRight : ambientToRight O π hπ R₀ R M₀ G Chart I h D a = c := by
        have hp := congrArg (fun y : D.coordinateEqualizer => y.1.2) ha
        simpa [x] using! hp
      rw [← haRight]
      exact Ideal.mem_map_of_mem _ haLeft
  · exact ambientCoordinateMap_surjective_of_kernel_map_eq
      O π hπ R₀ R M₀ G Chart I h D hcompat

/-- The bundled reduced global-effectivity input produces the surjective
ambient coordinate map into the reduced compatible-coordinate equalizer. -/
theorem AmbientGlobalEffectivity.coordinateMap_surjective
    (E : AmbientGlobalEffectivity O π hπ R₀ R M₀ G Chart I h D) :
    Function.Surjective
      (ambientCoordinateMap O π hπ R₀ R M₀ G Chart I h D E.chartCompatibility) :=
  ambientCoordinateMap_surjective_of_kernel_map_eq
    O π hπ R₀ R M₀ G Chart I h D E.chartCompatibility E.kernelMapCondition

/-- Reduced global effectivity makes the ambient bialgebra map surjective. -/
theorem AmbientGlobalEffectivity.ambientCoordinateBialgHom_surjective
    [Module.Flat R D.coordinateEqualizer]
    (E : AmbientGlobalEffectivity O π hπ R₀ R M₀ G Chart I h D) :
    Function.Surjective
      (ambientCoordinateBialgHom O π hπ R₀ R M₀ G Chart I h D
        E.chartCompatibility) :=
  E.coordinateMap_surjective O π hπ R₀ R M₀ G Chart I h D

end AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram

end VasiuICM
