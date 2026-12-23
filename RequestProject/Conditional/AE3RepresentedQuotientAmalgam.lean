import RequestProject.Conditional.AE3RepresentedOverlapRecovery
import RequestProject.Conditional.AE3TwoComponentBaseEffectivity
import RequestProject.Conditional.AE3RepresentedComponentRootClosure

/-!
# Quotient-indexed represented amalgamation for corrected AE.3

The historical `AE3RepresentedAmalgamPilot` puts every local group over one
common base ring.  That interface cannot receive the component closures of
Vasiu §4.3.6(3): the closure on chart `i` is over `R / I_i`, while its overlap
with chart `j` is over `R / (I_i + I_j)`.

This file records the honest two-chart coordinate diagram.  Its local and
overlap groups are the already constructed represented groups over those
actual quotient bases, and its restriction maps are derived from closed-
subgroup base change and transport into the canonical represented overlap
ambient.  The compatible-coordinate algebra is therefore a construction, not
a supplied global lift.

`TwoIdealQuotientEqualizer.baseEquivCompatible` proves the corresponding base
ring equalizer when `I_i \cap I_j = 0`.  What it does *not* prove is that tensor
products preserve the coordinate equalizer.  That tensor/equalizer exactness,
together with finite type of the equalizer, is the remaining standard affine
descent boundary before the coordinate algebra can be promoted to a global
finite-type Hopf algebra.
-/

namespace VasiuICM

universe u

open scoped TensorProduct PiLocalizationBase
open PiLocalizationBase PiLocalizedAE3Group QuotientBaseGeometry
  ComponentAE3Groups OverlapAE3Groups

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

private noncomputable abbrev components :=
  toComponentClosureData O π hπ R₀ R M₀ G Chart I h

private noncomputable abbrev overlapAmbient (i j : Chart) :=
  commonAmbientData O π hπ R₀ R M₀ G Chart I h i j

/-- The actual represented local group on chart `i`, over `R / I_i`. -/
noncomputable abbrev quotientLocalGroup (i : Chart) :=
  ((components O π hπ R₀ R M₀ G Chart I h).HLocal i).toAffineGroup

/-- The chosen common represented overlap group, over `R / (I_i + I_j)`.
Full big-cell evidence identifies the right pullback with this left one. -/
noncomputable abbrev quotientOverlapGroup (i j : Chart) :=
  (LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData
    (components O π hπ R₀ R M₀ G Chart I h)
    (overlapAmbient O π hπ R₀ R M₀ G Chart I h i j)).toAffineGroup

/-- The full represented overlap equality, kept opaque so transports through
the large constructed closure terms do not repeatedly unfold the big-cell
proof.  This is derived from `FullBigCellEvidence`, not caller-supplied. -/
theorem representedFullOverlapEquality (i j : Chart)
    (E : FullBigCellEvidence O π hπ R₀ R M₀ G Chart I h i j) :
    LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData
        (components O π hπ R₀ R M₀ G Chart I h)
        (overlapAmbient O π hπ R₀ R M₀ G Chart I h i j) =
      RightOverlapGroup O π R₀ R M₀ Chart I G.toSourceData
        (components O π hπ R₀ R M₀ G Chart I h)
        (overlapAmbient O π hπ R₀ R M₀ G Chart I h i j) :=
  fullGroups_equal O π hπ R₀ R M₀ G Chart I h E

/-- The same full represented overlap equality, but obtained in the source
order: first a reduced SGA 3 big-cell comparison, then the named
nilpotent-thickening theorem over the actual overlap nilradical. -/
theorem representedFullOverlapEquality_ofReduced (i j : Chart)
    (reduced : ReducedBigCellEvidence O π hπ R₀ R M₀ G Chart I h i j)
    (thickening :
      NilpotentThickeningRecoveryTheorem O π R₀ R M₀ Chart I
        G.toSourceData
        (components O π hπ R₀ R M₀ G Chart I h)
        (overlapAmbient O π hπ R₀ R M₀ G Chart I h i j)) :
    LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData
        (components O π hπ R₀ R M₀ G Chart I h)
        (overlapAmbient O π hπ R₀ R M₀ G Chart I h i j) =
      RightOverlapGroup O π R₀ R M₀ Chart I G.toSourceData
        (components O π hπ R₀ R M₀ G Chart I h)
        (overlapAmbient O π hπ R₀ R M₀ G Chart I h i j) :=
  fullOverlapEquality O π R₀ R M₀ Chart I G.toSourceData
    (components O π hπ R₀ R M₀ G Chart I h)
    (overlapAmbient O π hπ R₀ R M₀ G Chart I h i j)
    (toReducedEqualityData O π hπ R₀ R M₀ G Chart I h reduced)
    thickening

/-- The canonical `R`-scalar map on one local coordinate algebra, obtained by
the chart quotient followed by its native coordinate-algebra structure. -/
noncomputable def quotientLocalScalarMap (i : Chart) :
    R →+* (quotientLocalGroup O π hπ R₀ R M₀ G Chart I h i).Coord :=
  (algebraMap (componentBase I.ideal i)
    (quotientLocalGroup O π hπ R₀ R M₀ G Chart I h i).Coord).comp
      (componentQuotient I.ideal i)

/-- The canonical `R`-scalar map on the overlap coordinate algebra. -/
noncomputable def quotientOverlapScalarMap (i j : Chart) :
    R →+* (quotientOverlapGroup O π hπ R₀ R M₀ G Chart I h i j).Coord :=
  (algebraMap (OverlapRing R Chart I i j)
    (quotientOverlapGroup O π hπ R₀ R M₀ G Chart I h i j).Coord).comp
      (Ideal.Quotient.mk (overlapIdeal I.ideal i j))

/-- The canonical coordinate restriction from the left chart to the overlap,
packaged over the actual component-to-overlap base map. -/
noncomputable def quotientRestrictLeftData (i j : Chart) :
    ScalarExtensionAlgHom
      (componentBase I.ideal i) (OverlapRing R Chart I i j)
      (quotientLocalGroup O π hπ R₀ R M₀ G Chart I h i).Coord
      (quotientOverlapGroup O π hπ R₀ R M₀ G Chart I h i j).Coord
      (componentToOverlapLeft I.ideal i j).toRingHom := by
  let D := components O π hπ R₀ R M₀ G Chart I h
  let A := overlapAmbient O π hπ R₀ R M₀ G Chart I h i j
  letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I i j
  let e := AffineGroupHopf.ClosedSubgroup.transportQuotientEquiv
    A.leftEquiv
    (LeftPulledGroup O π R₀ R M₀ Chart I G.toSourceData D i j)
  exact AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionHom
    (D.HLocal i) (OverlapRing R Chart I i j) e

/-- The underlying left coordinate-ring homomorphism. -/
noncomputable def quotientRestrictLeft (i j : Chart) :
    (quotientLocalGroup O π hπ R₀ R M₀ G Chart I h i).Coord →+*
      (quotientOverlapGroup O π hπ R₀ R M₀ G Chart I h i j).Coord :=
  (quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h i j).toRingHom

/-- The constructed left restriction is surjective: it is quotient base
change along the surjective component-to-overlap scalar map. -/
theorem quotientRestrictLeft_surjective (i j : Chart) :
    Function.Surjective
      (quotientRestrictLeft O π hπ R₀ R M₀ G Chart I h i j) := by
  let D := components O π hπ R₀ R M₀ G Chart I h
  let A := overlapAmbient O π hπ R₀ R M₀ G Chart I h i j
  letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I i j
  let e := AffineGroupHopf.ClosedSubgroup.transportQuotientEquiv
    A.leftEquiv
    (LeftPulledGroup O π R₀ R M₀ Chart I G.toSourceData D i j)
  exact AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionHom_surjective
    (D.HLocal i) (OverlapRing R Chart I i j) e
    (componentToOverlapLeft_surjective I.ideal i j)

/-- **The left restriction to the overlap kills exactly the other chart's
ideal.**  The overlap chart is the left chart base-changed along the surjective
map `R/I_i → R/(I_i+I_j)`, whose kernel is the image of `I_j`; hence a left
coordinate dying on the overlap already lies in the ideal generated by the
image of `I_j`. -/
theorem ker_quotientRestrictLeft_le (i j : Chart) :
    RingHom.ker (quotientRestrictLeft O π hπ R₀ R M₀ G Chart I h i j) ≤
      Ideal.map (quotientLocalScalarMap O π hπ R₀ R M₀ G Chart I h i)
        (I.ideal j) := by
  let D := components O π hπ R₀ R M₀ G Chart I h
  let A := overlapAmbient O π hπ R₀ R M₀ G Chart I h i j
  letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I i j
  let e := AffineGroupHopf.ClosedSubgroup.transportQuotientEquiv
    A.leftEquiv
    (LeftPulledGroup O π R₀ R M₀ Chart I G.toSourceData D i j)
  have hle := AffineGroupHopf.ClosedSubgroup.ker_quotientScalarExtensionHom_le
    (D.HLocal i) (OverlapRing R Chart I i j) e
    (componentToOverlapLeft_surjective I.ideal i j)
  have hker :
      RingHom.ker (algebraMap (componentBase I.ideal i)
          (OverlapRing R Chart I i j)) =
        Ideal.map (componentQuotient I.ideal i) (I.ideal j) :=
    ker_componentToOverlapLeft I.ideal i j
  rw [hker, Ideal.map_map] at hle
  exact hle



/-- The canonical coordinate restriction from the right chart to the chosen
left overlap group, from an explicitly proved equality of the two constructed
closed subgroup pullbacks. -/
noncomputable def quotientRestrictRightDataOfEquality (i j : Chart)
    (heq :
      LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData
          (components O π hπ R₀ R M₀ G Chart I h)
          (overlapAmbient O π hπ R₀ R M₀ G Chart I h i j) =
        RightOverlapGroup O π R₀ R M₀ Chart I G.toSourceData
          (components O π hπ R₀ R M₀ G Chart I h)
          (overlapAmbient O π hπ R₀ R M₀ G Chart I h i j)) :
    ScalarExtensionAlgHom
      (componentBase I.ideal j) (OverlapRing R Chart I i j)
      (quotientLocalGroup O π hπ R₀ R M₀ G Chart I h j).Coord
      (quotientOverlapGroup O π hπ R₀ R M₀ G Chart I h i j).Coord
      (componentToOverlapRight I.ideal i j).toRingHom := by
  let D := components O π hπ R₀ R M₀ G Chart I h
  let A := overlapAmbient O π hπ R₀ R M₀ G Chart I h i j
  letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I i j
  let e := AffineGroupHopf.ClosedSubgroup.transportQuotientEquiv
    A.rightEquiv
    (RightPulledGroup O π R₀ R M₀ Chart I G.toSourceData D i j)
  let cast :
      (RightOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A).toAffineGroup.Coord
        ≃ₐ[OverlapRing R Chart I i j]
      (LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A).toAffineGroup.Coord :=
    AlgEquiv.cast (A := fun K : A.Ambient.ClosedSubgroup => K.toAffineGroup.Coord)
      heq.symm
  exact AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionHom
    (D.HLocal j) (OverlapRing R Chart I i j) (e.trans cast)

/-- The canonical coordinate restriction from the right chart to the chosen
left overlap group.  The full-overlap theorem supplies only the final equality
of the two already constructed closed subgroups; no overlap group is chosen. -/
noncomputable def quotientRestrictRightData (i j : Chart)
    (E : FullBigCellEvidence O π hπ R₀ R M₀ G Chart I h i j) :
    ScalarExtensionAlgHom
      (componentBase I.ideal j) (OverlapRing R Chart I i j)
      (quotientLocalGroup O π hπ R₀ R M₀ G Chart I h j).Coord
      (quotientOverlapGroup O π hπ R₀ R M₀ G Chart I h i j).Coord
      (componentToOverlapRight I.ideal i j).toRingHom :=
  quotientRestrictRightDataOfEquality O π hπ R₀ R M₀ G Chart I h i j
    (representedFullOverlapEquality O π hπ R₀ R M₀ G Chart I h i j E)

/-- The right restriction constructed from the source-ordered reduced
big-cell comparison plus nilpotent-thickening recovery. -/
noncomputable def quotientRestrictRightDataOfReduced (i j : Chart)
    (reduced : ReducedBigCellEvidence O π hπ R₀ R M₀ G Chart I h i j)
    (thickening :
      NilpotentThickeningRecoveryTheorem O π R₀ R M₀ Chart I
        G.toSourceData
        (components O π hπ R₀ R M₀ G Chart I h)
        (overlapAmbient O π hπ R₀ R M₀ G Chart I h i j)) :
    ScalarExtensionAlgHom
      (componentBase I.ideal j) (OverlapRing R Chart I i j)
      (quotientLocalGroup O π hπ R₀ R M₀ G Chart I h j).Coord
      (quotientOverlapGroup O π hπ R₀ R M₀ G Chart I h i j).Coord
      (componentToOverlapRight I.ideal i j).toRingHom :=
  quotientRestrictRightDataOfEquality O π hπ R₀ R M₀ G Chart I h i j
    (representedFullOverlapEquality_ofReduced O π hπ R₀ R M₀ G Chart I h
      i j reduced thickening)

/-- The underlying right coordinate-ring homomorphism. -/
noncomputable def quotientRestrictRight (i j : Chart)
    (E : FullBigCellEvidence O π hπ R₀ R M₀ G Chart I h i j) :
    (quotientLocalGroup O π hπ R₀ R M₀ G Chart I h j).Coord →+*
      (quotientOverlapGroup O π hπ R₀ R M₀ G Chart I h i j).Coord :=
  (quotientRestrictRightData O π hπ R₀ R M₀ G Chart I h i j E).toRingHom

/-- The underlying right coordinate-ring homomorphism on the source-ordered
reduced-overlap path. -/
noncomputable def quotientRestrictRightOfReduced (i j : Chart)
    (reduced : ReducedBigCellEvidence O π hπ R₀ R M₀ G Chart I h i j)
    (thickening :
      NilpotentThickeningRecoveryTheorem O π R₀ R M₀ Chart I
        G.toSourceData
        (components O π hπ R₀ R M₀ G Chart I h)
        (overlapAmbient O π hπ R₀ R M₀ G Chart I h i j)) :
    (quotientLocalGroup O π hπ R₀ R M₀ G Chart I h j).Coord →+*
      (quotientOverlapGroup O π hπ R₀ R M₀ G Chart I h i j).Coord :=
  (quotientRestrictRightDataOfReduced O π hπ R₀ R M₀ G Chart I h
    i j reduced thickening).toRingHom

/-- The constructed right restriction is likewise surjective. -/
theorem quotientRestrictRight_surjective (i j : Chart)
    (E : FullBigCellEvidence O π hπ R₀ R M₀ G Chart I h i j) :
    Function.Surjective
      (quotientRestrictRight O π hπ R₀ R M₀ G Chart I h i j E) := by
  let D := components O π hπ R₀ R M₀ G Chart I h
  let A := overlapAmbient O π hπ R₀ R M₀ G Chart I h i j
  letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I i j
  let e := AffineGroupHopf.ClosedSubgroup.transportQuotientEquiv
    A.rightEquiv
    (RightPulledGroup O π R₀ R M₀ Chart I G.toSourceData D i j)
  have heq :
      LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A =
        RightOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A :=
    representedFullOverlapEquality O π hπ R₀ R M₀ G Chart I h i j E
  let cast :
      (RightOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A).toAffineGroup.Coord
        ≃ₐ[OverlapRing R Chart I i j]
      (LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A).toAffineGroup.Coord :=
    AlgEquiv.cast (A := fun K : A.Ambient.ClosedSubgroup => K.toAffineGroup.Coord)
      heq.symm
  exact AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionHom_surjective
    (D.HLocal j) (OverlapRing R Chart I i j) (e.trans cast)
    (componentToOverlapRight_surjective I.ideal i j)

/-- The source-ordered reduced-overlap right restriction is surjective for the
same reason as the full-overlap restriction: after reduced equality and
nilpotent-thickening recover the full overlap equality, the map is quotient
base change along the surjective component-to-overlap scalar map. -/
theorem quotientRestrictRightOfReduced_surjective (i j : Chart)
    (reduced : ReducedBigCellEvidence O π hπ R₀ R M₀ G Chart I h i j)
    (thickening :
      NilpotentThickeningRecoveryTheorem O π R₀ R M₀ Chart I
        G.toSourceData
        (components O π hπ R₀ R M₀ G Chart I h)
        (overlapAmbient O π hπ R₀ R M₀ G Chart I h i j)) :
    Function.Surjective
      (quotientRestrictRightOfReduced O π hπ R₀ R M₀ G Chart I h
        i j reduced thickening) := by
  let D := components O π hπ R₀ R M₀ G Chart I h
  let A := overlapAmbient O π hπ R₀ R M₀ G Chart I h i j
  letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I i j
  let e := AffineGroupHopf.ClosedSubgroup.transportQuotientEquiv
    A.rightEquiv
    (RightPulledGroup O π R₀ R M₀ Chart I G.toSourceData D i j)
  have heq :
      LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A =
        RightOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A :=
    representedFullOverlapEquality_ofReduced O π hπ R₀ R M₀ G Chart I h
      i j reduced thickening
  let cast :
      (RightOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A).toAffineGroup.Coord
        ≃ₐ[OverlapRing R Chart I i j]
      (LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData D A).toAffineGroup.Coord :=
    AlgEquiv.cast (A := fun K : A.Ambient.ClosedSubgroup => K.toAffineGroup.Coord)
      heq.symm
  exact AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionHom_surjective
    (D.HLocal j) (OverlapRing R Chart I i j) (e.trans cast)
    (componentToOverlapRight_surjective I.ideal i j)


/-- Compatible pairs of coordinate functions on the two quotient charts. -/
noncomputable def QuotientCompatibleCoordinates (i j : Chart)
    (E : FullBigCellEvidence O π hπ R₀ R M₀ G Chart I h i j) :
    Subring
      ((quotientLocalGroup O π hπ R₀ R M₀ G Chart I h i).Coord ×
       (quotientLocalGroup O π hπ R₀ R M₀ G Chart I h j).Coord) where
  carrier := {x |
    quotientRestrictLeft O π hπ R₀ R M₀ G Chart I h i j x.1 =
      quotientRestrictRight O π hπ R₀ R M₀ G Chart I h i j E x.2}
  mul_mem' := by
    intro x y hx hy
    change
      quotientRestrictLeft O π hπ R₀ R M₀ G Chart I h i j (x.1 * y.1) =
        quotientRestrictRight O π hπ R₀ R M₀ G Chart I h i j E (x.2 * y.2)
    simpa only [map_mul] using! congrArg₂ (· * ·) hx hy
  add_mem' := by
    intro x y hx hy
    change
      quotientRestrictLeft O π hπ R₀ R M₀ G Chart I h i j (x.1 + y.1) =
        quotientRestrictRight O π hπ R₀ R M₀ G Chart I h i j E (x.2 + y.2)
    simpa only [map_add] using! congrArg₂ (· + ·) hx hy
  zero_mem' := by simp <;> exact (map_zero _).trans (map_zero _).symm
  one_mem' := by simp <;> exact (map_one _).trans (map_one _).symm
  neg_mem' := by
    intro x hx
    change
      quotientRestrictLeft O π hπ R₀ R M₀ G Chart I h i j (-x.1) =
        quotientRestrictRight O π hπ R₀ R M₀ G Chart I h i j E (-x.2)
    simpa only [map_neg] using! congrArg Neg.neg hx

/-- Compatible pairs of coordinate functions on the source-ordered reduced
overlap path.  The right restriction is the one constructed from represented
reduced big-cell equality and the named nilpotent-thickening theorem. -/
noncomputable def QuotientCompatibleCoordinatesOfReduced (i j : Chart)
    (reduced : ReducedBigCellEvidence O π hπ R₀ R M₀ G Chart I h i j)
    (thickening :
      NilpotentThickeningRecoveryTheorem O π R₀ R M₀ Chart I
        G.toSourceData
        (components O π hπ R₀ R M₀ G Chart I h)
        (overlapAmbient O π hπ R₀ R M₀ G Chart I h i j)) :
    Subring
      ((quotientLocalGroup O π hπ R₀ R M₀ G Chart I h i).Coord ×
       (quotientLocalGroup O π hπ R₀ R M₀ G Chart I h j).Coord) where
  carrier := {x |
    quotientRestrictLeft O π hπ R₀ R M₀ G Chart I h i j x.1 =
      quotientRestrictRightOfReduced O π hπ R₀ R M₀ G Chart I h
        i j reduced thickening x.2}
  mul_mem' := by
    intro x y hx hy
    change
      quotientRestrictLeft O π hπ R₀ R M₀ G Chart I h i j (x.1 * y.1) =
        quotientRestrictRightOfReduced O π hπ R₀ R M₀ G Chart I h
          i j reduced thickening (x.2 * y.2)
    simpa only [map_mul] using! congrArg₂ (· * ·) hx hy
  add_mem' := by
    intro x y hx hy
    change
      quotientRestrictLeft O π hπ R₀ R M₀ G Chart I h i j (x.1 + y.1) =
        quotientRestrictRightOfReduced O π hπ R₀ R M₀ G Chart I h
          i j reduced thickening (x.2 + y.2)
    simpa only [map_add] using! congrArg₂ (· + ·) hx hy
  zero_mem' := by simp <;> exact (map_zero _).trans (map_zero _).symm
  one_mem' := by simp <;> exact (map_one _).trans (map_one _).symm
  neg_mem' := by
    intro x hx
    change
      quotientRestrictLeft O π hπ R₀ R M₀ G Chart I h i j (-x.1) =
        quotientRestrictRightOfReduced O π hπ R₀ R M₀ G Chart I h
          i j reduced thickening (-x.2)
    simpa only [map_neg] using! congrArg Neg.neg hx

/-- The honest represented two-chart amalgamation datum.  Its only geometric
input is full overlap evidence for the two *constructed* component pullbacks.
All group objects, coordinate restriction maps, and both equalizers below are
derived.  In particular, there is no field supplying local or overlap groups
over the wrong common base `R`. -/
structure QuotientIndexedTwoChartDiagram where
  left : Chart
  right : Chart
  exhaustive : ∀ k : Chart, k = left ∨ k = right
  fullOverlap :
    FullBigCellEvidence O π hπ R₀ R M₀ G Chart I h left right

/-- Construct the honest two-chart quotient diagram from a common source root
certificate and actual component root-cover data.  The only overlap input is
the full represented big-cell evidence for the selected two charts; the local
closure family is derived from the covers. -/
noncomputable def QuotientIndexedTwoChartDiagram.ofRootCoverFamily
    [IsNoetherianRing (R0PiLocalization O π R₀)]
    (source : H0PrimeRootBigCell.Certificate O π R₀ M₀ G)
    {p s : ℕ}
    (covers : RootCoverFamily O π hπ R₀ R M₀ G Chart I p s)
    (left right : Chart)
    (exhaustive : ∀ k : Chart, k = left ∨ k = right)
    (fullOverlap : FullBigCellEvidence O π hπ R₀ R M₀ G Chart I
      (hopfClosureFamily O π hπ R₀ R M₀ G Chart I source covers) left right) :
    QuotientIndexedTwoChartDiagram O π hπ R₀ R M₀ G Chart I
      (hopfClosureFamily O π hπ R₀ R M₀ G Chart I source covers) :=
  { left := left
    right := right
    exhaustive := exhaustive
    fullOverlap := fullOverlap }

/-- Construct the honest two-chart quotient diagram from source-shaped
full-overlap data: normalized root data, a represented SGA 3 big cell, and the
named identifications with the two constructed pullbacks. -/
noncomputable def QuotientIndexedTwoChartDiagram.ofRootCoverFamilyIdentifications
    [IsNoetherianRing (R0PiLocalization O π R₀)]
    (source : H0PrimeRootBigCell.Certificate O π R₀ M₀ G)
    {p s : ℕ}
    (covers : RootCoverFamily O π hπ R₀ R M₀ G Chart I p s)
    (left right : Chart)
    (exhaustive : ∀ k : Chart, k = left ∨ k = right)
    {primeBound rootBound : ℕ}
    (rootData : AE3NormalizedRootRecoveryData primeBound rootBound
      (OverlapRing R Chart I left right) G.Index)
    (bigCell : SGA3RepresentedBigCellData rootData)
    (ids : FullBigCellIdentifications O π hπ R₀ R M₀ G Chart I
      (hopfClosureFamily O π hπ R₀ R M₀ G Chart I source covers)
      rootData bigCell) :
    QuotientIndexedTwoChartDiagram O π hπ R₀ R M₀ G Chart I
      (hopfClosureFamily O π hπ R₀ R M₀ G Chart I source covers) :=
  QuotientIndexedTwoChartDiagram.ofRootCoverFamily O π hπ R₀ R M₀ G Chart I
    source covers left right exhaustive
    (FullBigCellEvidence.ofIdentifications O π hπ R₀ R M₀ G Chart I
      (hopfClosureFamily O π hπ R₀ R M₀ G Chart I source covers)
      rootData bigCell ids)

namespace QuotientIndexedTwoChartDiagram

variable (D : QuotientIndexedTwoChartDiagram O π hπ R₀ R M₀ G Chart I h)

/-- The left local group of the diagram, over the actual base `R / I_left`. -/
noncomputable abbrev leftGroup :=
  quotientLocalGroup O π hπ R₀ R M₀ G Chart I h D.left

/-- The right local group of the diagram, over the actual base `R / I_right`. -/
noncomputable abbrev rightGroup :=
  quotientLocalGroup O π hπ R₀ R M₀ G Chart I h D.right

/-- The overlap group of the diagram, over the actual base
`R / (I_left + I_right)`. -/
noncomputable abbrev overlapGroup :=
  quotientOverlapGroup O π hπ R₀ R M₀ G Chart I h D.left D.right

/-- The left coordinate restriction is constructed, not supplied. -/
noncomputable def restrictLeft : D.leftGroup.Coord →+* D.overlapGroup.Coord :=
  quotientRestrictLeft O π hπ R₀ R M₀ G Chart I h D.left D.right

/-- The right coordinate restriction is constructed from full overlap
evidence, not supplied as an unrelated map. -/
noncomputable def restrictRight : D.rightGroup.Coord →+* D.overlapGroup.Coord :=
  quotientRestrictRight O π hπ R₀ R M₀ G Chart I h D.left D.right D.fullOverlap

/-- The coordinate equalizer of the actual quotient-indexed represented
diagram. -/
noncomputable abbrev coordinateEqualizer :=
  QuotientCompatibleCoordinates O π hπ R₀ R M₀ G Chart I h
    D.left D.right D.fullOverlap

/-- The canonical global scalar map into the quotient-indexed coordinate
equalizer.  Compatibility is now a direct consequence of the two
cross-base restriction maps' built-in scalar laws. -/
noncomputable def coordinateScalarMap : R →+* D.coordinateEqualizer where
  toFun r := by
    refine ⟨(quotientLocalScalarMap O π hπ R₀ R M₀ G Chart I h D.left r,
      quotientLocalScalarMap O π hπ R₀ R M₀ G Chart I h D.right r), ?_⟩
    change
      quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h D.left D.right
          (algebraMap (componentBase I.ideal D.left)
            (quotientLocalGroup O π hπ R₀ R M₀ G Chart I h D.left).Coord
            (componentQuotient I.ideal D.left r)) =
        quotientRestrictRightData O π hπ R₀ R M₀ G Chart I h
          D.left D.right D.fullOverlap
          (algebraMap (componentBase I.ideal D.right)
            (quotientLocalGroup O π hπ R₀ R M₀ G Chart I h D.right).Coord
            (componentQuotient I.ideal D.right r))
    rw [ScalarExtensionAlgHom.commutes, ScalarExtensionAlgHom.commutes]
    rfl
  map_one' := by
    apply Subtype.ext
    apply Prod.ext
    · exact (quotientLocalScalarMap O π hπ R₀ R M₀ G Chart I h D.left).map_one
    · exact (quotientLocalScalarMap O π hπ R₀ R M₀ G Chart I h D.right).map_one
  map_mul' x y := by
    apply Subtype.ext
    apply Prod.ext
    · exact (quotientLocalScalarMap O π hπ R₀ R M₀ G Chart I h D.left).map_mul x y
    · exact (quotientLocalScalarMap O π hπ R₀ R M₀ G Chart I h D.right).map_mul x y
  map_zero' := by
    apply Subtype.ext
    apply Prod.ext
    · exact (quotientLocalScalarMap O π hπ R₀ R M₀ G Chart I h D.left).map_zero
    · exact (quotientLocalScalarMap O π hπ R₀ R M₀ G Chart I h D.right).map_zero
  map_add' x y := by
    apply Subtype.ext
    apply Prod.ext
    · exact (quotientLocalScalarMap O π hπ R₀ R M₀ G Chart I h D.left).map_add x y
    · exact (quotientLocalScalarMap O π hπ R₀ R M₀ G Chart I h D.right).map_add x y

/-- The honest global `R`-algebra structure on the coordinate equalizer. -/
noncomputable instance coordinateEqualizerAlgebra : Algebra R D.coordinateEqualizer :=
  (D.coordinateScalarMap O π hπ R₀ R M₀ G Chart I h).toAlgebra

@[simp]
theorem algebraMap_coordinateEqualizer (r : R) :
    algebraMap R D.coordinateEqualizer r =
      D.coordinateScalarMap O π hπ R₀ R M₀ G Chart I h r :=
  rfl

/-- Evaluation of a compatible coordinate family on the left quotient chart,
over the actual quotient map `R → R/I_left`. -/
noncomputable def evaluateLeftData :
    ScalarExtensionAlgHom R (componentBase I.ideal D.left)
      D.coordinateEqualizer D.leftGroup.Coord
      (componentQuotient I.ideal D.left) where
  toRingHom := (RingHom.fst D.leftGroup.Coord D.rightGroup.Coord).comp
    D.coordinateEqualizer.subtype
  commutes' _ := rfl

/-- Evaluation on the right quotient chart. -/
noncomputable def evaluateRightData :
    ScalarExtensionAlgHom R (componentBase I.ideal D.right)
      D.coordinateEqualizer D.rightGroup.Coord
      (componentQuotient I.ideal D.right) where
  toRingHom := (RingHom.snd D.leftGroup.Coord D.rightGroup.Coord).comp
    D.coordinateEqualizer.subtype
  commutes' _ := rfl

@[simp]
theorem evaluateLeftData_apply (x : D.coordinateEqualizer) :
    D.evaluateLeftData O π hπ R₀ R M₀ G Chart I h x = x.1.1 :=
  rfl

@[simp]
theorem evaluateRightData_apply (x : D.coordinateEqualizer) :
    D.evaluateRightData O π hπ R₀ R M₀ G Chart I h x = x.1.2 :=
  rfl

/-- The scalar equalizer is effective by the concrete two-ideal theorem and
the source cover equation; no extra intersection proof is accepted. -/
noncomputable def baseEqualizerEquiv :
    R ≃+* I.TwoComponentBaseEqualizer D.left D.right :=
  I.baseEquivTwoComponentEqualizer D.left D.right D.exhaustive

@[simp]
theorem baseEqualizerEquiv_apply (r : R) :
    baseEqualizerEquiv O π hπ R₀ R M₀ G Chart I h D r =
      TwoIdealQuotientEqualizer.fromBase
        (I.ideal D.left) (I.ideal D.right) r :=
  I.baseEquivTwoComponentEqualizer_apply D.left D.right D.exhaustive r

end QuotientIndexedTwoChartDiagram

/-! ## Source-ordered reduced-overlap two-chart diagram -/

/-- The honest represented two-chart quotient diagram on the source-ordered
reduced-overlap path.  Its overlap input is represented SGA 3 evidence over
the reduced overlap plus the named nilpotent-thickening theorem over the
actual overlap nilradical; it does not require a nonreduced big-cell package. -/
structure QuotientIndexedTwoChartReducedDiagram where
  left : Chart
  right : Chart
  exhaustive : ∀ k : Chart, k = left ∨ k = right
  reducedOverlap :
    ReducedBigCellEvidence O π hπ R₀ R M₀ G Chart I h left right
  thickening :
    NilpotentThickeningRecoveryTheorem O π R₀ R M₀ Chart I
      G.toSourceData
      (components O π hπ R₀ R M₀ G Chart I h)
      (overlapAmbient O π hπ R₀ R M₀ G Chart I h left right)

/-- Construct the source-ordered reduced two-chart quotient diagram from a
common source root certificate, actual component root-cover data, represented
reduced SGA 3 big-cell data, and the named nilpotent-thickening theorem. -/
noncomputable def QuotientIndexedTwoChartReducedDiagram.ofRootCoverFamilyReducedIdentifications
    [IsNoetherianRing (R0PiLocalization O π R₀)]
    (source : H0PrimeRootBigCell.Certificate O π R₀ M₀ G)
    {p s : ℕ}
    (covers : RootCoverFamily O π hπ R₀ R M₀ G Chart I p s)
    (left right : Chart)
    (exhaustive : ∀ k : Chart, k = left ∨ k = right)
    {primeBound rootBound : ℕ}
    (rootData : AE3NormalizedRootRecoveryData primeBound rootBound
      (ReducedOverlapRing R Chart I left right) G.Index)
    (bigCell : SGA3RepresentedBigCellData rootData)
    (ids : ReducedBigCellIdentifications O π hπ R₀ R M₀ G Chart I
      (hopfClosureFamily O π hπ R₀ R M₀ G Chart I source covers)
      rootData bigCell)
    (thickening :
      NilpotentThickeningRecoveryTheorem O π R₀ R M₀ Chart I
        G.toSourceData
        (components O π hπ R₀ R M₀ G Chart I
          (hopfClosureFamily O π hπ R₀ R M₀ G Chart I source covers))
        (overlapAmbient O π hπ R₀ R M₀ G Chart I
          (hopfClosureFamily O π hπ R₀ R M₀ G Chart I source covers)
          left right)) :
    QuotientIndexedTwoChartReducedDiagram O π hπ R₀ R M₀ G Chart I
      (hopfClosureFamily O π hπ R₀ R M₀ G Chart I source covers) where
  left := left
  right := right
  exhaustive := exhaustive
  reducedOverlap :=
    ReducedBigCellEvidence.ofIdentifications O π hπ R₀ R M₀ G Chart I
      (hopfClosureFamily O π hπ R₀ R M₀ G Chart I source covers)
      rootData bigCell ids
  thickening := thickening

namespace QuotientIndexedTwoChartReducedDiagram

variable (D : QuotientIndexedTwoChartReducedDiagram O π hπ R₀ R M₀ G Chart I h)

/-- The left local group of the reduced-path diagram. -/
noncomputable abbrev leftGroup :=
  quotientLocalGroup O π hπ R₀ R M₀ G Chart I h D.left

/-- The right local group of the reduced-path diagram. -/
noncomputable abbrev rightGroup :=
  quotientLocalGroup O π hπ R₀ R M₀ G Chart I h D.right

/-- The chosen left overlap group of the reduced-path diagram. -/
noncomputable abbrev overlapGroup :=
  quotientOverlapGroup O π hπ R₀ R M₀ G Chart I h D.left D.right

/-- The left coordinate restriction is the same constructed quotient
restriction as in the full-overlap diagram. -/
noncomputable def restrictLeft : D.leftGroup.Coord →+* D.overlapGroup.Coord :=
  quotientRestrictLeft O π hπ R₀ R M₀ G Chart I h D.left D.right

/-- The right coordinate restriction is constructed from reduced big-cell
evidence plus nilpotent-thickening recovery. -/
noncomputable def restrictRight : D.rightGroup.Coord →+* D.overlapGroup.Coord :=
  quotientRestrictRightOfReduced O π hπ R₀ R M₀ G Chart I h
    D.left D.right D.reducedOverlap D.thickening

/-- The coordinate equalizer of the source-ordered reduced-overlap diagram. -/
noncomputable abbrev coordinateEqualizer :=
  QuotientCompatibleCoordinatesOfReduced O π hπ R₀ R M₀ G Chart I h
    D.left D.right D.reducedOverlap D.thickening

/-- The canonical global scalar map into the reduced-path coordinate equalizer. -/
noncomputable def coordinateScalarMap : R →+* D.coordinateEqualizer where
  toFun r := by
    refine ⟨(quotientLocalScalarMap O π hπ R₀ R M₀ G Chart I h D.left r,
      quotientLocalScalarMap O π hπ R₀ R M₀ G Chart I h D.right r), ?_⟩
    change
      quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h D.left D.right
          (algebraMap (componentBase I.ideal D.left)
            (quotientLocalGroup O π hπ R₀ R M₀ G Chart I h D.left).Coord
            (componentQuotient I.ideal D.left r)) =
        quotientRestrictRightDataOfReduced O π hπ R₀ R M₀ G Chart I h
          D.left D.right D.reducedOverlap D.thickening
          (algebraMap (componentBase I.ideal D.right)
            (quotientLocalGroup O π hπ R₀ R M₀ G Chart I h D.right).Coord
            (componentQuotient I.ideal D.right r))
    rw [ScalarExtensionAlgHom.commutes, ScalarExtensionAlgHom.commutes]
    rfl
  map_one' := by
    apply Subtype.ext
    apply Prod.ext
    · exact (quotientLocalScalarMap O π hπ R₀ R M₀ G Chart I h D.left).map_one
    · exact (quotientLocalScalarMap O π hπ R₀ R M₀ G Chart I h D.right).map_one
  map_mul' x y := by
    apply Subtype.ext
    apply Prod.ext
    · exact (quotientLocalScalarMap O π hπ R₀ R M₀ G Chart I h D.left).map_mul x y
    · exact (quotientLocalScalarMap O π hπ R₀ R M₀ G Chart I h D.right).map_mul x y
  map_zero' := by
    apply Subtype.ext
    apply Prod.ext
    · exact (quotientLocalScalarMap O π hπ R₀ R M₀ G Chart I h D.left).map_zero
    · exact (quotientLocalScalarMap O π hπ R₀ R M₀ G Chart I h D.right).map_zero
  map_add' x y := by
    apply Subtype.ext
    apply Prod.ext
    · exact (quotientLocalScalarMap O π hπ R₀ R M₀ G Chart I h D.left).map_add x y
    · exact (quotientLocalScalarMap O π hπ R₀ R M₀ G Chart I h D.right).map_add x y

/-- The honest global `R`-algebra structure on the reduced-path coordinate
equalizer. -/
noncomputable instance coordinateEqualizerAlgebra : Algebra R D.coordinateEqualizer :=
  (D.coordinateScalarMap O π hπ R₀ R M₀ G Chart I h).toAlgebra

@[simp]
theorem algebraMap_coordinateEqualizer (r : R) :
    algebraMap R D.coordinateEqualizer r =
      D.coordinateScalarMap O π hπ R₀ R M₀ G Chart I h r :=
  rfl

/-- Evaluation of a compatible coordinate family on the left quotient chart. -/
noncomputable def evaluateLeftData :
    ScalarExtensionAlgHom R (componentBase I.ideal D.left)
      D.coordinateEqualizer D.leftGroup.Coord
      (componentQuotient I.ideal D.left) where
  toRingHom := (RingHom.fst D.leftGroup.Coord D.rightGroup.Coord).comp
    D.coordinateEqualizer.subtype
  commutes' _ := rfl

/-- Evaluation of a compatible coordinate family on the right quotient chart. -/
noncomputable def evaluateRightData :
    ScalarExtensionAlgHom R (componentBase I.ideal D.right)
      D.coordinateEqualizer D.rightGroup.Coord
      (componentQuotient I.ideal D.right) where
  toRingHom := (RingHom.snd D.leftGroup.Coord D.rightGroup.Coord).comp
    D.coordinateEqualizer.subtype
  commutes' _ := rfl

@[simp]
theorem evaluateLeftData_apply (x : D.coordinateEqualizer) :
    D.evaluateLeftData O π hπ R₀ R M₀ G Chart I h x = x.1.1 :=
  rfl

@[simp]
theorem evaluateRightData_apply (x : D.coordinateEqualizer) :
    D.evaluateRightData O π hπ R₀ R M₀ G Chart I h x = x.1.2 :=
  rfl

/-- The scalar equalizer is still the canonical two-component base equalizer;
the reduced-overlap route changes only the right coordinate restriction. -/
noncomputable def baseEqualizerEquiv :
    R ≃+* I.TwoComponentBaseEqualizer D.left D.right :=
  I.baseEquivTwoComponentEqualizer D.left D.right D.exhaustive

@[simp]
theorem baseEqualizerEquiv_apply (r : R) :
    baseEqualizerEquiv O π hπ R₀ R M₀ G Chart I h D r =
      TwoIdealQuotientEqualizer.fromBase
        (I.ideal D.left) (I.ideal D.right) r :=
  I.baseEquivTwoComponentEqualizer_apply D.left D.right D.exhaustive r

end QuotientIndexedTwoChartReducedDiagram

/- The base-ring effectivity theorem used by this coordinate diagram is the
canonical two-component theorem `ComponentIdealFamily.baseEquivTwoComponentEqualizer`.
No affine-group effectivity is claimed here: finite type of the constructed
coordinate equalizer and preservation of that equalizer by tensor square are
the remaining standard descent theorems. -/

end AE3RepresentedComponentPiClosure

end VasiuICM
