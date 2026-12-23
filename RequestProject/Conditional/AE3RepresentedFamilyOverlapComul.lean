import RequestProject.Conditional.AE3RepresentedFamilyComulRange

/-!
# Overlap comultiplication compatibility of the represented `n`-chart diagram

`AE3RepresentedFamilyComulRange` reduces the comultiplication range condition
of the represented `n`-chart diagram to *overlap compatibility* of the
canonical chart comultiplication lifts
(`FamilyChartEqualizer.ComulOverlapCompatible`), and
`FamilyChartEqualizer.comulOverlapCompatible_of_overlapComparison` reduces that
in turn to the existence of injective comparisons into a target attached to
each pairwise overlap.

This file supplies those comparisons on the represented diagram, for an
arbitrary ordered pair `(i, j)` of charts.  It is the `n`-chart port of the
two-chart constructions of `AE3RepresentedQuotientComulRange`:

* `overlapEvaluation` — evaluation of the coordinate equalizer on the
  represented `(i, j)` overlap group, through the `i`-chart evaluation and the
  constructed left restriction;
* `overlapCoordinateComparison` / `overlapTensorComparison` — the canonical
  overlap base changes of the coordinate equalizer and of its tensor square;
* `overlapCoordinateComparison_bijective_of_chart` — bijectivity of the former
  from Milnor patching on the chart `i` alone;
* `overlapTensorComparison_left` / `overlapTensorComparison_right` —
  naturality of the tensor comparisons along the two constructed restrictions;
* `restrictedLocalComul_eq` — the two chart comultiplications of an element of
  the coordinate equalizer agree on the overlap;
* `comulOverlapCompatible` — **overlap compatibility is a theorem** for the
  represented `n`-chart diagram, so the range condition of
  `AE3RepresentedFamilyComulRange` needs no further hypothesis than Milnor
  patching of the chart evaluations.
-/

namespace VasiuICM

universe u

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1000000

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
variable (Chart : Type u) [Fintype Chart]
variable (I : ComponentIdealFamily R Chart)
variable (h : ∀ i, HasHopfClosure O π hπ R₀ R M₀ G Chart I i)

attribute [local instance] chartCoordRAlgebra overlapCoordRAlgebra
  chartCoordScalarTower overlapCoordScalarTower

namespace QuotientIndexedFamilyDiagram

variable (F : QuotientIndexedFamilyDiagram O π hπ R₀ R M₀ G Chart I h)

local notation "Bᶠ" => chartAlgebra O π hπ R₀ R M₀ G Chart I h
local notation "Qᶠ" => overlapAlgebra O π hπ R₀ R M₀ G Chart I h
local notation "rlᶠ" => restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h
local notation "rrᶠ" => restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h F
local notation "Eᶠ" => F.coordinateEqualizer

/-! ## The overlap evaluation and the overlap comparisons -/

/-- Evaluation of the coordinate equalizer on the represented `(i, j)` overlap
group: the `i`-chart evaluation followed by the constructed left restriction. -/
noncomputable def overlapEvaluation (i j : Chart) :
    ScalarExtensionAlgHom R (OverlapRing R Chart I i j) (Eᶠ) ((Qᶠ) i j)
      (overlapQuotient I.ideal i j) where
  toRingHom :=
    (quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h i j).toRingHom.comp
      (FamilyChartEqualizer.chartScalarEvaluation I.ideal (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ)
        i).toRingHom
  commutes' r := by
    rw [RingHom.comp_apply, ScalarExtensionAlgHom.commutes,
      ScalarExtensionAlgHom.commutes]
    rfl

omit [Fintype Chart] in
@[simp]
theorem overlapEvaluation_apply (i j : Chart) (a : Eᶠ) :
    overlapEvaluation O π hπ R₀ R M₀ G Chart I h F i j a =
      quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h i j (a.1 i) := rfl

/-- The canonical overlap base change of the coordinate equalizer into the
represented overlap coordinate ring. -/
noncomputable def overlapCoordinateComparison (i j : Chart) :
    OverlapRing R Chart I i j ⊗[R] (Eᶠ) →ₐ[OverlapRing R Chart I i j] (Qᶠ) i j :=
  (overlapEvaluation O π hπ R₀ R M₀ G Chart I h F i j).baseChange
    (overlapQuotient I.ideal i j) rfl

omit [Fintype Chart] in
@[simp]
theorem overlapCoordinateComparison_tmul (i j : Chart)
    (r : OverlapRing R Chart I i j) (a : Eᶠ) :
    overlapCoordinateComparison O π hπ R₀ R M₀ G Chart I h F i j (r ⊗ₜ[R] a) =
      algebraMap (OverlapRing R Chart I i j) ((Qᶠ) i j) r *
        overlapEvaluation O π hπ R₀ R M₀ G Chart I h F i j a :=
  ScalarExtensionAlgHom.baseChange_tmul (overlapQuotient I.ideal i j)
    (overlapEvaluation O π hπ R₀ R M₀ G Chart I h F i j) rfl r a

/-- The canonical overlap base change of the global tensor square into the
native tensor square of the represented overlap group. -/
noncomputable def overlapTensorComparison (i j : Chart) :
    OverlapRing R Chart I i j ⊗[R] ((Eᶠ) ⊗[R] (Eᶠ)) →ₐ[OverlapRing R Chart I i j]
      (Qᶠ) i j ⊗[OverlapRing R Chart I i j] (Qᶠ) i j :=
  (Algebra.TensorProduct.map
    (overlapCoordinateComparison O π hπ R₀ R M₀ G Chart I h F i j)
    (overlapCoordinateComparison O π hπ R₀ R M₀ G Chart I h F i j)).comp
    (AffineGroupBaseChange.tensorSquareBaseChangeEquiv
      (OverlapRing R Chart I i j) (Eᶠ)).toAlgHom

omit [Fintype Chart] in
@[simp]
theorem overlapTensorComparison_one_tmul (i j : Chart) (z : (Eᶠ) ⊗[R] (Eᶠ)) :
    overlapTensorComparison O π hπ R₀ R M₀ G Chart I h F i j
        ((1 : OverlapRing R Chart I i j) ⊗ₜ[R] z) =
      (overlapEvaluation O π hπ R₀ R M₀ G Chart I h F i j).tensorMap
        (overlapQuotient I.ideal i j) z := by
  induction z using TensorProduct.induction_on with
  | zero =>
      (try simp) <;> first
        | exact (map_zero _).trans (map_zero _).symm
        | exact map_zero _
        | rfl
  | tmul a b =>
      change (Algebra.TensorProduct.map
          (overlapCoordinateComparison O π hπ R₀ R M₀ G Chart I h F i j)
          (overlapCoordinateComparison O π hπ R₀ R M₀ G Chart I h F i j))
          (AffineGroupBaseChange.tensorSquareBaseChangeEquiv
            (OverlapRing R Chart I i j) (Eᶠ)
            ((1 : OverlapRing R Chart I i j) ⊗ₜ[R] (a ⊗ₜ[R] b))) = _
      rw [AffineGroupBaseChange.tensorSquareBaseChangeEquiv_tmul,
        Algebra.TensorProduct.map_tmul,
        overlapCoordinateComparison_tmul, overlapCoordinateComparison_tmul]
      simp only [map_one, one_mul, ScalarExtensionAlgHom.tensorMap_tmul]
  | add x y hx hy =>
      rw [TensorProduct.tmul_add]
      change (overlapTensorComparison O π hπ R₀ R M₀ G Chart I h F i j).toRingHom
          ((1 : OverlapRing R Chart I i j) ⊗ₜ[R] x +
            (1 : OverlapRing R Chart I i j) ⊗ₜ[R] y) = _
      simpa only [map_add] using! congrArg₂ (.+.) hx hy

omit [Fintype Chart] in
@[simp]
theorem overlapTensorComparison_tmul (i j : Chart)
    (r : OverlapRing R Chart I i j) (z : (Eᶠ) ⊗[R] (Eᶠ)) :
    overlapTensorComparison O π hπ R₀ R M₀ G Chart I h F i j (r ⊗ₜ[R] z) =
      algebraMap (OverlapRing R Chart I i j)
          ((Qᶠ) i j ⊗[OverlapRing R Chart I i j] (Qᶠ) i j) r *
        (overlapEvaluation O π hπ R₀ R M₀ G Chart I h F i j).tensorMap
          (overlapQuotient I.ideal i j) z := by
  rw [show r ⊗ₜ[R] z =
      algebraMap (OverlapRing R Chart I i j)
        (OverlapRing R Chart I i j ⊗[R] ((Eᶠ) ⊗[R] (Eᶠ))) r *
          ((1 : OverlapRing R Chart I i j) ⊗ₜ[R] z) by
        -- Mathlib v4.31: spell out the left-algebra computation.
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, one_mul]
        first
          | rfl
          | rw [Algebra.id.map_eq_self]
          | simp
          | with_unfolding_all rfl]
  rw [map_mul, AlgHom.commutes, overlapTensorComparison_one_tmul]

/-! ## Bijectivity of the overlap comparisons from one chart -/

omit [Fintype Chart] in
/-- The constructed left restriction becomes an equivalence after scalar
extension to the overlap. -/
theorem quotientRestrictLeft_baseChange_bijective (i j : Chart) :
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

/-- The overlap coordinate comparison factored through the `i`-chart: first
reassociate scalar extension, then base-change the chart comparison, and
finally apply the constructed left restriction after base change to the
overlap. -/
noncomputable def overlapCoordinateComparisonViaChart (i j : Chart) :
    OverlapRing R Chart I i j ⊗[R] (Eᶠ) →ₐ[OverlapRing R Chart I i j]
      (Qᶠ) i j := by
  letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I i j
  letI : IsScalarTower R (componentBase I.ideal i) (OverlapRing R Chart I i j) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let baseChangedChart :
      OverlapRing R Chart I i j ⊗[componentBase I.ideal i]
          (componentBase I.ideal i ⊗[R] (Eᶠ)) →ₐ[OverlapRing R Chart I i j]
        OverlapRing R Chart I i j ⊗[componentBase I.ideal i] ((Bᶠ) i) :=
    Algebra.TensorProduct.map (AlgHom.id _ _)
      (FamilyChartEqualizer.chartComparison I.ideal (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ) i)
  exact
    ((quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h i j).baseChange
      (componentToOverlapLeft I.ideal i j).toRingHom rfl).comp
      (baseChangedChart.comp
        (Algebra.TensorProduct.cancelBaseChange R (componentBase I.ideal i)
          (OverlapRing R Chart I i j) (OverlapRing R Chart I i j)
          (Eᶠ)).symm.toAlgHom)

omit [Fintype Chart] in
theorem overlapCoordinateComparisonViaChart_eq (i j : Chart) :
    overlapCoordinateComparisonViaChart O π hπ R₀ R M₀ G Chart I h F i j =
      overlapCoordinateComparison O π hπ R₀ R M₀ G Chart I h F i j := by
  letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I i j
  letI : IsScalarTower R (componentBase I.ideal i) (OverlapRing R Chart I i j) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hone : ∀ x : Eᶠ,
      FamilyChartEqualizer.chartComparison I.ideal (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ) i
          ((1 : componentBase I.ideal i) ⊗ₜ[R] x) = x.1 i := by
    intro x
    rw [FamilyChartEqualizer.chartComparison_tmul, map_one, one_mul]
  apply Algebra.TensorProduct.ext'
  intro r a
  simp [overlapCoordinateComparisonViaChart, overlapCoordinateComparison,
    overlapEvaluation]
  congr 1
  exact congrArg _ (hone a)

omit [Fintype Chart] in
set_option maxHeartbeats 4000000 in
/-- Milnor patching on the chart `i` alone makes the overlap coordinate
comparison bijective; no independent overlap injectivity hypothesis is
needed. -/
theorem overlapCoordinateComparison_bijective_of_chart (i j : Chart)
    (hchart : Function.Bijective
      (FamilyChartEqualizer.chartComparison I.ideal (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ) i)) :
    Function.Bijective
      (overlapCoordinateComparison O π hπ R₀ R M₀ G Chart I h F i j) := by
  letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I i j
  letI : IsScalarTower R (componentBase I.ideal i) (OverlapRing R Chart I i j) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [← overlapCoordinateComparisonViaChart_eq O π hπ R₀ R M₀ G Chart I h F i j]
  unfold overlapCoordinateComparisonViaChart
  simp only [AlgHom.coe_comp, AlgEquiv.coe_algHom]
  refine Function.Bijective.comp ?_ (Function.Bijective.comp ?_ ?_)
  · exact quotientRestrictLeft_baseChange_bijective O π hπ R₀ R M₀ G Chart I h i j
  · exact (Algebra.TensorProduct.congr
      (AlgEquiv.refl : OverlapRing R Chart I i j ≃ₐ[OverlapRing R Chart I i j] _)
      (AlgEquiv.ofBijective _ hchart)).bijective
  · exact (Algebra.TensorProduct.cancelBaseChange R (componentBase I.ideal i)
      (OverlapRing R Chart I i j) (OverlapRing R Chart I i j) (Eᶠ)).symm.bijective

omit [Fintype Chart] in
/-- Hence the canonical overlap tensor comparison is bijective as well. -/
theorem overlapTensorComparison_bijective_of_chart (i j : Chart)
    (hchart : Function.Bijective
      (FamilyChartEqualizer.chartComparison I.ideal (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ) i)) :
    Function.Bijective
      (overlapTensorComparison O π hπ R₀ R M₀ G Chart I h F i j) := by
  rw [overlapTensorComparison]
  exact
    (Algebra.TensorProduct.map_bijective
      (overlapCoordinateComparison_bijective_of_chart
        O π hπ R₀ R M₀ G Chart I h F i j hchart)
      (overlapCoordinateComparison_bijective_of_chart
        O π hπ R₀ R M₀ G Chart I h F i j hchart)).comp
      (AffineGroupBaseChange.tensorSquareBaseChangeEquiv
        (OverlapRing R Chart I i j) (Eᶠ)).bijective

/-! ## Naturality of the comparisons along the two restrictions -/

local notation "TEᶠ" =>
  CrossBaseTensorDescent.tensorEvaluation (fun i => componentBase I.ideal i)
    (chartAlgebra O π hπ R₀ R M₀ G Chart I h) (F.coordinateEqualizer)
    (fun i => Ideal.Quotient.mk (I.ideal i))
    (FamilyChartEqualizer.chartScalarEvaluation I.ideal
      (chartAlgebra O π hπ R₀ R M₀ G Chart I h)
      (overlapAlgebra O π hπ R₀ R M₀ G Chart I h)
      (restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h)
      (restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h F))

omit [Fintype Chart] in
/-- Tensor evaluation on the `(i, j)` overlap is the `i`-chart tensor
evaluation followed by the constructed left restriction. -/
theorem overlapTensorEvaluation_left (i j : Chart) (z : (Eᶠ) ⊗[R] (Eᶠ)) :
    (overlapEvaluation O π hπ R₀ R M₀ G Chart I h F i j).tensorMap
        (overlapQuotient I.ideal i j) z =
      (quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h i j).tensorMap
        (componentToOverlapLeft I.ideal i j).toRingHom (TEᶠ i z) := by
  induction z using TensorProduct.induction_on with
  | zero =>
      (try simp) <;> first
        | exact (map_zero _).trans (map_zero _).symm
        | exact map_zero _
        | rfl
  | tmul a b =>
      rw [ScalarExtensionAlgHom.tensorMap_tmul,
        CrossBaseTensorDescent.tensorEvaluation_tmul,
        ScalarExtensionAlgHom.tensorMap_tmul]
      rfl
  | add x y hx hy => simpa only [map_add] using! congrArg₂ (.+.) hx hy

omit [Fintype Chart] in
/-- The same overlap evaluation is obtained from the `j`-chart, because an
element of the coordinate equalizer is a compatible family. -/
theorem overlapTensorEvaluation_right (i j : Chart) (z : (Eᶠ) ⊗[R] (Eᶠ)) :
    (overlapEvaluation O π hπ R₀ R M₀ G Chart I h F i j).tensorMap
        (overlapQuotient I.ideal i j) z =
      (quotientRestrictRightData O π hπ R₀ R M₀ G Chart I h i j
        (F.overlapEvidence i j)).tensorMap
        (componentToOverlapRight I.ideal i j).toRingHom (TEᶠ j z) := by
  induction z using TensorProduct.induction_on with
  | zero =>
      (try simp) <;> first
        | exact (map_zero _).trans (map_zero _).symm
        | exact map_zero _
        | rfl
  | tmul a b =>
      rw [ScalarExtensionAlgHom.tensorMap_tmul,
        CrossBaseTensorDescent.tensorEvaluation_tmul,
        ScalarExtensionAlgHom.tensorMap_tmul]
      exact congrArg₂ (fun x y => x ⊗ₜ[OverlapRing R Chart I i j] y)
        (FamilyChartEqualizer.compatible a i j)
        (FamilyChartEqualizer.compatible b i j)
  | add x y hx hy => simpa only [map_add] using! congrArg₂ (.+.) hx hy

omit [Fintype Chart] in
/-- Naturality of the canonical tensor comparisons along the left
restriction. -/
theorem overlapTensorComparison_left (i j : Chart)
    (x : componentBase I.ideal i ⊗[R] ((Eᶠ) ⊗[R] (Eᶠ))) :
    overlapTensorComparison O π hπ R₀ R M₀ G Chart I h F i j
        (FamilyBaseChangePatching.overlapLeft I.ideal ((Eᶠ) ⊗[R] (Eᶠ)) i j x) =
      (quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h i j).tensorMap
        (componentToOverlapLeft I.ideal i j).toRingHom
        (FamilyChartEqualizer.nativeTensorComparisonAdd I.ideal (Bᶠ) (Qᶠ) (rlᶠ)
          (rrᶠ) i x) := by
  induction x using TensorProduct.induction_on with
  | zero =>
      (try simp) <;> first
        | exact (map_zero _).trans (map_zero _).symm
        | exact map_zero _
        | rfl
  | tmul t z =>
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective t
      have hscalar := ScalarExtensionAlgHom.commutes
        (componentToOverlapLeft I.ideal i j).toRingHom
        ((quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h i j).tensorMap
          (componentToOverlapLeft I.ideal i j).toRingHom)
        (Ideal.Quotient.mk (I.ideal i) r)
      rw [FamilyBaseChangePatching.overlapLeft_tmul,
        overlapTensorComparison_tmul,
        FamilyChartEqualizer.nativeTensorComparisonAdd_tmul, Algebra.smul_def,
        map_mul, overlapTensorEvaluation_left]
      exact congrArg₂ (· * ·) hscalar.symm rfl
  | add x y hx hy => simpa only [map_add] using! congrArg₂ (.+.) hx hy

omit [Fintype Chart] in
/-- Naturality along the right restriction. -/
theorem overlapTensorComparison_right (i j : Chart)
    (y : componentBase I.ideal j ⊗[R] ((Eᶠ) ⊗[R] (Eᶠ))) :
    overlapTensorComparison O π hπ R₀ R M₀ G Chart I h F i j
        (FamilyBaseChangePatching.overlapRight I.ideal ((Eᶠ) ⊗[R] (Eᶠ)) i j y) =
      (quotientRestrictRightData O π hπ R₀ R M₀ G Chart I h i j
        (F.overlapEvidence i j)).tensorMap
        (componentToOverlapRight I.ideal i j).toRingHom
        (FamilyChartEqualizer.nativeTensorComparisonAdd I.ideal (Bᶠ) (Qᶠ) (rlᶠ)
          (rrᶠ) j y) := by
  induction y using TensorProduct.induction_on with
  | zero =>
      (try simp) <;> first
        | exact (map_zero _).trans (map_zero _).symm
        | exact map_zero _
        | rfl
  | tmul t z =>
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective t
      have hscalar := ScalarExtensionAlgHom.commutes
        (componentToOverlapRight I.ideal i j).toRingHom
        ((quotientRestrictRightData O π hπ R₀ R M₀ G Chart I h i j
          (F.overlapEvidence i j)).tensorMap
          (componentToOverlapRight I.ideal i j).toRingHom)
        (Ideal.Quotient.mk (I.ideal j) r)
      rw [FamilyBaseChangePatching.overlapRight_tmul,
        overlapTensorComparison_tmul,
        FamilyChartEqualizer.nativeTensorComparisonAdd_tmul, Algebra.smul_def,
        map_mul, overlapTensorEvaluation_right]
      exact congrArg₂ (· * ·) hscalar.symm rfl
  | add x y hx hy => simpa only [map_add] using! congrArg₂ (.+.) hx hy

omit [Fintype Chart] in
/-- The two chart comultiplications of an element of the coordinate equalizer
agree after restriction to the represented `(i, j)` overlap. -/
theorem restrictedLocalComul_eq (i j : Chart) (a : Eᶠ) :
    (quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h i j).tensorMap
        (componentToOverlapLeft I.ideal i j).toRingHom
        (Coalgebra.comul (R := componentBase I.ideal i) (a.1 i)) =
      (quotientRestrictRightData O π hπ R₀ R M₀ G Chart I h i j
        (F.overlapEvidence i j)).tensorMap
        (componentToOverlapRight I.ideal i j).toRingHom
        (Coalgebra.comul (R := componentBase I.ideal j) (a.1 j)) := by
  rw [quotientRestrictLeft_comul, quotientRestrictRight_comul]
  exact congrArg (Coalgebra.comul (R := OverlapRing R Chart I i j))
    (FamilyChartEqualizer.compatible a i j)

/-! ## Overlap compatibility of the chart comultiplication lifts -/

/-- **Overlap compatibility is a theorem on the represented `n`-chart
diagram.**  Under Milnor patching of the chart evaluations, the canonical
chart base-change lifts of the represented chart comultiplications agree on
every pairwise overlap: the constructed chart restrictions are bialgebra maps
after scalar extension, and the overlap tensor comparison is injective. -/
theorem comulOverlapCompatible
    (hbij : ∀ i, Function.Bijective
      (FamilyChartEqualizer.chartComparison I.ideal (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ) i)) :
    FamilyChartEqualizer.ComulOverlapCompatible I.ideal (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ)
      hbij :=
  FamilyChartEqualizer.comulOverlapCompatible_of_overlapComparison I.ideal
    (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ) hbij
    (fun i j => ((overlapTensorComparison O π hπ R₀ R M₀ G Chart I h F i j).toRingHom).toAddMonoidHom)
    (fun i j => (overlapTensorComparison_bijective_of_chart
      O π hπ R₀ R M₀ G Chart I h F i j (hbij i)).injective)
    (fun i j => ((quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h i j).tensorMap
      (componentToOverlapLeft I.ideal i j).toRingHom).toRingHom.toAddMonoidHom)
    (fun i j => ((quotientRestrictRightData O π hπ R₀ R M₀ G Chart I h i j
      (F.overlapEvidence i j)).tensorMap
      (componentToOverlapRight I.ideal i j).toRingHom).toRingHom.toAddMonoidHom)
    (fun i j x => overlapTensorComparison_left O π hπ R₀ R M₀ G Chart I h F i j x)
    (fun i j y => overlapTensorComparison_right O π hπ R₀ R M₀ G Chart I h F i j y)
    (fun a i j => restrictedLocalComul_eq O π hπ R₀ R M₀ G Chart I h F i j a)

end QuotientIndexedFamilyDiagram

end AE3RepresentedComponentPiClosure

end VasiuICM
