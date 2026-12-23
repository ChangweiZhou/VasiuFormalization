import RequestProject.Conditional.AE3RepresentedQuotientHopf
import RequestProject.Conditional.AE3RepresentedQuotientHopfEffectivity

/-!
# The descended represented affine group over the global base

`AE3QuotientHopfLaws` constructs, on the actual quotient-indexed two-chart
coordinate equalizer `E`, the descended comultiplication, counit and antipode
and proves coassociativity together with both antipode identities.
`AE3RepresentedQuotientFiniteType` proves `E` is of finite type over `R`, and
`AE3RepresentedQuotientHopfEffectivity` discharges tensor effectivity from
flatness of `E` by represented Milnor patching.

This file supplies the two missing counit identities and assembles all of it
into actual algebraic structures:

* `descendedBialgebra`  — a `Bialgebra R E`;
* `descendedHopfAlgebra` — a `HopfAlgebra R E`;
* `descendedAffineGroup` — an actual `AffineGroupHopf R`, i.e. an affine group
  scheme of finite type over the global base `R`, whose coordinate algebra is
  the constructed equalizer.

The only hypothesis of the final construction is flatness of the constructed
coordinate equalizer over `R`; the counit and antipode overlap equations are
*proved* (in `AE3RepresentedQuotientHopf`) rather than supplied, and tensor
effectivity comes from the represented Milnor patching theorem.  Nothing here
assumes a Hopf structure on `E`, and no affine-group effectivity predicate is
a hypothesis.
-/

namespace VasiuICM

universe u

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 8000

open scoped TensorProduct PiLocalizationBase
open PiLocalizationBase PiLocalizedAE3Group QuotientBaseGeometry
  ComponentAE3Groups OverlapAE3Groups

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

local notation "Sᶜ" => chartBase O π hπ R₀ R M₀ G Chart I h D
local notation "Bᶜ" => chartCoord O π hπ R₀ R M₀ G Chart I h D
local notation "qᶜ" => chartBaseMap O π hπ R₀ R M₀ G Chart I h D
local notation "evᶜ" => chartEvaluation O π hπ R₀ R M₀ G Chart I h D
local notation "εᶜ" => chartCounit O π hπ R₀ R M₀ G Chart I h D
local notation "TEᶜ" =>
  CrossBaseTensorDescent.tensorEvaluation
    Sᶜ Bᶜ D.coordinateEqualizer qᶜ evᶜ

/-- Chart evaluation is semilinear along the actual quotient map of bases. -/
theorem chartEvaluation_smul (r : R) (x : D.coordinateEqualizer) (s : Side) :
    evᶜ s (r • x) = qᶜ s r • evᶜ s x := by
  change evᶜ s (algebraMap R D.coordinateEqualizer r * x) = _
  rw [map_mul, (evᶜ s).commutes, Algebra.smul_def]

variable (hε : CounitOverlapCompatibility O π hπ R₀ R M₀ G Chart I h D)

local notation "εᴰ" => descendedCounitAlgHom O π hπ R₀ R M₀ G Chart I h D hε

/-- Evaluation commutes with contracting the descended counit in the first
tensor factor. -/
theorem chartEvaluation_lid_rTensor_descendedCounit
    (z : D.coordinateEqualizer ⊗[R] D.coordinateEqualizer) (s : Side) :
    evᶜ s (TensorProduct.lid R D.coordinateEqualizer
        ((εᴰ).toLinearMap.rTensor D.coordinateEqualizer z)) =
      TensorProduct.lid (Sᶜ s) (Bᶜ s)
        ((εᶜ s).toLinearMap.rTensor (Bᶜ s) (TEᶜ s z)) := by
  induction z using TensorProduct.induction_on with
  | zero =>
      (try simp) <;> first
        | exact (map_zero _).trans (map_zero _).symm
        | exact map_zero _
        | rfl
  | tmul a b =>
      rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
        CrossBaseTensorDescent.tensorEvaluation_tmul, LinearMap.rTensor_tmul,
        TensorProduct.lid_tmul, chartEvaluation_smul]
      simp only [AlgHom.toLinearMap_apply, quotient_counit_descendedCounit]
  | add x y hx hy =>
      rw [map_add, map_add, map_add, map_add, map_add, map_add, hx, hy]

/-- Evaluation commutes with contracting the descended counit in the second
tensor factor. -/
theorem chartEvaluation_rid_lTensor_descendedCounit
    (z : D.coordinateEqualizer ⊗[R] D.coordinateEqualizer) (s : Side) :
    evᶜ s (TensorProduct.rid R D.coordinateEqualizer
        ((εᴰ).toLinearMap.lTensor D.coordinateEqualizer z)) =
      TensorProduct.rid (Sᶜ s) (Bᶜ s)
        ((εᶜ s).toLinearMap.lTensor (Bᶜ s) (TEᶜ s z)) := by
  induction z using TensorProduct.induction_on with
  | zero =>
      (try simp) <;> first
        | exact (map_zero _).trans (map_zero _).symm
        | exact map_zero _
        | rfl
  | tmul a b =>
      rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
        CrossBaseTensorDescent.tensorEvaluation_tmul, LinearMap.lTensor_tmul,
        TensorProduct.rid_tmul, chartEvaluation_smul]
      simp only [AlgHom.toLinearMap_apply, quotient_counit_descendedCounit]
  | add x y hx hy =>
      rw [map_add, map_add, map_add, map_add, map_add, map_add, hx, hy]

variable (hΔ : TensorEffectivity O π hπ R₀ R M₀ G Chart I h D)

local notation "Δᴰ" => descendedComulAlgHom O π hπ R₀ R M₀ G Chart I h D hΔ

/-- The left counit identity for the genuinely descended operations. -/
theorem descendedComul_rTensor_counit (a : D.coordinateEqualizer) :
    (εᴰ).toLinearMap.rTensor D.coordinateEqualizer (Δᴰ a) =
      (1 : R) ⊗ₜ[R] a := by
  have key : TensorProduct.lid R D.coordinateEqualizer
      ((εᴰ).toLinearMap.rTensor D.coordinateEqualizer (Δᴰ a)) = a := by
    apply chartEvaluations_jointlyInjective O π hπ R₀ R M₀ G Chart I h D
    intro s
    rw [chartEvaluation_lid_rTensor_descendedCounit,
      tensorEvaluation_descendedComulAlgHom]
    have hchart :
        (εᶜ s).toLinearMap.rTensor (Bᶜ s)
            (chartComul O π hπ R₀ R M₀ G Chart I h D s (evᶜ s a)) =
          (1 : Sᶜ s) ⊗ₜ[Sᶜ s] evᶜ s a := by
      cases s with
      | left =>
          simpa only [chartBase, chartCoord, chartComul, chartCounit,
            AffineGroupHopf.comulAlgHom, AffineGroupHopf.counitAlgHom,
            Bialgebra.comulAlgHom, Bialgebra.counitAlgHom] using!
            (Coalgebra.rTensor_counit_comul
              (R := componentBase I.ideal D.left)
              (A := D.leftGroup.Coord) (evᶜ Side.left a))
      | right =>
          simpa only [chartBase, chartCoord, chartComul, chartCounit,
            AffineGroupHopf.comulAlgHom, AffineGroupHopf.counitAlgHom,
            Bialgebra.comulAlgHom, Bialgebra.counitAlgHom] using!
            (Coalgebra.rTensor_counit_comul
              (R := componentBase I.ideal D.right)
              (A := D.rightGroup.Coord) (evᶜ Side.right a))
    rw [hchart, TensorProduct.lid_tmul, one_smul]
  calc
    (εᴰ).toLinearMap.rTensor D.coordinateEqualizer (Δᴰ a)
        = (TensorProduct.lid R D.coordinateEqualizer).symm
            (TensorProduct.lid R D.coordinateEqualizer
              ((εᴰ).toLinearMap.rTensor D.coordinateEqualizer (Δᴰ a))) :=
          ((TensorProduct.lid R D.coordinateEqualizer).symm_apply_apply _).symm
    _ = (TensorProduct.lid R D.coordinateEqualizer).symm a := by rw [key]
    _ = (1 : R) ⊗ₜ[R] a := rfl

/-- The right counit identity for the genuinely descended operations. -/
theorem descendedComul_lTensor_counit (a : D.coordinateEqualizer) :
    (εᴰ).toLinearMap.lTensor D.coordinateEqualizer (Δᴰ a) =
      a ⊗ₜ[R] (1 : R) := by
  have key : TensorProduct.rid R D.coordinateEqualizer
      ((εᴰ).toLinearMap.lTensor D.coordinateEqualizer (Δᴰ a)) = a := by
    apply chartEvaluations_jointlyInjective O π hπ R₀ R M₀ G Chart I h D
    intro s
    rw [chartEvaluation_rid_lTensor_descendedCounit,
      tensorEvaluation_descendedComulAlgHom]
    have hchart :
        (εᶜ s).toLinearMap.lTensor (Bᶜ s)
            (chartComul O π hπ R₀ R M₀ G Chart I h D s (evᶜ s a)) =
          evᶜ s a ⊗ₜ[Sᶜ s] (1 : Sᶜ s) := by
      cases s with
      | left =>
          simpa only [chartBase, chartCoord, chartComul, chartCounit,
            AffineGroupHopf.comulAlgHom, AffineGroupHopf.counitAlgHom,
            Bialgebra.comulAlgHom, Bialgebra.counitAlgHom] using!
            (Coalgebra.lTensor_counit_comul
              (R := componentBase I.ideal D.left)
              (A := D.leftGroup.Coord) (evᶜ Side.left a))
      | right =>
          simpa only [chartBase, chartCoord, chartComul, chartCounit,
            AffineGroupHopf.comulAlgHom, AffineGroupHopf.counitAlgHom,
            Bialgebra.comulAlgHom, Bialgebra.counitAlgHom] using!
            (Coalgebra.lTensor_counit_comul
              (R := componentBase I.ideal D.right)
              (A := D.rightGroup.Coord) (evᶜ Side.right a))
    rw [hchart, TensorProduct.rid_tmul, one_smul]
  calc
    (εᴰ).toLinearMap.lTensor D.coordinateEqualizer (Δᴰ a)
        = (TensorProduct.rid R D.coordinateEqualizer).symm
            (TensorProduct.rid R D.coordinateEqualizer
              ((εᴰ).toLinearMap.lTensor D.coordinateEqualizer (Δᴰ a))) :=
          ((TensorProduct.rid R D.coordinateEqualizer).symm_apply_apply _).symm
    _ = (TensorProduct.rid R D.coordinateEqualizer).symm a := by rw [key]
    _ = a ⊗ₜ[R] (1 : R) := rfl

/-- The algebra-homomorphism form of the left counit identity, as required by
`Bialgebra.ofAlgHom`. -/
theorem descendedComul_counit_left :
    (Algebra.TensorProduct.map (εᴰ) (AlgHom.id R D.coordinateEqualizer)).comp
        (Δᴰ) =
      (Algebra.TensorProduct.lid R D.coordinateEqualizer).symm.toAlgHom := by
  ext a
  have hmap : ∀ z : D.coordinateEqualizer ⊗[R] D.coordinateEqualizer,
      Algebra.TensorProduct.map (εᴰ) (AlgHom.id R D.coordinateEqualizer) z =
        (εᴰ).toLinearMap.rTensor D.coordinateEqualizer z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero =>
        (try simp) <;> first
          | exact (map_zero _).trans (map_zero _).symm
          | exact map_zero _
          | rfl
    | tmul x y => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  change Algebra.TensorProduct.map (εᴰ) (AlgHom.id R D.coordinateEqualizer)
      (Δᴰ a) = _
  rw [hmap, descendedComul_rTensor_counit]
  rfl

/-- The algebra-homomorphism form of the right counit identity. -/
theorem descendedComul_counit_right :
    (Algebra.TensorProduct.map (AlgHom.id R D.coordinateEqualizer) (εᴰ)).comp
        (Δᴰ) =
      (Algebra.TensorProduct.rid R R D.coordinateEqualizer).symm.toAlgHom := by
  ext a
  have hmap : ∀ z : D.coordinateEqualizer ⊗[R] D.coordinateEqualizer,
      Algebra.TensorProduct.map (AlgHom.id R D.coordinateEqualizer) (εᴰ) z =
        (εᴰ).toLinearMap.lTensor D.coordinateEqualizer z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero =>
        (try simp) <;> first
          | exact (map_zero _).trans (map_zero _).symm
          | exact map_zero _
          | rfl
    | tmul x y => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  change Algebra.TensorProduct.map (AlgHom.id R D.coordinateEqualizer) (εᴰ)
      (Δᴰ a) = _
  rw [hmap, descendedComul_lTensor_counit]
  rfl

/-- The two `assoc` isomorphisms of the triple tensor power agree. -/
private theorem algAssoc_apply_eq
    (w : (D.coordinateEqualizer ⊗[R] D.coordinateEqualizer) ⊗[R]
      D.coordinateEqualizer) :
    (Algebra.TensorProduct.assoc R R R D.coordinateEqualizer
        D.coordinateEqualizer D.coordinateEqualizer) w =
      TensorProduct.assoc R D.coordinateEqualizer D.coordinateEqualizer
        D.coordinateEqualizer w := by
  have key :
      (Algebra.TensorProduct.assoc R R R D.coordinateEqualizer
          D.coordinateEqualizer D.coordinateEqualizer).toLinearMap =
        (TensorProduct.assoc R D.coordinateEqualizer D.coordinateEqualizer
          D.coordinateEqualizer).toLinearMap := by
    apply TensorProduct.ext_threefold
    intro a b c
    rfl
  have := LinearMap.congr_fun key w
  simpa only [AlgEquiv.toLinearMap_apply, LinearEquiv.coe_coe] using! this

/-- Tensoring the descended comultiplication into the first factor agrees
with the linear `rTensor`. -/
private theorem algMap_comul_id_apply
    (z : D.coordinateEqualizer ⊗[R] D.coordinateEqualizer) :
    Algebra.TensorProduct.map (Δᴰ) (AlgHom.id R D.coordinateEqualizer) z =
      (Δᴰ).toLinearMap.rTensor D.coordinateEqualizer z := by
  induction z using TensorProduct.induction_on with
  | zero =>
      (try simp) <;> first
        | exact (map_zero _).trans (map_zero _).symm
        | exact map_zero _
        | rfl
  | tmul x y => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Tensoring the descended comultiplication into the second factor agrees
with the linear `lTensor`. -/
private theorem algMap_id_comul_apply
    (z : D.coordinateEqualizer ⊗[R] D.coordinateEqualizer) :
    Algebra.TensorProduct.map (AlgHom.id R D.coordinateEqualizer) (Δᴰ) z =
      (Δᴰ).toLinearMap.lTensor D.coordinateEqualizer z := by
  induction z using TensorProduct.induction_on with
  | zero =>
      (try simp) <;> first
        | exact (map_zero _).trans (map_zero _).symm
        | exact map_zero _
        | rfl
  | tmul x y => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The algebra-homomorphism form of coassociativity, as required by
`Bialgebra.ofAlgHom`.  Coassociativity itself is the already proved
`descendedComul_coassoc_of_coordinate_flat`. -/
theorem descendedComul_coassoc_algHom [Module.Flat R D.coordinateEqualizer] :
    (Algebra.TensorProduct.assoc R R R D.coordinateEqualizer
          D.coordinateEqualizer D.coordinateEqualizer).toAlgHom.comp
        ((Algebra.TensorProduct.map (Δᴰ)
          (AlgHom.id R D.coordinateEqualizer)).comp (Δᴰ)) =
      (Algebra.TensorProduct.map (AlgHom.id R D.coordinateEqualizer)
        (Δᴰ)).comp (Δᴰ) := by
  refine AlgHom.ext fun a => ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply,
    AlgEquiv.toAlgHom_apply, algMap_comul_id_apply, algAssoc_apply_eq,
    algMap_id_comul_apply]
  exact descendedComul_coassoc_of_coordinate_flat
    O π hπ R₀ R M₀ G Chart I h D hΔ a

/-- **The descended bialgebra.**  All three structure equations are proved
above from the constructed chart operations. -/
noncomputable def descendedBialgebra [Module.Flat R D.coordinateEqualizer] :
    Bialgebra R D.coordinateEqualizer :=
  Bialgebra.ofAlgHom (Δᴰ) (εᴰ)
    (descendedComul_coassoc_algHom O π hπ R₀ R M₀ G Chart I h D hΔ)
    (descendedComul_counit_left O π hπ R₀ R M₀ G Chart I h D hε hΔ)
    (descendedComul_counit_right O π hπ R₀ R M₀ G Chart I h D hε hΔ)

variable (hS : AntipodeOverlapCompatibility O π hπ R₀ R M₀ G Chart I h D)

/-- **The descended Hopf algebra.**  The antipode is the coordinatewise
native antipode and both antipode identities are the ones proved in
`AE3QuotientHopfLaws`. -/
noncomputable def descendedHopfAlgebra [Module.Flat R D.coordinateEqualizer] :
    HopfAlgebra R D.coordinateEqualizer := by
  letI : Bialgebra R D.coordinateEqualizer :=
    descendedBialgebra O π hπ R₀ R M₀ G Chart I h D hε hΔ
  exact
    { antipode := descendedAntipode O π hπ R₀ R M₀ G Chart I h D hS
      mul_antipode_rTensor_comul := by
        refine LinearMap.ext fun a => ?_
        exact descended_mul_antipode_rTensor_comul_apply
          O π hπ R₀ R M₀ G Chart I h D hε hS hΔ a
      mul_antipode_lTensor_comul := by
        refine LinearMap.ext fun a => ?_
        exact descended_mul_antipode_lTensor_comul_apply
          O π hπ R₀ R M₀ G Chart I h D hε hS hΔ a }

/-- **The descended affine group over the global base.**  Its coordinate
algebra is the actual two-chart coordinate equalizer, its Hopf structure is
descended from the two quotient charts, and its finite type is the proved
pullback finiteness.  No effectivity predicate and no Hopf structure on the
equalizer is a hypothesis. -/
noncomputable def descendedAffineGroup [Module.Flat R D.coordinateEqualizer] :
    AffineGroupHopf R where
  Coord := D.coordinateEqualizer
  hopfCoord := descendedHopfAlgebra O π hπ R₀ R M₀ G Chart I h D hε hΔ hS
  finiteTypeCoord := D.coordinateEqualizer_finiteType O π hπ R₀ R M₀ G Chart I h

/-- Counit overlap compatibility is not an assumption: it is derived from the
constructed restriction maps. -/
theorem counitOverlapCompatibility_proved :
    CounitOverlapCompatibility O π hπ R₀ R M₀ G Chart I h D :=
  counitOverlapCompatibility_of_restrictions O π hπ R₀ R M₀ G Chart I h D
    (restrictionCounitCompatibility O π hπ R₀ R M₀ G Chart I h D)

/-- Antipode overlap compatibility is not an assumption either. -/
theorem antipodeOverlapCompatibility_proved :
    AntipodeOverlapCompatibility O π hπ R₀ R M₀ G Chart I h D :=
  antipodeOverlapCompatibility_of_restrictions O π hπ R₀ R M₀ G Chart I h D
    (restrictionAntipodeCompatibility O π hπ R₀ R M₀ G Chart I h D)

/-- **The descended affine group, with flatness of the constructed coordinate
equalizer as the sole hypothesis.**  Counit and antipode overlap compatibility
are theorems, and tensor effectivity comes from represented Milnor patching. -/
noncomputable def descendedAffineGroupOfFlat
    [Module.Flat R D.coordinateEqualizer] : AffineGroupHopf R :=
  descendedAffineGroup O π hπ R₀ R M₀ G Chart I h D
    (counitOverlapCompatibility_proved O π hπ R₀ R M₀ G Chart I h D)
    (tensorEffectivity_of_flat O π hπ R₀ R M₀ G Chart I h D)
    (antipodeOverlapCompatibility_proved O π hπ R₀ R M₀ G Chart I h D)

/-- The coordinate algebra of the descended affine group is precisely the
constructed two-chart coordinate equalizer. -/
theorem descendedAffineGroupOfFlat_coord
    [Module.Flat R D.coordinateEqualizer] :
    (descendedAffineGroupOfFlat O π hπ R₀ R M₀ G Chart I h D).Coord =
      D.coordinateEqualizer := rfl

/-- Projectivity of the constructed coordinate equalizer is a standard
sufficient criterion for the descended affine group. -/
noncomputable def descendedAffineGroupOfProjective
    [Module.Projective R D.coordinateEqualizer] : AffineGroupHopf R := by
  letI : Module.Flat R D.coordinateEqualizer := Module.Flat.of_projective
  exact descendedAffineGroupOfFlat O π hπ R₀ R M₀ G Chart I h D

/-- Smoothness of the constructed coordinate equalizer over the global base
is the standard geometric criterion for the descended affine group. -/
noncomputable def descendedAffineGroupOfSmooth
    (hsmooth : Algebra.Smooth R D.coordinateEqualizer) : AffineGroupHopf R := by
  letI : Algebra.Smooth R D.coordinateEqualizer := hsmooth
  letI : Module.Flat R D.coordinateEqualizer :=
    Algebra.Smooth.flat R D.coordinateEqualizer
  exact descendedAffineGroupOfFlat O π hπ R₀ R M₀ G Chart I h D

/-- **A root-built principal-open cover of the constructed coordinate
equalizer suffices.**  This is the fully geometric form of quotient-indexed
affine-group effectivity: no algebraic hypothesis at all is supplied, only an
actual root/big-cell principal cover of the equalizer. -/
noncomputable def descendedAffineGroupOfRootBigCellPrincipalCover
    {p q : ℕ} {n : Type u} [Fintype n] [DecidableEq n]
    (rootData : AE3NormalizedRootRecoveryData p q R n)
    (bigCell : SGA3RepresentedBigCellData rootData)
    [Algebra.FinitePresentation R D.coordinateEqualizer]
    (cover : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.coordinateEqualizer rootData bigCell) : AffineGroupHopf R :=
  descendedAffineGroupOfSmooth O π hπ R₀ R M₀ G Chart I h D cover.smooth

/-- The root-cover constructor with the finite-type hypothesis already
available from the concrete two-chart pullback.  Over the noetherian base,
finite type supplies the finite-presentation instance required by the
principal-open smoothness theorem. -/
noncomputable def descendedAffineGroupOfRootBigCellPrincipalCoverOfFiniteType
    {p q : ℕ} {n : Type u} [Fintype n] [DecidableEq n]
    (rootData : AE3NormalizedRootRecoveryData p q R n)
    (bigCell : SGA3RepresentedBigCellData rootData)
    (cover : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.coordinateEqualizer rootData bigCell)
    : AffineGroupHopf R := by
  letI : Algebra.FiniteType R D.coordinateEqualizer :=
    D.coordinateEqualizer_finiteType O π hπ R₀ R M₀ G Chart I h
  letI : Algebra.FinitePresentation R D.coordinateEqualizer :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact descendedAffineGroupOfRootBigCellPrincipalCover
    O π hπ R₀ R M₀ G Chart I h D rootData bigCell cover

section ChartRestriction

variable [Module.Flat R D.coordinateEqualizer]

local notation "Gᴰ" => descendedAffineGroupOfFlat O π hπ R₀ R M₀ G Chart I h D

/-- The comultiplication of the descended affine group is the descended
comultiplication of the coordinate equalizer. -/
theorem descendedAffineGroupOfFlat_comulAlgHom_apply
    (a : D.coordinateEqualizer) :
    (Gᴰ).comulAlgHom a =
      descendedComulAlgHom O π hπ R₀ R M₀ G Chart I h D
        (tensorEffectivity_of_flat O π hπ R₀ R M₀ G Chart I h D) a := rfl

/-- The counit of the descended affine group is the descended counit. -/
theorem descendedAffineGroupOfFlat_counitAlgHom_apply
    (a : D.coordinateEqualizer) :
    (Gᴰ).counitAlgHom a =
      descendedCounitAlgHom O π hπ R₀ R M₀ G Chart I h D
        (counitOverlapCompatibility_proved O π hπ R₀ R M₀ G Chart I h D) a := rfl

/-- The antipode of the descended affine group is the descended antipode. -/
theorem descendedAffineGroupOfFlat_antipode_apply
    (a : D.coordinateEqualizer) :
    (Gᴰ).antipode a =
      descendedAntipode O π hπ R₀ R M₀ G Chart I h D
        (antipodeOverlapCompatibility_proved O π hπ R₀ R M₀ G Chart I h D) a := rfl

/-- **Chart restriction of the group law.**  Evaluating the descended
comultiplication on a chart gives the native comultiplication of the component
group over that chart's quotient base. -/
theorem tensorEvaluation_descendedAffineGroupOfFlat_comul
    (a : D.coordinateEqualizer) (s : Side) :
    TEᶜ s ((Gᴰ).comulAlgHom a) =
      chartComul O π hπ R₀ R M₀ G Chart I h D s (evᶜ s a) := by
  rw [descendedAffineGroupOfFlat_comulAlgHom_apply]
  exact tensorEvaluation_descendedComulAlgHom O π hπ R₀ R M₀ G Chart I h D _ a s

/-- **Chart restriction of the identity section.**  The descended counit maps
to the native chart counit under the quotient map of bases. -/
theorem chartBaseMap_descendedAffineGroupOfFlat_counit
    (a : D.coordinateEqualizer) (s : Side) :
    qᶜ s ((Gᴰ).counitAlgHom a) = εᶜ s (evᶜ s a) := by
  rw [descendedAffineGroupOfFlat_counitAlgHom_apply]
  exact quotient_counit_descendedCounit O π hπ R₀ R M₀ G Chart I h D _ a s

/-- **Chart restriction of inversion.**  Chart evaluation intertwines the
descended antipode with the native chart antipode. -/
theorem chartEvaluation_descendedAffineGroupOfFlat_antipode
    (a : D.coordinateEqualizer) (s : Side) :
    evᶜ s ((Gᴰ).antipode a) =
      chartAntipode O π hπ R₀ R M₀ G Chart I h D s (evᶜ s a) := by
  rw [descendedAffineGroupOfFlat_antipode_apply]
  exact chartEvaluation_descendedAntipode O π hπ R₀ R M₀ G Chart I h D _ a s

end ChartRestriction

section ChartBaseChange

/-- **The descended coordinate algebra base-changes to the chart coordinate
algebra.**  The canonical comparison along the quotient of bases is an
isomorphism of algebras over the chart base.  No hypothesis is used: this is
the represented Milnor-patching theorem. -/
noncomputable def chartCoordinateBaseChangeEquiv (s : Side) :
    Sᶜ s ⊗[R] D.coordinateEqualizer ≃ₐ[Sᶜ s] Bᶜ s :=
  AlgEquiv.ofBijective
    (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D s)
    (by
      obtain ⟨hleft, hright⟩ :=
        D.nativeCoordinateComparisons_bijective O π hπ R₀ R M₀ G Chart I h
      cases s with
      | left => exact hleft
      | right => exact hright)

@[simp]
theorem chartCoordinateBaseChangeEquiv_apply (s : Side)
    (w : Sᶜ s ⊗[R] D.coordinateEqualizer) :
    chartCoordinateBaseChangeEquiv O π hπ R₀ R M₀ G Chart I h D s w =
      nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D s w := rfl

local notation "εᴾ" =>
  descendedCounitAlgHom O π hπ R₀ R M₀ G Chart I h D
    (counitOverlapCompatibility_proved O π hπ R₀ R M₀ G Chart I h D)

local notation "Sᴾ" =>
  descendedAntipode O π hπ R₀ R M₀ G Chart I h D
    (antipodeOverlapCompatibility_proved O π hπ R₀ R M₀ G Chart I h D)

/-- **The identity section base-changes to the chart identity section.** -/
theorem chartCounit_nativeCoordinateComparison (s : Side)
    (w : Sᶜ s ⊗[R] D.coordinateEqualizer) :
    εᶜ s (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D s w) =
      TensorProduct.rid R (Sᶜ s) ((εᴾ).toLinearMap.lTensor (Sᶜ s) w) := by
  induction w using TensorProduct.induction_on with
  | zero =>
      (try simp) <;> first
        | exact (map_zero _).trans (map_zero _).symm
        | exact map_zero _
        | rfl
  | tmul r a =>
      rw [nativeCoordinateComparison_tmul, map_mul, AlgHom.commutes,
        LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
      rw [AlgHom.toLinearMap_apply, Algebra.smul_def,
        ← chartBaseMap_eq_algebraMap O π hπ R₀ R M₀ G Chart I h D s,
        quotient_counit_descendedCounit]
      exact mul_comm _ _
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- **Inversion base-changes to chart inversion.** -/
theorem chartAntipode_nativeCoordinateComparison (s : Side)
    (w : Sᶜ s ⊗[R] D.coordinateEqualizer) :
    chartAntipode O π hπ R₀ R M₀ G Chart I h D s
        (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D s w) =
      nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D s
        ((Sᴾ).lTensor (Sᶜ s) w) := by
  induction w using TensorProduct.induction_on with
  | zero =>
      (try simp) <;> first
        | exact (map_zero _).trans (map_zero _).symm
        | exact map_zero _
        | rfl
  | tmul r a =>
      rw [nativeCoordinateComparison_tmul, LinearMap.lTensor_tmul,
        nativeCoordinateComparison_tmul, chartEvaluation_descendedAntipode]
      rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

variable [Module.Flat R D.coordinateEqualizer]

local notation "Δᴾ" =>
  descendedComulAlgHom O π hπ R₀ R M₀ G Chart I h D
    (tensorEffectivity_of_flat O π hπ R₀ R M₀ G Chart I h D)

/-- **The group law base-changes to the chart group law.**  Together with the
two statements above and `chartCoordinateBaseChangeEquiv`, this says that the
descended affine group over the global base restricts on each chart to the
given component group over that chart's quotient base. -/
theorem nativeTensorComparison_lTensor_descendedComul (s : Side)
    (w : Sᶜ s ⊗[R] D.coordinateEqualizer) :
    nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D s
        ((Δᴾ).toLinearMap.lTensor (Sᶜ s) w) =
      chartComul O π hπ R₀ R M₀ G Chart I h D s
        (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D s w) := by
  induction w using TensorProduct.induction_on with
  | zero =>
      (try simp) <;> first
        | exact (map_zero _).trans (map_zero _).symm
        | exact map_zero _
        | rfl
  | tmul r a =>
      rw [LinearMap.lTensor_tmul, nativeTensorComparison_tmul',
        nativeCoordinateComparison_tmul, map_mul, AlgHom.commutes,
        AlgHom.toLinearMap_apply, tensorEvaluation_descendedComulAlgHom]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

end ChartBaseChange

section Uniqueness

/-- The two chart quotient maps are jointly injective on the global base:
this is the exhaustive two-component intersection equation. -/
theorem chartBaseMap_jointlyInjective {r r' : R}
    (hr : ∀ s : Side, qᶜ s r = qᶜ s r') : r = r' := by
  have hL : r - r' ∈ I.ideal D.left := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact hr Side.left
  have hR : r - r' ∈ I.ideal D.right := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact hr Side.right
  have hsub : r - r' ∈ I.ideal D.left ⊓ I.ideal D.right := ⟨hL, hR⟩
  rw [I.selected_inf_eq_bot D.left D.right D.exhaustive] at hsub
  exact sub_eq_zero.mp hsub

/-- **Uniqueness of the descended identity section.**  An algebra map to the
global base restricting to the two native chart counits is unique. -/
theorem descendedCounit_unique
    {ε₁ ε₂ : D.coordinateEqualizer →ₐ[R] R}
    (h₁ : ∀ (a : D.coordinateEqualizer) (s : Side),
      qᶜ s (ε₁ a) = εᶜ s (evᶜ s a))
    (h₂ : ∀ (a : D.coordinateEqualizer) (s : Side),
      qᶜ s (ε₂ a) = εᶜ s (evᶜ s a)) : ε₁ = ε₂ :=
  AlgHom.ext fun a =>
    chartBaseMap_jointlyInjective O π hπ R₀ R M₀ G Chart I h D
      fun s => (h₁ a s).trans (h₂ a s).symm

/-- **Uniqueness of the descended inversion.**  A linear map on the equalizer
restricting to the two native chart antipodes is unique. -/
theorem descendedAntipode_unique
    {S₁ S₂ : D.coordinateEqualizer →ₗ[R] D.coordinateEqualizer}
    (h₁ : ∀ (a : D.coordinateEqualizer) (s : Side),
      evᶜ s (S₁ a) = chartAntipode O π hπ R₀ R M₀ G Chart I h D s (evᶜ s a))
    (h₂ : ∀ (a : D.coordinateEqualizer) (s : Side),
      evᶜ s (S₂ a) = chartAntipode O π hπ R₀ R M₀ G Chart I h D s (evᶜ s a)) :
    S₁ = S₂ :=
  LinearMap.ext fun a =>
    chartEvaluations_jointlyInjective O π hπ R₀ R M₀ G Chart I h D
      fun s => (h₁ a s).trans (h₂ a s).symm

/-- **Uniqueness of the descended group law.**  An algebra map to the global
tensor square restricting to the two native chart comultiplications is
unique. -/
theorem descendedComul_unique [Module.Flat R D.coordinateEqualizer]
    {Δ₁ Δ₂ : D.coordinateEqualizer →ₐ[R]
      D.coordinateEqualizer ⊗[R] D.coordinateEqualizer}
    (h₁ : ∀ (a : D.coordinateEqualizer) (s : Side),
      TEᶜ s (Δ₁ a) = chartComul O π hπ R₀ R M₀ G Chart I h D s (evᶜ s a))
    (h₂ : ∀ (a : D.coordinateEqualizer) (s : Side),
      TEᶜ s (Δ₂ a) = chartComul O π hπ R₀ R M₀ G Chart I h D s (evᶜ s a)) :
    Δ₁ = Δ₂ := by
  refine AlgHom.ext fun a => ?_
  obtain ⟨_, _, huniq⟩ :=
    tensorEffectivity_of_flat O π hπ R₀ R M₀ G Chart I h D a
  rw [huniq _ (h₁ a), huniq _ (h₂ a)]

end Uniqueness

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

local notation "Sᶜ" => chartBase O π hπ R₀ R M₀ G Chart I h D
local notation "Bᶜ" => chartCoord O π hπ R₀ R M₀ G Chart I h D
local notation "qC" => chartBaseMap O π hπ R₀ R M₀ G Chart I h D
local notation "evC" => chartEvaluation O π hπ R₀ R M₀ G Chart I h D
local notation "εᶜ" => chartCounit O π hπ R₀ R M₀ G Chart I h D
local notation "TEᶜ" =>
  CrossBaseTensorDescent.tensorEvaluation
    Sᶜ Bᶜ D.coordinateEqualizer qC evC

/-- Reduced chart evaluation is semilinear along the actual quotient map of
bases. -/
theorem chartEvaluation_smul (r : R) (x : D.coordinateEqualizer) (s : Side) :
    evC s (r • x) = qC s r • evC s x := by
  change evC s (algebraMap R D.coordinateEqualizer r * x) = _
  rw [map_mul, (evC s).commutes, Algebra.smul_def]

variable (hε : CounitOverlapCompatibility O π hπ R₀ R M₀ G Chart I h D)

local notation "εᴰ" => descendedCounitAlgHom O π hπ R₀ R M₀ G Chart I h D hε

/-- Reduced evaluation commutes with contracting the descended counit in the
first tensor factor. -/
theorem chartEvaluation_lid_rTensor_descendedCounit
    (z : D.coordinateEqualizer ⊗[R] D.coordinateEqualizer) (s : Side) :
    evC s (TensorProduct.lid R D.coordinateEqualizer
        ((εᴰ).toLinearMap.rTensor D.coordinateEqualizer z)) =
      TensorProduct.lid (Sᶜ s) (Bᶜ s)
        ((εᶜ s).toLinearMap.rTensor (Bᶜ s) (TEᶜ s z)) := by
  induction z using TensorProduct.induction_on with
  | zero =>
      (try simp) <;> first
        | exact (map_zero _).trans (map_zero _).symm
        | exact map_zero _
        | rfl
  | tmul a b =>
      rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
        CrossBaseTensorDescent.tensorEvaluation_tmul, LinearMap.rTensor_tmul,
        TensorProduct.lid_tmul, chartEvaluation_smul]
      simp only [AlgHom.toLinearMap_apply, quotient_counit_descendedCounit]
  | add x y hx hy =>
      rw [map_add, map_add, map_add, map_add, map_add, map_add, hx, hy]

/-- Reduced evaluation commutes with contracting the descended counit in the
second tensor factor. -/
theorem chartEvaluation_rid_lTensor_descendedCounit
    (z : D.coordinateEqualizer ⊗[R] D.coordinateEqualizer) (s : Side) :
    evC s (TensorProduct.rid R D.coordinateEqualizer
        ((εᴰ).toLinearMap.lTensor D.coordinateEqualizer z)) =
      TensorProduct.rid (Sᶜ s) (Bᶜ s)
        ((εᶜ s).toLinearMap.lTensor (Bᶜ s) (TEᶜ s z)) := by
  induction z using TensorProduct.induction_on with
  | zero =>
      (try simp) <;> first
        | exact (map_zero _).trans (map_zero _).symm
        | exact map_zero _
        | rfl
  | tmul a b =>
      rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
        CrossBaseTensorDescent.tensorEvaluation_tmul, LinearMap.lTensor_tmul,
        TensorProduct.rid_tmul, chartEvaluation_smul]
      simp only [AlgHom.toLinearMap_apply, quotient_counit_descendedCounit]
  | add x y hx hy =>
      rw [map_add, map_add, map_add, map_add, map_add, map_add, hx, hy]

variable (hΔ : TensorEffectivity O π hπ R₀ R M₀ G Chart I h D)

local notation "Δᴰ" => descendedComulAlgHom O π hπ R₀ R M₀ G Chart I h D hΔ

/-- The left counit identity for the reduced descended operations. -/
theorem descendedComul_rTensor_counit (a : D.coordinateEqualizer) :
    (εᴰ).toLinearMap.rTensor D.coordinateEqualizer (Δᴰ a) =
      (1 : R) ⊗ₜ[R] a := by
  have key : TensorProduct.lid R D.coordinateEqualizer
      ((εᴰ).toLinearMap.rTensor D.coordinateEqualizer (Δᴰ a)) = a := by
    apply chartEvaluations_jointlyInjective O π hπ R₀ R M₀ G Chart I h D
    intro s
    rw [chartEvaluation_lid_rTensor_descendedCounit,
      tensorEvaluation_descendedComulAlgHom]
    have hchart :
        (εᶜ s).toLinearMap.rTensor (Bᶜ s)
            (chartComul O π hπ R₀ R M₀ G Chart I h D s (evC s a)) =
          (1 : Sᶜ s) ⊗ₜ[Sᶜ s] evC s a := by
      cases s with
      | left =>
          simpa only [chartBase, chartCoord, chartComul, chartCounit,
            AffineGroupHopf.comulAlgHom, AffineGroupHopf.counitAlgHom,
            Bialgebra.comulAlgHom, Bialgebra.counitAlgHom] using!
            (Coalgebra.rTensor_counit_comul
              (R := componentBase I.ideal D.left)
              (A := D.leftGroup.Coord)
              (evC QuotientIndexedTwoChartDiagram.Side.left a))
      | right =>
          simpa only [chartBase, chartCoord, chartComul, chartCounit,
            AffineGroupHopf.comulAlgHom, AffineGroupHopf.counitAlgHom,
            Bialgebra.comulAlgHom, Bialgebra.counitAlgHom] using!
            (Coalgebra.rTensor_counit_comul
              (R := componentBase I.ideal D.right)
              (A := D.rightGroup.Coord)
              (evC QuotientIndexedTwoChartDiagram.Side.right a))
    rw [hchart, TensorProduct.lid_tmul, one_smul]
  calc
    (εᴰ).toLinearMap.rTensor D.coordinateEqualizer (Δᴰ a)
        = (TensorProduct.lid R D.coordinateEqualizer).symm
            (TensorProduct.lid R D.coordinateEqualizer
              ((εᴰ).toLinearMap.rTensor D.coordinateEqualizer (Δᴰ a))) :=
          ((TensorProduct.lid R D.coordinateEqualizer).symm_apply_apply _).symm
    _ = (TensorProduct.lid R D.coordinateEqualizer).symm a := by rw [key]
    _ = (1 : R) ⊗ₜ[R] a := rfl

/-- The right counit identity for the reduced descended operations. -/
theorem descendedComul_lTensor_counit (a : D.coordinateEqualizer) :
    (εᴰ).toLinearMap.lTensor D.coordinateEqualizer (Δᴰ a) =
      a ⊗ₜ[R] (1 : R) := by
  have key : TensorProduct.rid R D.coordinateEqualizer
      ((εᴰ).toLinearMap.lTensor D.coordinateEqualizer (Δᴰ a)) = a := by
    apply chartEvaluations_jointlyInjective O π hπ R₀ R M₀ G Chart I h D
    intro s
    rw [chartEvaluation_rid_lTensor_descendedCounit,
      tensorEvaluation_descendedComulAlgHom]
    have hchart :
        (εᶜ s).toLinearMap.lTensor (Bᶜ s)
            (chartComul O π hπ R₀ R M₀ G Chart I h D s (evC s a)) =
          evC s a ⊗ₜ[Sᶜ s] (1 : Sᶜ s) := by
      cases s with
      | left =>
          simpa only [chartBase, chartCoord, chartComul, chartCounit,
            AffineGroupHopf.comulAlgHom, AffineGroupHopf.counitAlgHom,
            Bialgebra.comulAlgHom, Bialgebra.counitAlgHom] using!
            (Coalgebra.lTensor_counit_comul
              (R := componentBase I.ideal D.left)
              (A := D.leftGroup.Coord)
              (evC QuotientIndexedTwoChartDiagram.Side.left a))
      | right =>
          simpa only [chartBase, chartCoord, chartComul, chartCounit,
            AffineGroupHopf.comulAlgHom, AffineGroupHopf.counitAlgHom,
            Bialgebra.comulAlgHom, Bialgebra.counitAlgHom] using!
            (Coalgebra.lTensor_counit_comul
              (R := componentBase I.ideal D.right)
              (A := D.rightGroup.Coord)
              (evC QuotientIndexedTwoChartDiagram.Side.right a))
    rw [hchart, TensorProduct.rid_tmul, one_smul]
  calc
    (εᴰ).toLinearMap.lTensor D.coordinateEqualizer (Δᴰ a)
        = (TensorProduct.rid R D.coordinateEqualizer).symm
            (TensorProduct.rid R D.coordinateEqualizer
              ((εᴰ).toLinearMap.lTensor D.coordinateEqualizer (Δᴰ a))) :=
          ((TensorProduct.rid R D.coordinateEqualizer).symm_apply_apply _).symm
    _ = (TensorProduct.rid R D.coordinateEqualizer).symm a := by rw [key]
    _ = a ⊗ₜ[R] (1 : R) := rfl

/-- The algebra-homomorphism form of the reduced left counit identity. -/
theorem descendedComul_counit_left :
    (Algebra.TensorProduct.map (εᴰ) (AlgHom.id R D.coordinateEqualizer)).comp
        (Δᴰ) =
      (Algebra.TensorProduct.lid R D.coordinateEqualizer).symm.toAlgHom := by
  ext a
  have hmap : ∀ z : D.coordinateEqualizer ⊗[R] D.coordinateEqualizer,
      Algebra.TensorProduct.map (εᴰ) (AlgHom.id R D.coordinateEqualizer) z =
        (εᴰ).toLinearMap.rTensor D.coordinateEqualizer z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero =>
        (try simp) <;> first
          | exact (map_zero _).trans (map_zero _).symm
          | exact map_zero _
          | rfl
    | tmul x y => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  change Algebra.TensorProduct.map (εᴰ) (AlgHom.id R D.coordinateEqualizer)
      (Δᴰ a) = _
  rw [hmap, descendedComul_rTensor_counit]
  rfl

/-- The algebra-homomorphism form of the reduced right counit identity. -/
theorem descendedComul_counit_right :
    (Algebra.TensorProduct.map (AlgHom.id R D.coordinateEqualizer) (εᴰ)).comp
        (Δᴰ) =
      (Algebra.TensorProduct.rid R R D.coordinateEqualizer).symm.toAlgHom := by
  ext a
  have hmap : ∀ z : D.coordinateEqualizer ⊗[R] D.coordinateEqualizer,
      Algebra.TensorProduct.map (AlgHom.id R D.coordinateEqualizer) (εᴰ) z =
        (εᴰ).toLinearMap.lTensor D.coordinateEqualizer z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero =>
        (try simp) <;> first
          | exact (map_zero _).trans (map_zero _).symm
          | exact map_zero _
          | rfl
    | tmul x y => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  change Algebra.TensorProduct.map (AlgHom.id R D.coordinateEqualizer) (εᴰ)
      (Δᴰ a) = _
  rw [hmap, descendedComul_lTensor_counit]
  rfl

/-- The two `assoc` isomorphisms of the reduced triple tensor power agree. -/
private theorem algAssoc_apply_eq
    (w : (D.coordinateEqualizer ⊗[R] D.coordinateEqualizer) ⊗[R]
      D.coordinateEqualizer) :
    (Algebra.TensorProduct.assoc R R R D.coordinateEqualizer
        D.coordinateEqualizer D.coordinateEqualizer) w =
      TensorProduct.assoc R D.coordinateEqualizer D.coordinateEqualizer
        D.coordinateEqualizer w := by
  have key :
      (Algebra.TensorProduct.assoc R R R D.coordinateEqualizer
          D.coordinateEqualizer D.coordinateEqualizer).toLinearMap =
        (TensorProduct.assoc R D.coordinateEqualizer D.coordinateEqualizer
          D.coordinateEqualizer).toLinearMap := by
    apply TensorProduct.ext_threefold
    intro a b c
    rfl
  have := LinearMap.congr_fun key w
  simpa only [AlgEquiv.toLinearMap_apply, LinearEquiv.coe_coe] using! this

/-- Tensoring the reduced descended comultiplication into the first factor
agrees with the linear `rTensor`. -/
private theorem algMap_comul_id_apply
    (z : D.coordinateEqualizer ⊗[R] D.coordinateEqualizer) :
    Algebra.TensorProduct.map (Δᴰ) (AlgHom.id R D.coordinateEqualizer) z =
      (Δᴰ).toLinearMap.rTensor D.coordinateEqualizer z := by
  induction z using TensorProduct.induction_on with
  | zero =>
      (try simp) <;> first
        | exact (map_zero _).trans (map_zero _).symm
        | exact map_zero _
        | rfl
  | tmul x y => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Tensoring the reduced descended comultiplication into the second factor
agrees with the linear `lTensor`. -/
private theorem algMap_id_comul_apply
    (z : D.coordinateEqualizer ⊗[R] D.coordinateEqualizer) :
    Algebra.TensorProduct.map (AlgHom.id R D.coordinateEqualizer) (Δᴰ) z =
      (Δᴰ).toLinearMap.lTensor D.coordinateEqualizer z := by
  induction z using TensorProduct.induction_on with
  | zero =>
      (try simp) <;> first
        | exact (map_zero _).trans (map_zero _).symm
        | exact map_zero _
        | rfl
  | tmul x y => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The algebra-homomorphism form of reduced coassociativity. -/
theorem descendedComul_coassoc_algHom
    [Module.Flat R D.coordinateEqualizer]
    (hleft : Function.Injective
      (nativeRightTripleComparisonAdd O π hπ R₀ R M₀ G Chart I h D
        QuotientIndexedTwoChartDiagram.Side.left))
    (hright : Function.Injective
      (nativeRightTripleComparisonAdd O π hπ R₀ R M₀ G Chart I h D
        QuotientIndexedTwoChartDiagram.Side.right)) :
    (Algebra.TensorProduct.assoc R R R D.coordinateEqualizer
          D.coordinateEqualizer D.coordinateEqualizer).toAlgHom.comp
        ((Algebra.TensorProduct.map (Δᴰ)
          (AlgHom.id R D.coordinateEqualizer)).comp (Δᴰ)) =
      (Algebra.TensorProduct.map (AlgHom.id R D.coordinateEqualizer)
        (Δᴰ)).comp (Δᴰ) := by
  letI : Module.Flat R (D.coordinateEqualizer ⊗[R]
      (D.coordinateEqualizer ⊗[R] D.coordinateEqualizer)) :=
    rightTensorCube_flat O π hπ R₀ R M₀ G Chart I h D
  refine AlgHom.ext fun a => ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply,
    AlgEquiv.toAlgHom_apply, algMap_comul_id_apply, algAssoc_apply_eq,
    algMap_id_comul_apply]
  exact descendedComul_coassoc
    O π hπ R₀ R M₀ G Chart I h D hΔ hleft hright a

/-- The reduced descended bialgebra, with chart-comparison injectivity as the
remaining explicit boundary. -/
noncomputable def descendedBialgebra [Module.Flat R D.coordinateEqualizer]
    (hleft : Function.Injective
      (nativeRightTripleComparisonAdd O π hπ R₀ R M₀ G Chart I h D
        QuotientIndexedTwoChartDiagram.Side.left))
    (hright : Function.Injective
      (nativeRightTripleComparisonAdd O π hπ R₀ R M₀ G Chart I h D
        QuotientIndexedTwoChartDiagram.Side.right)) :
  Bialgebra R D.coordinateEqualizer :=
  Bialgebra.ofAlgHom (Δᴰ) (εᴰ)
    (descendedComul_coassoc_algHom O π hπ R₀ R M₀ G Chart I h D hΔ hleft hright)
    (descendedComul_counit_left O π hπ R₀ R M₀ G Chart I h D hε hΔ)
    (descendedComul_counit_right O π hπ R₀ R M₀ G Chart I h D hε hΔ)

variable (hS : AntipodeOverlapCompatibility O π hπ R₀ R M₀ G Chart I h D)

/-- The reduced descended Hopf algebra, with chart-comparison injectivity as
the remaining explicit boundary for coassociativity. -/
noncomputable def descendedHopfAlgebra [Module.Flat R D.coordinateEqualizer]
    (hleft : Function.Injective
      (nativeRightTripleComparisonAdd O π hπ R₀ R M₀ G Chart I h D
        QuotientIndexedTwoChartDiagram.Side.left))
    (hright : Function.Injective
      (nativeRightTripleComparisonAdd O π hπ R₀ R M₀ G Chart I h D
        QuotientIndexedTwoChartDiagram.Side.right)) :
    HopfAlgebra R D.coordinateEqualizer := by
  letI : Bialgebra R D.coordinateEqualizer :=
    descendedBialgebra O π hπ R₀ R M₀ G Chart I h D hε hΔ hleft hright
  exact
    { antipode := descendedAntipode O π hπ R₀ R M₀ G Chart I h D hS
      mul_antipode_rTensor_comul := by
        refine LinearMap.ext fun a => ?_
        exact descended_mul_antipode_rTensor_comul_apply
          O π hπ R₀ R M₀ G Chart I h D hε hS hΔ a
      mul_antipode_lTensor_comul := by
        refine LinearMap.ext fun a => ?_
        exact descended_mul_antipode_lTensor_comul_apply
          O π hπ R₀ R M₀ G Chart I h D hε hS hΔ a }

/- Counit overlap compatibility on the reduced route is derived from the
constructed reduced-path restriction maps. -/
theorem counitOverlapCompatibility_proved :
    CounitOverlapCompatibility O π hπ R₀ R M₀ G Chart I h D :=
  counitOverlapCompatibility_of_restrictions O π hπ R₀ R M₀ G Chart I h D
    (restrictionCounitCompatibility O π hπ R₀ R M₀ G Chart I h D)

/- Antipode overlap compatibility on the reduced route is likewise derived
from the constructed reduced-path restriction maps. -/
theorem antipodeOverlapCompatibility_proved :
    AntipodeOverlapCompatibility O π hπ R₀ R M₀ G Chart I h D :=
  antipodeOverlapCompatibility_of_restrictions O π hπ R₀ R M₀ G Chart I h D
    (restrictionAntipodeCompatibility O π hπ R₀ R M₀ G Chart I h D)

/- The reduced descended affine group over the global base.  The remaining
mathematical input is tensor effectivity; finite type and all chart-comparison
injectivity needed for coassociativity are proved from reduced Milnor patching. -/
noncomputable def descendedAffineGroup [Module.Flat R D.coordinateEqualizer]
    (hΔ : TensorEffectivity O π hπ R₀ R M₀ G Chart I h D) :
    AffineGroupHopf R :=
  let hε := counitOverlapCompatibility_proved O π hπ R₀ R M₀ G Chart I h D
  let hS := antipodeOverlapCompatibility_proved O π hπ R₀ R M₀ G Chart I h D
  let hcoord := D.nativeCoordinateComparisons_bijective O π hπ R₀ R M₀ G Chart I h
  let hleftTriple :=
    (nativeRightTripleComparisonAdd_bijective
      O π hπ R₀ R M₀ G Chart I h D
      QuotientIndexedTwoChartDiagram.Side.left hcoord.1).injective
  let hrightTriple :=
    (nativeRightTripleComparisonAdd_bijective
      O π hπ R₀ R M₀ G Chart I h D
      QuotientIndexedTwoChartDiagram.Side.right hcoord.2).injective
  { Coord := D.coordinateEqualizer
    hopfCoord :=
      descendedHopfAlgebra O π hπ R₀ R M₀ G Chart I h D
        hε hΔ hS hleftTriple hrightTriple
    finiteTypeCoord := D.coordinateEqualizer_finiteType O π hπ R₀ R M₀ G Chart I h }

/- The reduced descended affine group, with flatness of the constructed
coordinate equalizer as the sole remaining algebraic hypothesis. -/
noncomputable def descendedAffineGroupOfFlat
    [Module.Flat R D.coordinateEqualizer] : AffineGroupHopf R :=
  descendedAffineGroup O π hπ R₀ R M₀ G Chart I h D
    (tensorEffectivity_of_flat O π hπ R₀ R M₀ G Chart I h D)

/- The coordinate algebra of the reduced descended affine group is the
source-ordered reduced coordinate equalizer. -/
theorem descendedAffineGroupOfFlat_coord [Module.Flat R D.coordinateEqualizer] :
    (descendedAffineGroupOfFlat O π hπ R₀ R M₀ G Chart I h D).Coord =
      D.coordinateEqualizer := rfl

section ChartBaseChange

/- The reduced descended coordinate algebra base-changes to the actual chart
coordinate algebra.  This is the reduced-route analogue of the represented
Milnor-patching chart comparison, now backed by the proved reduced native
comparison bijectivity. -/
noncomputable def chartCoordinateBaseChangeEquiv (s : Side) :
    Sᶜ s ⊗[R] D.coordinateEqualizer ≃ₐ[Sᶜ s] Bᶜ s :=
  AlgEquiv.ofBijective
    (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D s)
    (by
      obtain ⟨hleft, hright⟩ :=
        D.nativeCoordinateComparisons_bijective O π hπ R₀ R M₀ G Chart I h
      cases s with
      | left => exact hleft
      | right => exact hright)

@[simp]
theorem chartCoordinateBaseChangeEquiv_apply (s : Side)
    (w : Sᶜ s ⊗[R] D.coordinateEqualizer) :
    chartCoordinateBaseChangeEquiv O π hπ R₀ R M₀ G Chart I h D s w =
      nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D s w := rfl

/- After a field-valued base change which factors through a chart base, the
descended coordinate fibre is identified with the corresponding chart-group
coordinate fibre. -/
noncomputable def chartFieldFiberEquiv (s : Side)
    (K : Type u) [Field K] [Algebra R K]
    [Algebra (Sᶜ s) K] [IsScalarTower R (Sᶜ s) K] :
    K ⊗[R] D.coordinateEqualizer ≃ₐ[K] K ⊗[Sᶜ s] Bᶜ s :=
  (Algebra.TensorProduct.cancelBaseChange R (Sᶜ s) K K
      D.coordinateEqualizer).symm.trans
    (Algebra.TensorProduct.congr (R := Sᶜ s) (S := K)
      (AlgEquiv.refl : K ≃ₐ[K] K)
      (chartCoordinateBaseChangeEquiv O π hπ R₀ R M₀ G Chart I h D s))

/- Left-chart specialization of `chartFieldFiberEquiv`, with the target
written over the actual component base. -/
noncomputable def leftFieldFiberEquiv
    (K : Type u) [Field K] [Algebra R K]
    [Algebra (componentBase I.ideal D.left) K]
    [IsScalarTower R (componentBase I.ideal D.left) K] :
    K ⊗[R] D.coordinateEqualizer ≃ₐ[K]
      K ⊗[componentBase I.ideal D.left] D.leftGroup.Coord := by
  letI : Algebra (Sᶜ QuotientIndexedTwoChartDiagram.Side.left) K := by
    change Algebra (componentBase I.ideal D.left) K
    infer_instance
  letI : IsScalarTower R (Sᶜ QuotientIndexedTwoChartDiagram.Side.left) K := by
    change IsScalarTower R (componentBase I.ideal D.left) K
    infer_instance
  change K ⊗[R] D.coordinateEqualizer ≃ₐ[K]
      K ⊗[Sᶜ QuotientIndexedTwoChartDiagram.Side.left]
        Bᶜ QuotientIndexedTwoChartDiagram.Side.left
  exact chartFieldFiberEquiv O π hπ R₀ R M₀ G Chart I h D
    QuotientIndexedTwoChartDiagram.Side.left K

/- Right-chart specialization of `chartFieldFiberEquiv`, with the target
written over the actual component base. -/
noncomputable def rightFieldFiberEquiv
    (K : Type u) [Field K] [Algebra R K]
    [Algebra (componentBase I.ideal D.right) K]
    [IsScalarTower R (componentBase I.ideal D.right) K] :
    K ⊗[R] D.coordinateEqualizer ≃ₐ[K]
      K ⊗[componentBase I.ideal D.right] D.rightGroup.Coord := by
  letI : Algebra (Sᶜ QuotientIndexedTwoChartDiagram.Side.right) K := by
    change Algebra (componentBase I.ideal D.right) K
    infer_instance
  letI : IsScalarTower R (Sᶜ QuotientIndexedTwoChartDiagram.Side.right) K := by
    change IsScalarTower R (componentBase I.ideal D.right) K
    infer_instance
  change K ⊗[R] D.coordinateEqualizer ≃ₐ[K]
      K ⊗[Sᶜ QuotientIndexedTwoChartDiagram.Side.right]
        Bᶜ QuotientIndexedTwoChartDiagram.Side.right
  exact chartFieldFiberEquiv O π hπ R₀ R M₀ G Chart I h D
    QuotientIndexedTwoChartDiagram.Side.right K

end ChartBaseChange

/- Smoothness of the actual reduced coordinate equalizer is exactly
smoothness of the reduced descended affine group. -/
theorem descendedAffineGroupOfFlat_isSmooth
    [Module.Flat R D.coordinateEqualizer]
    (hsmooth : Algebra.Smooth R D.coordinateEqualizer) :
    (descendedAffineGroupOfFlat O π hπ R₀ R M₀ G Chart I h D).IsSmooth := by
  change Algebra.Smooth R D.coordinateEqualizer
  exact hsmooth

/- The reduced descended affine group built from a smooth coordinate
equalizer. -/
noncomputable def descendedAffineGroupOfSmooth
    (hsmooth : Algebra.Smooth R D.coordinateEqualizer) : AffineGroupHopf R := by
  letI : Algebra.Smooth R D.coordinateEqualizer := hsmooth
  letI : Module.Flat R D.coordinateEqualizer :=
    Algebra.Smooth.flat R D.coordinateEqualizer
  exact descendedAffineGroupOfFlat O π hπ R₀ R M₀ G Chart I h D

/- A root-big-cell principal-open cover of the reduced coordinate equalizer
supplies the smooth descended affine group. -/
noncomputable def descendedAffineGroupOfRootBigCellPrincipalCover
    {p q : ℕ} {n : Type u} [Fintype n] [DecidableEq n]
    (rootData : AE3NormalizedRootRecoveryData p q R n)
    (bigCell : SGA3RepresentedBigCellData rootData)
    [Algebra.FinitePresentation R D.coordinateEqualizer]
    (cover : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.coordinateEqualizer rootData bigCell) : AffineGroupHopf R :=
  descendedAffineGroupOfSmooth O π hπ R₀ R M₀ G Chart I h D cover.smooth

/- Over the noetherian global base, the already-proved finite-type theorem for
the reduced equalizer supplies the finite-presentation hypothesis needed by
the root-big-cell principal-open smoothness theorem. -/
noncomputable def descendedAffineGroupOfRootBigCellPrincipalCoverOfFiniteType
    {p q : ℕ} {n : Type u} [Fintype n] [DecidableEq n]
    (rootData : AE3NormalizedRootRecoveryData p q R n)
    (bigCell : SGA3RepresentedBigCellData rootData)
    (cover : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.coordinateEqualizer rootData bigCell) : AffineGroupHopf R := by
  letI : Algebra.FiniteType R D.coordinateEqualizer :=
    D.coordinateEqualizer_finiteType O π hπ R₀ R M₀ G Chart I h
  letI : Algebra.FinitePresentation R D.coordinateEqualizer :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact descendedAffineGroupOfRootBigCellPrincipalCover
    O π hπ R₀ R M₀ G Chart I h D rootData bigCell cover

section ChartRestriction

variable [Module.Flat R D.coordinateEqualizer]

local notation "Gᴰ" => descendedAffineGroupOfFlat O π hπ R₀ R M₀ G Chart I h D

/- The reduced descended affine group's comultiplication is the descended
comultiplication of the reduced coordinate equalizer. -/
theorem descendedAffineGroupOfFlat_comulAlgHom_apply
    (a : D.coordinateEqualizer) :
    (Gᴰ).comulAlgHom a =
      descendedComulAlgHom O π hπ R₀ R M₀ G Chart I h D
        (tensorEffectivity_of_flat O π hπ R₀ R M₀ G Chart I h D) a := rfl

/- The reduced descended affine group's counit is the descended counit. -/
theorem descendedAffineGroupOfFlat_counitAlgHom_apply
    (a : D.coordinateEqualizer) :
    (Gᴰ).counitAlgHom a =
      descendedCounitAlgHom O π hπ R₀ R M₀ G Chart I h D
        (counitOverlapCompatibility_proved O π hπ R₀ R M₀ G Chart I h D) a := rfl

/- The reduced descended affine group's antipode is the descended antipode. -/
theorem descendedAffineGroupOfFlat_antipode_apply
    (a : D.coordinateEqualizer) :
    (Gᴰ).antipode a =
      descendedAntipode O π hπ R₀ R M₀ G Chart I h D
        (antipodeOverlapCompatibility_proved O π hπ R₀ R M₀ G Chart I h D) a := rfl

/- Evaluating the reduced descended group law on a chart gives the native
component-chart comultiplication. -/
theorem tensorEvaluation_descendedAffineGroupOfFlat_comul
    (a : D.coordinateEqualizer) (s : Side) :
    TEᶜ s ((Gᴰ).comulAlgHom a) =
      chartComul O π hπ R₀ R M₀ G Chart I h D s (evC s a) := by
  rw [descendedAffineGroupOfFlat_comulAlgHom_apply]
  exact tensorEvaluation_descendedComulAlgHom O π hπ R₀ R M₀ G Chart I h D _ a s

/- Evaluating the reduced descended identity section on a chart gives the
native chart counit after quotienting the base. -/
theorem chartBaseMap_descendedAffineGroupOfFlat_counit
    (a : D.coordinateEqualizer) (s : Side) :
    qC s ((Gᴰ).counitAlgHom a) = εᶜ s (evC s a) := by
  rw [descendedAffineGroupOfFlat_counitAlgHom_apply]
  exact quotient_counit_descendedCounit O π hπ R₀ R M₀ G Chart I h D _ a s

/- Evaluating the reduced descended inversion on a chart gives the native
component-chart antipode. -/
theorem chartEvaluation_descendedAffineGroupOfFlat_antipode
    (a : D.coordinateEqualizer) (s : Side) :
    evC s ((Gᴰ).antipode a) =
      chartAntipode O π hπ R₀ R M₀ G Chart I h D s (evC s a) := by
  rw [descendedAffineGroupOfFlat_antipode_apply]
  exact chartEvaluation_descendedAntipode O π hπ R₀ R M₀ G Chart I h D _ a s

end ChartRestriction

/- Quotient-indexed affine-group effectivity for the reduced two-chart
diagram.  Unlike `FiniteAffineAmalgamDiagram.AffineGroupDescentEffectivity`,
the local chart groups are not forced to become affine groups over `R`; they
remain over their source-correct quotient bases `R/I_left` and `R/I_right`.
The compatibility fields therefore use the chart base maps and tensor
evaluation maps proved for the quotient-indexed diagram. -/
structure QuotientIndexedAffineGroupDescentEffectivity where
  flat : Module.Flat R D.coordinateEqualizer
  chartComul_compat :
    letI : Module.Flat R D.coordinateEqualizer := flat
    ∀ (a : D.coordinateEqualizer) (s : Side),
    TEᶜ s
        ((descendedAffineGroupOfFlat O π hπ R₀ R M₀ G Chart I h D).comulAlgHom a) =
      chartComul O π hπ R₀ R M₀ G Chart I h D s (evC s a)
  chartCounit_compat :
    letI : Module.Flat R D.coordinateEqualizer := flat
    ∀ (a : D.coordinateEqualizer) (s : Side),
    qC s ((descendedAffineGroupOfFlat O π hπ R₀ R M₀ G Chart I h D).counitAlgHom a) =
      εᶜ s (evC s a)
  chartAntipode_compat :
    letI : Module.Flat R D.coordinateEqualizer := flat
    ∀ (a : D.coordinateEqualizer) (s : Side),
    evC s ((descendedAffineGroupOfFlat O π hπ R₀ R M₀ G Chart I h D).antipode a) =
      chartAntipode O π hπ R₀ R M₀ G Chart I h D s (evC s a)

namespace QuotientIndexedAffineGroupDescentEffectivity

/- The actual descended affine group represented by reduced quotient-indexed
effectivity. -/
noncomputable abbrev DescendedAffineGroup
    (E : QuotientIndexedAffineGroupDescentEffectivity
      O π hπ R₀ R M₀ G Chart I h D) :
    AffineGroupHopf R :=
  letI : Module.Flat R D.coordinateEqualizer := E.flat
  descendedAffineGroupOfFlat O π hπ R₀ R M₀ G Chart I h D

/- Its coordinate algebra is the reduced coordinate equalizer. -/
theorem descendedAffineGroup_coord
    (E : QuotientIndexedAffineGroupDescentEffectivity
      O π hπ R₀ R M₀ G Chart I h D) :
    E.DescendedAffineGroup.Coord = D.coordinateEqualizer := by
  cases E
  rfl

/- Smoothness of the actual reduced coordinate equalizer supplies smoothness
of the effectivized descended affine group. -/
theorem descendedAffineGroup_isSmooth
    (E : QuotientIndexedAffineGroupDescentEffectivity
      O π hπ R₀ R M₀ G Chart I h D)
    (hsmooth : Algebra.Smooth R D.coordinateEqualizer) :
    E.DescendedAffineGroup.IsSmooth := by
  rcases E with ⟨flat, _, _, _⟩
  letI : Module.Flat R D.coordinateEqualizer := flat
  exact descendedAffineGroupOfFlat_isSmooth O π hπ R₀ R M₀ G Chart I h D hsmooth

/- A root-big-cell principal-open cover of the reduced coordinate equalizer
supplies smoothness of the effectivized descended affine group. -/
theorem descendedAffineGroup_isSmooth_of_rootBigCellPrincipalCover
    (E : QuotientIndexedAffineGroupDescentEffectivity
      O π hπ R₀ R M₀ G Chart I h D)
    {p q : ℕ} {n : Type u} [Fintype n] [DecidableEq n]
    (rootData : AE3NormalizedRootRecoveryData p q R n)
    (bigCell : SGA3RepresentedBigCellData rootData)
    [Algebra.FinitePresentation R D.coordinateEqualizer]
    (cover : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.coordinateEqualizer rootData bigCell) :
    E.DescendedAffineGroup.IsSmooth :=
  E.descendedAffineGroup_isSmooth
    O π hπ R₀ R M₀ G Chart I h D cover.smooth

/- The finite-type reduced equalizer supplies the finite-presentation
hypothesis for root-big-cell principal-open smoothness over the noetherian
global base. -/
theorem descendedAffineGroup_isSmooth_of_rootBigCellPrincipalCoverOfFiniteType
    (E : QuotientIndexedAffineGroupDescentEffectivity
      O π hπ R₀ R M₀ G Chart I h D)
    {p q : ℕ} {n : Type u} [Fintype n] [DecidableEq n]
    (rootData : AE3NormalizedRootRecoveryData p q R n)
    (bigCell : SGA3RepresentedBigCellData rootData)
    (cover : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.coordinateEqualizer rootData bigCell) :
    E.DescendedAffineGroup.IsSmooth := by
  letI : Algebra.FiniteType R D.coordinateEqualizer :=
    D.coordinateEqualizer_finiteType O π hπ R₀ R M₀ G Chart I h
  letI : Algebra.FinitePresentation R D.coordinateEqualizer :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact E.descendedAffineGroup_isSmooth_of_rootBigCellPrincipalCover
    O π hπ R₀ R M₀ G Chart I h D rootData bigCell cover

end QuotientIndexedAffineGroupDescentEffectivity

/- The reduced quotient-indexed affine-group descent effectivity constructed
from the proved reduced Hopf descent and reduced Milnor flatness. -/
noncomputable def quotientIndexedAffineGroupDescentEffectivityOfFlat
    [Module.Flat R D.coordinateEqualizer] :
    QuotientIndexedAffineGroupDescentEffectivity O π hπ R₀ R M₀ G Chart I h D where
  flat := inferInstance
  chartComul_compat := by
    intro a s
    exact tensorEvaluation_descendedAffineGroupOfFlat_comul
      O π hπ R₀ R M₀ G Chart I h D a s
  chartCounit_compat := by
    intro a s
    simpa using!
      chartBaseMap_descendedAffineGroupOfFlat_counit
        O π hπ R₀ R M₀ G Chart I h D a s
  chartAntipode_compat := by
    intro a s
    simpa using!
      chartEvaluation_descendedAffineGroupOfFlat_antipode
        O π hπ R₀ R M₀ G Chart I h D a s

end AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram

end VasiuICM
