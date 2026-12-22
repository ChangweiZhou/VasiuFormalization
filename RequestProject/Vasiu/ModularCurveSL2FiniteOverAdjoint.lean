import RequestProject.Vasiu.GL2AdjointEntryFormulas
import RequestProject.Vasiu.ModularCurveSL2KernelCoordFinite

/-!
# `SL₂ → PGL₂` is a finite morphism of finite presentation

Informal source references.

* `Vasiu_integral_models_streamlined.tex`,
  `\begin{theorem}[Vasiu's abelian type]` (`thm:abelian-main`, §1.2) and
  `\begin{proposition}[Good Hodge cover]` (`prop:good-cover`, §6.3): both are
  stated in terms of a **central isogeny** `G₁^der → G^der`.  On the modular
  (type `A₁`) path this is
  `VasiuICM.ModularCurveToricTarget.standardCoverDerivedToAdjoint : SL₂ → PGL₂`,
  and the classical input asserting that it is a central isogeny is the premise
  `VasiuICM.ModularCurveToricTarget.SGA3StandardSL2AdjointCentralIsogeny`
  (SGA 3, Exposé XXII, Proposition 4.2.10 and Remark 4.2.11(a)).
* The adjoint action underlying the map is the one of §2.2 and
  `\begin{proposition}[Lie recovery]` (`prop:lie-recovery`), whose explicit
  entries are computed in `RequestProject/Vasiu/GL2AdjointEntryFormulas.lean`.

## What is proved here

The premise `SGA3StandardSL2AdjointCentralIsogeny` unfolds into four clauses:
centrality, finiteness and flatness of the kernel, and fppf surjectivity of the
coordinate map (faithful flatness together with finite presentation).
Centrality is proved in
`ModularCurveToricTarget.standardCoverDerivedToAdjoint_kernel_isCentral`,
flatness is automatic over the field `ℚ`, and finiteness of the kernel is
`ModularCurveToricTarget.kernelCoord_moduleFinite`.  This file proves the
finite-presentation half of the last clause, by way of a stronger and
independently meaningful statement:

* every product of two matrix entries of `GL₂`, divided by the determinant, lies
  in the image of the coordinate algebra of the represented adjoint group — this
  is read off from the explicit adjoint entries, since these are exactly
  `a²/D, ab/D, …` up to invertible rational constants, and `ad/D` and `bc/D` are
  recovered from `(ad+bc)/D` together with `(ad-bc)/D = 1`;
* consequently, in `O(SL₂)` (where the determinant becomes `1`) the four entries
  satisfy monic quadratic equations over the adjoint image, and they generate
  `O(SL₂)` as an algebra, so `O(SL₂)` is a **finite module** over the adjoint
  coordinate algebra: `coordRingHom_finite`;
* since the adjoint coordinate algebra is Noetherian, the coordinate map is of
  **finite presentation**: `coordRingHom_finitePresentation`;
* therefore the retained classical premise now follows from **faithful flatness
  alone**: `centralIsogeny_of_faithfullyFlat`.

Faithful flatness of `O(PGL₂) → O(SL₂)` is not proved here; it is proved in
`RequestProject/Vasiu/ModularCurveSL2FaithfullyFlat.lean`, which therefore
turns `SGA3StandardSL2AdjointCentralIsogeny` into a theorem.

No proof holes or new axioms.
-/

noncomputable section

set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM
namespace ModularCurveSL2FiniteOverAdjoint

open GeneralLinearCoordinate
open GL2Adjoint
open ModularCurveToricTarget

local notation "C2" => GeneralLinearCoordinate.Coordinate (Fin 2) ℚ
local notation "C3" => GeneralLinearCoordinate.Coordinate (Fin 3) ℚ

noncomputable local instance instHopfC2 : HopfAlgebra ℚ C2 :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) ℚ

noncomputable local instance instHopfC3 : HopfAlgebra ℚ C3 :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 3) ℚ

/-- The coordinate algebra of the represented `SL₂`. -/
abbrev SLCoord : Type := ModularCurveDerived.specialLinear.toAffineGroup.Coord

/-- The quotient map `O(GL₂) ↠ O(SL₂)` defining the represented `SL₂`. -/
def slQuotient : C2 →ₐ[ℚ] SLCoord :=
  ModularCurveDerived.specialLinear.ideal.mkAlgHom

theorem slQuotient_surjective : Function.Surjective slQuotient :=
  ModularCurveDerived.specialLinear.ideal.mkAlgHom_surjective

/-- The tautological `GL₂`-point over `O(SL₂)`, i.e. the quotient map itself. -/
def tautSL : ModularCurveShimura.rationalGroup.Points SLCoord :=
  AffineGroupHopf.Points.ofAlgHom slQuotient

/-- The tautological point lies in the represented `SL₂`. -/
theorem tautSL_mem : tautSL ∈ ModularCurveDerived.specialLinear.points SLCoord := by
  rw [AffineGroupHopf.ClosedSubgroup.mem_points_iff]
  intro a ha
  exact ModularCurveDerived.specialLinear.ideal.mkAlgHom_eq_zero ha

/-- **The determinant becomes `1` in `O(SL₂)`.** -/
theorem slQuotient_determinantElement :
    slQuotient ModularCurveDerived.determinantElement = 1 :=
  ModularCurveToricTarget.determinantElement_eq_one_of_mem_specialLinear
    SLCoord tautSL tautSL_mem

/-- The composite `O(GL₃) → O(GL₂) → O(SL₂)`: the coordinate map of the adjoint
representation followed by the `SL₂` quotient. -/
def adjointToSL : C3 →ₐ[ℚ] SLCoord := slQuotient.comp coordinatePullback

/-- The image of the matrix entry `a = x₀₀` in `O(SL₂)`. -/
def slEntry00 : SLCoord := slQuotient (entry (Fin 2) ℚ 0 0)
/-- The image of the matrix entry `b = x₀₁` in `O(SL₂)`. -/
def slEntry01 : SLCoord := slQuotient (entry (Fin 2) ℚ 0 1)
/-- The image of the matrix entry `c = x₁₀` in `O(SL₂)`. -/
def slEntry10 : SLCoord := slQuotient (entry (Fin 2) ℚ 1 0)
/-- The image of the matrix entry `d = x₁₁` in `O(SL₂)`. -/
def slEntry11 : SLCoord := slQuotient (entry (Fin 2) ℚ 1 1)

/-- **The images in `O(SL₂)` of the nine adjoint coordinate functions.**

Informal source: the explicit adjoint action of §2.2 and `prop:lie-recovery` of
`Vasiu_integral_models_streamlined.tex`.  Because the determinant is `1` on
`SL₂`, the quadratic formulas of `GL2Adjoint.representation_mul_det` become
plain quadratic expressions in the four entries. -/
theorem adjointToSL_entry (i j : Fin 3) :
    adjointToSL (entry (Fin 3) ℚ i j) =
      (Matrix.of ![
        ![slEntry00 * slEntry11 + slEntry01 * slEntry10, -(slEntry00 * slEntry10),
          slEntry01 * slEntry11],
        ![-(2 * (slEntry00 * slEntry01)), slEntry00 * slEntry00,
          -(slEntry01 * slEntry01)],
        ![2 * (slEntry10 * slEntry11), -(slEntry10 * slEntry10),
          slEntry11 * slEntry11]]) i j := by
  have h := GL2Adjoint.representation_mul_det
    (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) ℚ) i j
  rw [ModularCurveDerived.universalMatrixUnit_det] at h
  have h2 := congrArg slQuotient h
  rw [map_mul, slQuotient_determinantElement, mul_one] at h2
  rw [show adjointToSL (entry (Fin 3) ℚ i j) = slQuotient (universalAdjointMatrix i j) from
    congrArg slQuotient (coordinatePullback_entry i j)]
  rw [show (universalAdjointMatrix : Matrix (Fin 3) (Fin 3) C2) i j =
    (representation C2 (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) ℚ) :
      Matrix (Fin 3) (Fin 3) C2) i j from rfl, h2]
  fin_cases i <;> fin_cases j <;>
    simp [slEntry00, slEntry01, slEntry10, slEntry11,
      GeneralLinearCoordinate.universalMatrixUnit_apply, map_ofNat] <;>
    -- Mathlib v4.31: `simp` no longer pushes `slQuotient` through by itself.
    (repeat (first | erw [map_add slQuotient] | erw [map_mul slQuotient] |
      erw [map_neg slQuotient] | erw [map_ofNat slQuotient])) <;>
    rfl

/-- **The defining relation `ad - bc = 1` of `SL₂`.** -/
theorem sl_det_relation : slEntry00 * slEntry11 - slEntry01 * slEntry10 = 1 := by
  have hdet : ModularCurveDerived.determinantElement =
      entry (Fin 2) ℚ 0 0 * entry (Fin 2) ℚ 1 1 -
        entry (Fin 2) ℚ 0 1 * entry (Fin 2) ℚ 1 0 := by
    rw [← ModularCurveDerived.universalMatrixUnit_det]
    simp [Matrix.det_fin_two, GeneralLinearCoordinate.universalMatrixUnit_apply]
  have h := slQuotient_determinantElement
  rw [hdet] at h
  simpa [slEntry00, slEntry01, slEntry10, slEntry11] using! h

/-- The image of the adjoint coordinate algebra inside `O(SL₂)`: the subalgebra
over which `O(SL₂)` will be shown to be finite. -/
def adjointImageSubalgebra : Subalgebra ℚ SLCoord := adjointToSL.range

local notation "S" => adjointImageSubalgebra

theorem half_mul (x : SLCoord) : algebraMap ℚ SLCoord (1 / 2) * (2 * x) = x := by
  have h2 : (2 : SLCoord) = algebraMap ℚ SLCoord 2 := (map_ofNat _ _).symm
  rw [h2, ← mul_assoc, ← map_mul]
  norm_num

theorem adjointToSL_00 :
    adjointToSL (entry (Fin 3) ℚ 0 0) = slEntry00 * slEntry11 + slEntry01 * slEntry10 := by
  simpa using! adjointToSL_entry 0 0
theorem adjointToSL_01 :
    adjointToSL (entry (Fin 3) ℚ 0 1) = -(slEntry00 * slEntry10) := by
  simpa using! adjointToSL_entry 0 1
theorem adjointToSL_02 :
    adjointToSL (entry (Fin 3) ℚ 0 2) = slEntry01 * slEntry11 := by
  simpa using! adjointToSL_entry 0 2
theorem adjointToSL_10 :
    adjointToSL (entry (Fin 3) ℚ 1 0) = -(2 * (slEntry00 * slEntry01)) := by
  simpa using! adjointToSL_entry 1 0
theorem adjointToSL_11 :
    adjointToSL (entry (Fin 3) ℚ 1 1) = slEntry00 * slEntry00 := by
  simpa using! adjointToSL_entry 1 1
theorem adjointToSL_12 :
    adjointToSL (entry (Fin 3) ℚ 1 2) = -(slEntry01 * slEntry01) := by
  simpa using! adjointToSL_entry 1 2
theorem adjointToSL_20 :
    adjointToSL (entry (Fin 3) ℚ 2 0) = 2 * (slEntry10 * slEntry11) := by
  simpa using! adjointToSL_entry 2 0
theorem adjointToSL_21 :
    adjointToSL (entry (Fin 3) ℚ 2 1) = -(slEntry10 * slEntry10) := by
  simpa using! adjointToSL_entry 2 1
theorem adjointToSL_22 :
    adjointToSL (entry (Fin 3) ℚ 2 2) = slEntry11 * slEntry11 := by
  simpa using! adjointToSL_entry 2 2

theorem mem_adjointImage (z : C3) : adjointToSL z ∈ S := ⟨z, rfl⟩

/-! ### All ten products of two entries lie in the adjoint image -/

theorem slEntry00_sq_mem : slEntry00 * slEntry00 ∈ S := adjointToSL_11 ▸ mem_adjointImage _

theorem slEntry11_sq_mem : slEntry11 * slEntry11 ∈ S := adjointToSL_22 ▸ mem_adjointImage _

theorem slEntry01_sq_mem : slEntry01 * slEntry01 ∈ S := by
  have h : slEntry01 * slEntry01 = -adjointToSL (entry (Fin 3) ℚ 1 2) := by
    rw [adjointToSL_12, neg_neg]
  rw [h]
  exact neg_mem (mem_adjointImage _)

theorem slEntry10_sq_mem : slEntry10 * slEntry10 ∈ S := by
  have h : slEntry10 * slEntry10 = -adjointToSL (entry (Fin 3) ℚ 2 1) := by
    rw [adjointToSL_21, neg_neg]
  rw [h]
  exact neg_mem (mem_adjointImage _)

theorem slEntry00_slEntry10_mem : slEntry00 * slEntry10 ∈ S := by
  have h : slEntry00 * slEntry10 = -adjointToSL (entry (Fin 3) ℚ 0 1) := by
    rw [adjointToSL_01, neg_neg]
  rw [h]
  exact neg_mem (mem_adjointImage _)

theorem slEntry01_slEntry11_mem : slEntry01 * slEntry11 ∈ S :=
  adjointToSL_02 ▸ mem_adjointImage _

theorem slEntry00_slEntry01_mem : slEntry00 * slEntry01 ∈ S := by
  have h : slEntry00 * slEntry01 =
      algebraMap ℚ SLCoord (1 / 2) * (2 * (slEntry00 * slEntry01)) := (half_mul _).symm
  rw [h, show (2 * (slEntry00 * slEntry01)) = -adjointToSL (entry (Fin 3) ℚ 1 0) by
    rw [adjointToSL_10, neg_neg]]
  exact mul_mem (Subalgebra.algebraMap_mem _ _) (neg_mem (mem_adjointImage _))

theorem slEntry10_slEntry11_mem : slEntry10 * slEntry11 ∈ S := by
  have h : slEntry10 * slEntry11 =
      algebraMap ℚ SLCoord (1 / 2) * (2 * (slEntry10 * slEntry11)) := (half_mul _).symm
  rw [h, ← adjointToSL_20]
  exact mul_mem (Subalgebra.algebraMap_mem _ _) (mem_adjointImage _)

theorem slEntry00_slEntry11_mem : slEntry00 * slEntry11 ∈ S := by
  have hsum : slEntry00 * slEntry11 =
      algebraMap ℚ SLCoord (1 / 2) * (2 * (slEntry00 * slEntry11)) := (half_mul _).symm
  have hexp : 2 * (slEntry00 * slEntry11) = adjointToSL (entry (Fin 3) ℚ 0 0) + 1 := by
    rw [adjointToSL_00]
    linear_combination sl_det_relation
  rw [hsum, hexp]
  exact mul_mem (Subalgebra.algebraMap_mem _ _) (add_mem (mem_adjointImage _) (one_mem _))

theorem slEntry01_slEntry10_mem : slEntry01 * slEntry10 ∈ S := by
  have hsum : slEntry01 * slEntry10 =
      algebraMap ℚ SLCoord (1 / 2) * (2 * (slEntry01 * slEntry10)) := (half_mul _).symm
  have hexp : 2 * (slEntry01 * slEntry10) = adjointToSL (entry (Fin 3) ℚ 0 0) - 1 := by
    rw [adjointToSL_00]
    linear_combination -sl_det_relation
  rw [hsum, hexp]
  exact mul_mem (Subalgebra.algebraMap_mem _ _) (sub_mem (mem_adjointImage _) (one_mem _))

/-! ### Finiteness of `O(SL₂)` over the adjoint image -/

/-- An element whose square lies in the adjoint image is integral over it. -/
theorem isIntegral_of_sq_mem {x : SLCoord} (h : x * x ∈ S) : IsIntegral (↥S) x := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨x * x, h⟩, ?_, ?_⟩
  · monicity!
  · simp [pow_two]

theorem entry_image_set_eq :
    (Set.range fun ij : Fin 2 × Fin 2 => slQuotient (entry (Fin 2) ℚ ij.1 ij.2)) =
      ({slEntry00, slEntry01, slEntry10, slEntry11} : Set SLCoord) := by
  ext x
  constructor
  · rintro ⟨⟨i, j⟩, rfl⟩
    fin_cases i <;> fin_cases j <;> simp [slEntry00, slEntry01, slEntry10, slEntry11]
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨(0, 0), rfl⟩, ⟨(0, 1), rfl⟩, ⟨(1, 0), rfl⟩, ⟨(1, 1), rfl⟩]

/-- **The four entries generate `O(SL₂)` as a `ℚ`-algebra**, because the
determinant is `1` there. -/
theorem adjoin_rat_entries_top :
    Algebra.adjoin ℚ ({slEntry00, slEntry01, slEntry10, slEntry11} : Set SLCoord) = ⊤ := by
  rw [← entry_image_set_eq]
  exact GeneralLinearCoordinate.adjoin_range_entry_eq_top_of_det_eq_one slQuotient
    slQuotient_surjective slQuotient_determinantElement

/-- Scalar enlargement preserves generation; the abstract carrier keeps the
restrict-scalars membership conversion independent of the large quotient. -/
theorem adjoin_top_of_restrictScalars_top
    {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    (s : Set B) (h : Algebra.adjoin R s = ⊤) :
    Algebra.adjoin A s = ⊤ := by
  have hle : Algebra.adjoin R s ≤ (Algebra.adjoin A s).restrictScalars R :=
    Algebra.adjoin_le («S» := (Algebra.adjoin A s).restrictScalars R) (by
      intro x hx
      change x ∈ Algebra.adjoin A s
      exact Algebra.subset_adjoin (R := A) (s := s) hx)
  rw [h] at hle
  apply eq_top_iff.mpr
  intro y _
  exact hle Algebra.mem_top

theorem adjoin_adjointImage_entries_top :
    Algebra.adjoin (↥S) ({slEntry00, slEntry01, slEntry10, slEntry11} : Set SLCoord) = ⊤ := by
  exact adjoin_top_of_restrictScalars_top (R := ℚ) (A := ↥S)
    ({slEntry00, slEntry01, slEntry10, slEntry11} : Set SLCoord)
    adjoin_rat_entries_top

/-- **`O(SL₂)` is a finite module over the image of the adjoint coordinate
algebra.**

Each of the four entries satisfies a monic quadratic equation over that image —
the products of two entries lie in it — and the four entries generate
`O(SL₂)`. -/
theorem moduleFinite_adjointImage : Module.Finite (↥S) SLCoord := by
  have hfg : (Subalgebra.toSubmodule
      (Algebra.adjoin (↥S)
        ({slEntry00, slEntry01, slEntry10, slEntry11} : Set SLCoord))).FG := by
    refine fg_adjoin_of_finite ?_ ?_
    · exact (Set.finite_singleton slEntry11).insert slEntry10 |>.insert slEntry01
        |>.insert slEntry00
    · rintro x (rfl | rfl | rfl | rfl)
      · exact isIntegral_of_sq_mem slEntry00_sq_mem
      · exact isIntegral_of_sq_mem slEntry01_sq_mem
      · exact isIntegral_of_sq_mem slEntry10_sq_mem
      · exact isIntegral_of_sq_mem slEntry11_sq_mem
  rw [adjoin_adjointImage_entries_top] at hfg
  rw [Module.finite_def]
  simpa using! hfg

/-! ### The coordinate map of the constructed `SL₂ → PGL₂` -/

/-- The coordinate algebra of the target of the constructed `SL₂ → PGL₂`. -/
abbrev AdjCoord : Type :=
  (AffineGroupHopf.ClosedSubgroup.whole ModularCurveShimura.adjointGroup).toAffineGroup.Coord

/-- The coordinate map of the constructed `SL₂ → PGL₂`, computed on the double
quotient presentation of the adjoint coordinate algebra. -/
theorem coordRingHom_mk_mk (z : C3) :
    standardCoverDerivedToAdjoint.coordRingHom
      ((AffineGroupHopf.ClosedSubgroup.whole
        ModularCurveShimura.adjointGroup).ideal.mkAlgHom
          (GL2Adjoint.adjointKernel.mkAlgHom z)) = adjointToSL z :=
  rfl

/-- **The image of the coordinate map of `SL₂ → PGL₂` is exactly the adjoint
image subalgebra.** -/
theorem range_coordRingHom :
    Set.range (standardCoverDerivedToAdjoint.coordRingHom) = (S : Set SLCoord) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨y', rfl⟩ := (AffineGroupHopf.ClosedSubgroup.whole
      ModularCurveShimura.adjointGroup).ideal.mkAlgHom_surjective y
    obtain ⟨z, rfl⟩ := GL2Adjoint.adjointKernel.mkAlgHom_surjective y'
    rw [coordRingHom_mk_mk]
    exact mem_adjointImage z
  · rintro ⟨z, rfl⟩
    exact ⟨_, coordRingHom_mk_mk z⟩

/-- **The constructed `SL₂ → PGL₂` is a finite morphism.**

Informal source: the central isogeny `G₁^der → G^der` of
`\begin{proposition}[Good Hodge cover]` (`prop:good-cover`) and
`\begin{theorem}[Vasiu's abelian type]` (`thm:abelian-main`) in
`Vasiu_integral_models_streamlined.tex`; an isogeny is in particular a finite
morphism, and here that is proved for the actual constructed morphism. -/
theorem coordRingHom_finite : standardCoverDerivedToAdjoint.coordRingHom.Finite := by
  letI : Algebra AdjCoord SLCoord := standardCoverDerivedToAdjoint.coordRingHom.toAlgebra
  show Module.Finite AdjCoord SLCoord
  obtain ⟨T, hT⟩ := Module.finite_def.mp moduleFinite_adjointImage
  rw [Module.finite_def]
  refine ⟨T, ?_⟩
  have hsmul : ∀ (s : ↥S) (m : SLCoord),
      m ∈ Submodule.span AdjCoord (T : Set SLCoord) →
        (s : SLCoord) * m ∈ Submodule.span AdjCoord (T : Set SLCoord) := by
    rintro ⟨s, hs⟩ m hm
    have hs' : s ∈ Set.range (standardCoverDerivedToAdjoint.coordRingHom) := by
      rw [range_coordRingHom]
      exact hs
    obtain ⟨x, rfl⟩ := hs'
    exact Submodule.smul_mem _ x hm
  let M : Submodule ↥S SLCoord :=
    { carrier := (Submodule.span AdjCoord (T : Set SLCoord) : Set SLCoord)
      add_mem' := fun ha hb => add_mem ha hb
      zero_mem' := zero_mem _
      smul_mem' := fun s m hm => hsmul s m hm }
  have hle : (⊤ : Submodule ↥S SLCoord) ≤ M := by
    rw [← hT]
    exact Submodule.span_le.mpr fun x hx => Submodule.subset_span hx
  apply eq_top_iff.mpr
  intro y _
  exact hle Submodule.mem_top

/-- **The coordinate map of the constructed `SL₂ → PGL₂` is of finite
presentation.**

This is the "fp" half of the fppf-surjectivity clause of
`ModularCurveToricTarget.SGA3StandardSL2AdjointCentralIsogeny`: the adjoint
coordinate algebra is Noetherian, and a finite module is in particular a finite
type algebra. -/
theorem coordRingHom_finitePresentation :
    standardCoverDerivedToAdjoint.coordRingHom.FinitePresentation := by
  letI : Algebra AdjCoord SLCoord := standardCoverDerivedToAdjoint.coordRingHom.toAlgebra
  show Algebra.FinitePresentation AdjCoord SLCoord
  haveI : Module.Finite AdjCoord SLCoord := coordRingHom_finite
  haveI : Algebra.FiniteType AdjCoord SLCoord := Module.Finite.finiteType SLCoord
  haveI : IsNoetherianRing C3 :=
    IsLocalization.isNoetherianRing
      (Submonoid.powers (GeneralLinearCoordinate.universalDeterminant (Fin 3) ℚ)) C3
      inferInstance
  haveI : IsNoetherianRing GL2Adjoint.pgl2.Coord :=
    inferInstanceAs (IsNoetherianRing (C3 ⧸ GL2Adjoint.adjointKernel.toIdeal))
  haveI : IsNoetherianRing AdjCoord :=
    inferInstanceAs (IsNoetherianRing (GL2Adjoint.pgl2.Coord ⧸
      (AffineGroupHopf.ClosedSubgroup.whole ModularCurveShimura.adjointGroup).ideal.toIdeal))
  exact Algebra.FinitePresentation.of_finiteType.mp inferInstance

/-- **The retained classical `SL₂ → PGL₂` premise now follows from faithful
flatness alone.**

Centrality, finiteness and flatness of the kernel and finite presentation of the
coordinate map are all proved; the remaining clause of
`ModularCurveToricTarget.SGA3StandardSL2AdjointCentralIsogeny` — the premise
standing for the central isogeny `G₁^der → G^der` of `prop:good-cover` and
`thm:abelian-main` in `Vasiu_integral_models_streamlined.tex` — is faithful
flatness of `O(PGL₂) → O(SL₂)`, which is proved in
`RequestProject/Vasiu/ModularCurveSL2FaithfullyFlat.lean`
(`coordRingHom_faithfullyFlat`). -/
theorem centralIsogeny_of_faithfullyFlat
    (hflat : standardCoverDerivedToAdjoint.coordRingHom.FaithfullyFlat) :
    SGA3StandardSL2AdjointCentralIsogeny :=
  ModularCurveToricTarget.centralIsogeny_of_kernel_finite
    ModularCurveToricTarget.kernelCoord_moduleFinite
    ⟨hflat, coordRingHom_finitePresentation⟩

end ModularCurveSL2FiniteOverAdjoint
end VasiuICM

#print axioms VasiuICM.ModularCurveSL2FiniteOverAdjoint.moduleFinite_adjointImage

#print axioms VasiuICM.ModularCurveSL2FiniteOverAdjoint.coordRingHom_finite

#print axioms VasiuICM.ModularCurveSL2FiniteOverAdjoint.coordRingHom_finitePresentation

#print axioms VasiuICM.ModularCurveSL2FiniteOverAdjoint.centralIsogeny_of_faithfullyFlat
