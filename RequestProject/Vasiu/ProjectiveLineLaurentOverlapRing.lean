import RequestProject.Vasiu.ProjectiveLineModel
import Mathlib.Algebra.Polynomial.Laurent

set_option backward.isDefEq.respectTransparency false

/-! Narrow exact donor slice: ChangweiZhou/arithmetic-cohomology,
commit bacd8e777db85d54809ede1730f61c6b8a5e5809,
Geometry/P1Scheme.lean lines 217–309, git blob
0e761f434f83c70ab4232a2581e2f3e9fe7500cb, SHA256
ea99faae9005fee91f6229f949bcf2005e9618e32990a84766bedc4b6b1626db.
Original donor has no copyright header. Proof bodies retained, namespace and
imports narrowed; no TwoChartGluing or unrelated bundle/cohomology closure. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
namespace VasiuICM.ProjectiveLine
variable {R : Type u} [CommRing R]

/-! ### The overlap `D₊(X₀X₁)` -/

/-- The product `X₀ X₁`, with `D₊(X₀X₁) = D₊(X₀) ∩ D₊(X₁)`. -/
abbrev Xprod : MvPolynomial (Fin 2) R := Xc 0 * Xc 1

lemma Xprod_mem : Xprod (R := R) ∈ P1Grading R (1 + 1) :=
  SetLike.mul_mem_graded (Xc_mem 0) (Xc_mem 1)

/-- The localisation map `Away(X₀) → Away(X₀X₁)` (restriction `D₊(X₀) ⊇ D₊(X₀X₁)`). -/
abbrev resLeft : Away (P1Grading R) (Xc 0) →+* Away (P1Grading R) (Xprod (R := R)) :=
  awayMap (P1Grading R) (Xc_mem 1) rfl

/-- The localisation map `Away(X₁) → Away(X₀X₁)` (restriction `D₊(X₁) ⊇ D₊(X₀X₁)`). -/
abbrev resRight : Away (P1Grading R) (Xc 1) →+* Away (P1Grading R) (Xprod (R := R)) :=
  awayMap (P1Grading R) (Xc_mem 0) (mul_comm _ _)

lemma zero_ne_one_fin2 : (0 : Fin 2) ≠ 1 := by decide
lemma one_ne_zero_fin2 : (1 : Fin 2) ≠ 0 := by decide

lemma chartEquiv_isLocalizationElem :
    chartEquiv (R := R) 0 1 zero_ne_one_fin2 (Away.isLocalizationElem (Xc_mem (R := R) 0) (Xc_mem 1)) =
      Polynomial.X := by
  rw [chartEquiv_apply, awayToChart_mk 0 (Xc 1 ^ 1) 1 ⟨1, rfl⟩ _ rfl, pow_one,
    dehom_Xj zero_ne_one_fin2]

lemma overlap_H :
    (Submonoid.powers (Away.isLocalizationElem (Xc_mem (R := R) 0) (Xc_mem 1))).map
      (chartEquiv (R := R) 0 1 zero_ne_one_fin2).toMonoidHom = Submonoid.powers Polynomial.X := by
  rw [Submonoid.map_powers]
  congr 1
  exact chartEquiv_isLocalizationElem

/-- **The overlap ring isomorphism** `Γ(D₊(X₀X₁), 𝒪) = Away(X₀X₁) ≃+* R[x, x⁻¹]`, obtained from
`Away(X₀X₁) = Away(X₀)[(X₁/X₀)⁻¹]` (Mathlib's `Away.isLocalization_mul`) and
`R[x,x⁻¹] = R[x][x⁻¹]` (`LaurentPolynomial.isLocalization`). -/
def overlapEquiv : Away (P1Grading R) (Xprod (R := R)) ≃+* LaurentPolynomial R :=
  letI := (resLeft (R := R)).toAlgebra
  haveI := Away.isLocalization_mul (Xc_mem (R := R) 0) (Xc_mem 1) rfl one_ne_zero
  IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers
      (Away.isLocalizationElem (Xc_mem (R := R) 0) (Xc_mem 1)))
    (T := Submonoid.powers Polynomial.X) _ _ (chartEquiv (R := R) 0 1 zero_ne_one_fin2) overlap_H

-- Mathlib v4.31.0: this unfolding needs more heartbeats than the default.
set_option maxHeartbeats 1000000 in
/-- **Restriction from `U₀`**: `f(x) ↦ f(x)`. -/
theorem overlapEquiv_resLeft (z : Away (P1Grading R) (Xc 0)) :
    overlapEquiv (R := R) (resLeft (R := R) z) =
      Polynomial.toLaurent (chartEquiv (R := R) 0 1 zero_ne_one_fin2 z) := by
  letI := (resLeft (R := R)).toAlgebra
  haveI := Away.isLocalization_mul (Xc_mem (R := R) 0) (Xc_mem 1) rfl one_ne_zero
  exact IsLocalization.ringEquivOfRingEquiv_eq overlap_H z

lemma resRight_cst (r : R) : resRight (R := R) (cst (Xc (R := R) 1) r) = resLeft (R := R) (cst (Xc (R := R) 0) r) := by
  show awayMap _ _ _ (fromZeroRingHom _ _ (constZero r)) =
    awayMap _ _ _ (fromZeroRingHom _ _ (constZero r))
  rw [awayMap_fromZeroRingHom, awayMap_fromZeroRingHom]

lemma resRight_chartVar_mul :
    resRight (R := R) (chartVar (R := R) 1 0) * resLeft (R := R) (chartVar 0 1) = 1 := by
  apply HomogeneousLocalization.val_injective
  simp only [chartVar, awayMap_mk, val_mul, Away.val_mk, val_one, Localization.mk_mul]
  rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, mul_one]; ring⟩

/-- **Restriction from `U₁`**: `g(y) ↦ g(x⁻¹)` — the transition `y = x⁻¹`. -/
theorem overlapEquiv_resRight (z : Away (P1Grading R) (Xc 1)) :
    overlapEquiv (R := R) (resRight (R := R) z) =
      LaurentPolynomial.invert (Polynomial.toLaurent (chartEquiv (R := R) 1 0 one_ne_zero_fin2 z)) := by
  obtain ⟨p, rfl⟩ := chartToAway_surjective one_ne_zero_fin2 z
  rw [← chartEquiv_symm_apply one_ne_zero_fin2, RingEquiv.apply_symm_apply]
  have key : (overlapEquiv (R := R)).toRingHom.comp (resRight.comp (chartToAway (R := R) 1 0)) =
      (LaurentPolynomial.invert (R := R)).toRingEquiv.toRingHom.comp Polynomial.toLaurent := by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.coe_comp, Function.comp_apply, chartToAway, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        resRight_cst, overlapEquiv_resLeft, chartEquiv_cst, Polynomial.toLaurent_C,
        AlgEquiv.coe_toRingEquiv, LaurentPolynomial.invert_C]
      erw [overlapEquiv_resLeft, chartEquiv_cst, Polynomial.toLaurent_C, LaurentPolynomial.invert_C]
    · simp only [RingHom.coe_comp, Function.comp_apply, chartToAway, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        Polynomial.toLaurent_X, AlgEquiv.coe_toRingEquiv,
        LaurentPolynomial.invert_T]
      erw [LaurentPolynomial.invert_T]
      have h := congrArg (overlapEquiv (R := R)) (resRight_chartVar_mul (R := R))
      rw [map_mul, map_one, overlapEquiv_resLeft, chartEquiv_chartVar,
        Polynomial.toLaurent_X] at h
      calc overlapEquiv (R := R) (resRight (R := R) (chartVar 1 0))
          = overlapEquiv (R := R) (resRight (R := R) (chartVar 1 0)) * (LaurentPolynomial.T 1 *
              LaurentPolynomial.T (-1)) := by
            rw [← LaurentPolynomial.T_add]; simp
        _ = LaurentPolynomial.T (-1) := by rw [← mul_assoc, h, one_mul]
  exact congrArg (fun φ => φ p) key


end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.overlapEquiv_resRight
