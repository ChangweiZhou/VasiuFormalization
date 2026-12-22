import RequestProject.Vasiu.StandardModularFineLevelThreeGroupScheme

/-!
# The chord–tangent group law on the nine universal sections, over the base ring

`StandardModularFineLevelThreeSections` writes down the nine three-torsion
sections of the universal fine level-three family `E : Y² + a₁XY + a₃Y = X³`
over `R = CoordinateRing`.  This module proves that those nine sections are
closed under the chord–tangent construction of the curve, **over the ring `R`
itself** (not merely in field-valued fibres), and records the resulting group
structure on the index set.

The chord–tangent construction is expressed without division: writing `n` and
`d` for the numerator and denominator of the slope (the chord slope for two
sections with distinct `x`-coordinates, the tangent slope for a section with
itself), the sum `k = i + j` of the sections `i` and `j` is characterised by

`(xₖ + xᵢ + xⱼ) d² = n² + a₁ n d`,
`(yₖ + a₁ xₖ + a₃ + yᵢ) d = -n (xₖ - xᵢ)`,

and the pair `i`, `j` sums to the origin exactly when `xᵢ = xⱼ` and
`yᵢ + yⱼ + a₁ xᵢ + a₃ = 0`.  Both `d`'s are units of `R`
(`slopeDen_isUnit`), so these identities determine `k` uniquely
(`IsChordSum_unique`).

## Main declarations

* `IsChordSum`: the division-free chord–tangent relation between three
  sections;
* `addAffIdx`, `addIdx`: the resulting addition on the index set of the nine
  sections;
* `addAffIdx_spec`: **every one of the sixty-four pairs of affine sections adds
  according to the table** — the geometric content of the module;
* `SecIdx`: the index set of the nine sections, with the `AddCommGroup`
  structure coming from the chord–tangent law;
* `secIdxEquiv : (ZMod 3 × ZMod 3) ≃+ SecIdx`: the labelling of the nine
  sections used by `StandardModularFineLevelThreeGroupScheme` is an isomorphism
  of groups for the curve's own addition law;
* `IsChordSum_map`: the identities are preserved by an arbitrary base change.
-/

namespace VasiuICM
namespace StandardModularFineLevelThreeScheme

noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 800000

/-! ## The chord–tangent relation -/

/-- The `x`-coordinate of the affine section indexed by `i`. -/
def secX (i : Fin 4 × Bool) : CoordinateRing := xc i.1

/-- The `y`-coordinate of the affine section indexed by `i`. -/
def secY (i : Fin 4 × Bool) : CoordinateRing := yc i.1 i.2

/-- The numerator of the chord (or tangent) slope through the sections `i` and
`j`. -/
def slopeNum (i j : Fin 4 × Bool) : CoordinateRing :=
  if i.1 = j.1 then 3 * secX i ^ 2 - a1 * secY i else secY j - secY i

/-- The denominator of the chord (or tangent) slope through `i` and `j`. -/
def slopeDen (i j : Fin 4 × Bool) : CoordinateRing :=
  if i.1 = j.1 then 2 * secY i + a1 * secX i + a3 else secX j - secX i

theorem slopeNum_eq {i j : Fin 4 × Bool} (h : i.1 = j.1) :
    slopeNum i j = 3 * secX i ^ 2 - a1 * secY i := if_pos h

theorem slopeNum_ne {i j : Fin 4 × Bool} (h : ¬ i.1 = j.1) :
    slopeNum i j = secY j - secY i := if_neg h

theorem slopeDen_eq {i j : Fin 4 × Bool} (h : i.1 = j.1) :
    slopeDen i j = 2 * secY i + a1 * secX i + a3 := if_pos h

theorem slopeDen_ne {i j : Fin 4 × Bool} (h : ¬ i.1 = j.1) :
    slopeDen i j = secX j - secX i := if_neg h

/-- The slope denominator is a unit: two distinct sections have `x`-coordinates
differing by a unit, and no section is two-torsion. -/
theorem slopeDen_isUnit (i j : Fin 4 × Bool) : IsUnit (slopeDen i j) := by
  by_cases h : i.1 = j.1
  · rw [slopeDen_eq h]
    have key := yc_add_yc i.1
    have hu := yc_sub_isUnit i.1
    cases hb : i.2
    · have hy : 2 * secY i + a1 * secX i + a3 = yc i.1 false - yc i.1 true := by
        simp only [secX, secY, hb]
        linear_combination key
      rw [hy]
      exact hu
    · have hy : 2 * secY i + a1 * secX i + a3 = -(yc i.1 false - yc i.1 true) := by
        simp only [secX, secY, hb]
        linear_combination key
      rw [hy]
      exact hu.neg
  · rw [slopeDen_ne h]
    exact xc_sub_isUnit fun hc => h hc.symm

/-- `IsChordSum i j k` says that the chord–tangent construction of the
universal Weierstrass family, applied to the sections `i` and `j`, returns the
section `k` — with `Sum.inl ()` standing for the point at infinity.  The
relation is written without division. -/
def IsChordSum (i j : Fin 4 × Bool) (k : Unit ⊕ (Fin 4 × Bool)) : Prop :=
  match k with
  | Sum.inl _ => secX i = secX j ∧ secY i + secY j + a1 * secX i + a3 = 0
  | Sum.inr k =>
      (secX k + secX i + secX j) * slopeDen i j ^ 2
          = slopeNum i j ^ 2 + a1 * slopeNum i j * slopeDen i j
        ∧ (secY k + a1 * secX k + a3 + secY i) * slopeDen i j
          = -(slopeNum i j * (secX k - secX i))

/-! ## The addition table -/

/-- The chord–tangent addition of two affine sections, as an index of the nine
sections.  The table is *verified* against the curve's own addition law by
`addAffIdx_spec`. -/
def addAffIdx : Fin 4 × Bool → Fin 4 × Bool → Unit ⊕ (Fin 4 × Bool)

  | (0, false), (0, false) => Sum.inr (0, true)
  | (0, false), (0, true) => Sum.inl ()
  | (0, false), (1, false) => Sum.inr (2, false)
  | (0, false), (1, true) => Sum.inr (3, false)
  | (0, false), (2, false) => Sum.inr (3, true)
  | (0, false), (2, true) => Sum.inr (1, true)
  | (0, false), (3, false) => Sum.inr (2, true)
  | (0, false), (3, true) => Sum.inr (1, false)
  | (0, true), (0, false) => Sum.inl ()
  | (0, true), (0, true) => Sum.inr (0, false)
  | (0, true), (1, false) => Sum.inr (3, true)
  | (0, true), (1, true) => Sum.inr (2, true)
  | (0, true), (2, false) => Sum.inr (1, false)
  | (0, true), (2, true) => Sum.inr (3, false)
  | (0, true), (3, false) => Sum.inr (1, true)
  | (0, true), (3, true) => Sum.inr (2, false)
  | (1, false), (0, false) => Sum.inr (2, false)
  | (1, false), (0, true) => Sum.inr (3, true)
  | (1, false), (1, false) => Sum.inr (1, true)
  | (1, false), (1, true) => Sum.inl ()
  | (1, false), (2, false) => Sum.inr (3, false)
  | (1, false), (2, true) => Sum.inr (0, true)
  | (1, false), (3, false) => Sum.inr (0, false)
  | (1, false), (3, true) => Sum.inr (2, true)
  | (1, true), (0, false) => Sum.inr (3, false)
  | (1, true), (0, true) => Sum.inr (2, true)
  | (1, true), (1, false) => Sum.inl ()
  | (1, true), (1, true) => Sum.inr (1, false)
  | (1, true), (2, false) => Sum.inr (0, false)
  | (1, true), (2, true) => Sum.inr (3, true)
  | (1, true), (3, false) => Sum.inr (2, false)
  | (1, true), (3, true) => Sum.inr (0, true)
  | (2, false), (0, false) => Sum.inr (3, true)
  | (2, false), (0, true) => Sum.inr (1, false)
  | (2, false), (1, false) => Sum.inr (3, false)
  | (2, false), (1, true) => Sum.inr (0, false)
  | (2, false), (2, false) => Sum.inr (2, true)
  | (2, false), (2, true) => Sum.inl ()
  | (2, false), (3, false) => Sum.inr (0, true)
  | (2, false), (3, true) => Sum.inr (1, true)
  | (2, true), (0, false) => Sum.inr (1, true)
  | (2, true), (0, true) => Sum.inr (3, false)
  | (2, true), (1, false) => Sum.inr (0, true)
  | (2, true), (1, true) => Sum.inr (3, true)
  | (2, true), (2, false) => Sum.inl ()
  | (2, true), (2, true) => Sum.inr (2, false)
  | (2, true), (3, false) => Sum.inr (1, false)
  | (2, true), (3, true) => Sum.inr (0, false)
  | (3, false), (0, false) => Sum.inr (2, true)
  | (3, false), (0, true) => Sum.inr (1, true)
  | (3, false), (1, false) => Sum.inr (0, false)
  | (3, false), (1, true) => Sum.inr (2, false)
  | (3, false), (2, false) => Sum.inr (0, true)
  | (3, false), (2, true) => Sum.inr (1, false)
  | (3, false), (3, false) => Sum.inr (3, true)
  | (3, false), (3, true) => Sum.inl ()
  | (3, true), (0, false) => Sum.inr (1, false)
  | (3, true), (0, true) => Sum.inr (2, false)
  | (3, true), (1, false) => Sum.inr (2, true)
  | (3, true), (1, true) => Sum.inr (0, true)
  | (3, true), (2, false) => Sum.inr (1, true)
  | (3, true), (2, true) => Sum.inr (0, false)
  | (3, true), (3, false) => Sum.inl ()
  | (3, true), (3, true) => Sum.inr (3, false)

/-! ## Verification of the table against the chord–tangent construction -/

theorem chord_0f_0f : IsChordSum (0, false) (0, false) (addAffIdx (0, false) (0, false)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_eq (i := (0, false)) (j := (0, false)) (by decide),
        slopeDen_eq (i := (0, false)) (j := (0, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (0) * tParam_relation
  · rw [slopeNum_eq (i := (0, false)) (j := (0, false)) (by decide),
        slopeDen_eq (i := (0, false)) (j := (0, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (0) * tParam_relation
theorem chord_0f_0t : IsChordSum (0, false) (0, true) (addAffIdx (0, false) (0, true)) := by
  refine ⟨rfl, ?_⟩
  simp only [secX, secY]
  linear_combination yc_add_yc 0
theorem chord_0f_1f : IsChordSum (0, false) (1, false) (addAffIdx (0, false) (1, false)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (0, false)) (j := (1, false)) (by decide),
        slopeDen_ne (i := (0, false)) (j := (1, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (0) * tParam_relation
  · rw [slopeNum_ne (i := (0, false)) (j := (1, false)) (by decide),
        slopeDen_ne (i := (0, false)) (j := (1, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (2 * c ^ 2) * tParam_relation
theorem chord_0f_1t : IsChordSum (0, false) (1, true) (addAffIdx (0, false) (1, true)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (0, false)) (j := (1, true)) (by decide),
        slopeDen_ne (i := (0, false)) (j := (1, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination ((-3) * c ^ 4) * tParam_relation
  · rw [slopeNum_ne (i := (0, false)) (j := (1, true)) (by decide),
        slopeDen_ne (i := (0, false)) (j := (1, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination ((-3) * c ^ 3) * tParam_relation
theorem chord_0f_2f : IsChordSum (0, false) (2, false) (addAffIdx (0, false) (2, false)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (0, false)) (j := (2, false)) (by decide),
        slopeDen_ne (i := (0, false)) (j := (2, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (2 * c * tParam + 5 * c * tParam ^ 2 + 3 * c * tParam ^ 3 + c ^ 2 * tParam + c ^ 2 * tParam ^ 2 + (-2) * c ^ 3 + (-3) * c ^ 4) * tParam_relation
  · rw [slopeNum_ne (i := (0, false)) (j := (2, false)) (by decide),
        slopeDen_ne (i := (0, false)) (j := (2, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (c * tParam + c * tParam ^ 2 - c ^ 2 * tParam + (-3) * c ^ 3 + (-3) * c ^ 3 * tParam + (-9) * c ^ 4) * tParam_relation
theorem chord_0f_2t : IsChordSum (0, false) (2, true) (addAffIdx (0, false) (2, true)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (0, false)) (j := (2, true)) (by decide),
        slopeDen_ne (i := (0, false)) (j := (2, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (c * tParam + 3 * c * tParam ^ 2 + 2 * c * tParam ^ 3 + c ^ 2 + 7 * c ^ 2 * tParam + 6 * c ^ 2 * tParam ^ 2 + 6 * c ^ 3 + 9 * c ^ 3 * tParam) * tParam_relation
  · rw [slopeNum_ne (i := (0, false)) (j := (2, true)) (by decide),
        slopeDen_ne (i := (0, false)) (j := (2, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (-c ^ 2) * tParam_relation
theorem chord_0f_3f : IsChordSum (0, false) (3, false) (addAffIdx (0, false) (3, false)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (0, false)) (j := (3, false)) (by decide),
        slopeDen_ne (i := (0, false)) (j := (3, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (2 * c ^ 2 * tParam + 3 * c ^ 2 * tParam ^ 2 + c ^ 3 + 6 * c ^ 3 * tParam + 3 * c ^ 4 + (-9) * c ^ 5 + (-27) * c ^ 6) * tParam_relation
  · rw [slopeNum_ne (i := (0, false)) (j := (3, false)) (by decide),
        slopeDen_ne (i := (0, false)) (j := (3, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (-c * tParam - c * tParam ^ 2 - c ^ 2 + (-2) * c ^ 2 * tParam + 3 * c ^ 3 * tParam + 9 * c ^ 4) * tParam_relation
theorem chord_0f_3t : IsChordSum (0, false) (3, true) (addAffIdx (0, false) (3, true)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (0, false)) (j := (3, true)) (by decide),
        slopeDen_ne (i := (0, false)) (j := (3, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination ((-3) * c ^ 3 + (-9) * c ^ 3 * tParam + (-12) * c ^ 4 + 9 * c ^ 5 + (-27) * c ^ 6) * tParam_relation
  · rw [slopeNum_ne (i := (0, false)) (j := (3, true)) (by decide),
        slopeDen_ne (i := (0, false)) (j := (3, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (3 * c ^ 3) * tParam_relation
theorem chord_0t_0f : IsChordSum (0, true) (0, false) (addAffIdx (0, true) (0, false)) := by
  refine ⟨rfl, ?_⟩
  simp only [secX, secY]
  linear_combination yc_add_yc 0
theorem chord_0t_0t : IsChordSum (0, true) (0, true) (addAffIdx (0, true) (0, true)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_eq (i := (0, true)) (j := (0, true)) (by decide),
        slopeDen_eq (i := (0, true)) (j := (0, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (0) * tParam_relation
  · rw [slopeNum_eq (i := (0, true)) (j := (0, true)) (by decide),
        slopeDen_eq (i := (0, true)) (j := (0, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (0) * tParam_relation
theorem chord_0t_1f : IsChordSum (0, true) (1, false) (addAffIdx (0, true) (1, false)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (0, true)) (j := (1, false)) (by decide),
        slopeDen_ne (i := (0, true)) (j := (1, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination ((-3) * c ^ 4) * tParam_relation
  · rw [slopeNum_ne (i := (0, true)) (j := (1, false)) (by decide),
        slopeDen_ne (i := (0, true)) (j := (1, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (3 * c ^ 3) * tParam_relation
theorem chord_0t_1t : IsChordSum (0, true) (1, true) (addAffIdx (0, true) (1, true)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (0, true)) (j := (1, true)) (by decide),
        slopeDen_ne (i := (0, true)) (j := (1, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (0) * tParam_relation
  · rw [slopeNum_ne (i := (0, true)) (j := (1, true)) (by decide),
        slopeDen_ne (i := (0, true)) (j := (1, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (-c ^ 2) * tParam_relation
theorem chord_0t_2f : IsChordSum (0, true) (2, false) (addAffIdx (0, true) (2, false)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (0, true)) (j := (2, false)) (by decide),
        slopeDen_ne (i := (0, true)) (j := (2, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (2 * c * tParam + 6 * c * tParam ^ 2 + 4 * c * tParam ^ 3 + 8 * c ^ 2 * tParam + 6 * c ^ 2 * tParam ^ 2 + 12 * c ^ 3 + 18 * c ^ 3 * tParam) * tParam_relation
  · rw [slopeNum_ne (i := (0, true)) (j := (2, false)) (by decide),
        slopeDen_ne (i := (0, true)) (j := (2, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (2 * c ^ 2) * tParam_relation
theorem chord_0t_2t : IsChordSum (0, true) (2, true) (addAffIdx (0, true) (2, true)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (0, true)) (j := (2, true)) (by decide),
        slopeDen_ne (i := (0, true)) (j := (2, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (c * tParam + 2 * c * tParam ^ 2 + c * tParam ^ 3 + c ^ 2 + 2 * c ^ 2 * tParam + c ^ 2 * tParam ^ 2 + (-2) * c ^ 3 + (-3) * c ^ 3 * tParam + (-3) * c ^ 4) * tParam_relation
  · rw [slopeNum_ne (i := (0, true)) (j := (2, true)) (by decide),
        slopeDen_ne (i := (0, true)) (j := (2, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (-c * tParam - c * tParam ^ 2 - c ^ 2 + (-2) * c ^ 2 * tParam + 3 * c ^ 3 * tParam + 9 * c ^ 4) * tParam_relation
theorem chord_0t_3f : IsChordSum (0, true) (3, false) (addAffIdx (0, true) (3, false)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (0, true)) (j := (3, false)) (by decide),
        slopeDen_ne (i := (0, true)) (j := (3, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination ((-3) * c ^ 3 + (-9) * c ^ 3 * tParam + (-12) * c ^ 4 + 9 * c ^ 5 + (-27) * c ^ 6) * tParam_relation
  · rw [slopeNum_ne (i := (0, true)) (j := (3, false)) (by decide),
        slopeDen_ne (i := (0, true)) (j := (3, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination ((-3) * c ^ 3) * tParam_relation
theorem chord_0t_3t : IsChordSum (0, true) (3, true) (addAffIdx (0, true) (3, true)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (0, true)) (j := (3, true)) (by decide),
        slopeDen_ne (i := (0, true)) (j := (3, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (2 * c ^ 2 * tParam + 3 * c ^ 2 * tParam ^ 2 + c ^ 3 + 6 * c ^ 3 * tParam + 3 * c ^ 4 + (-9) * c ^ 5 + (-27) * c ^ 6) * tParam_relation
  · rw [slopeNum_ne (i := (0, true)) (j := (3, true)) (by decide),
        slopeDen_ne (i := (0, true)) (j := (3, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (c * tParam + c * tParam ^ 2 - c ^ 2 * tParam + (-3) * c ^ 3 + (-3) * c ^ 3 * tParam + (-9) * c ^ 4) * tParam_relation
theorem chord_1f_0f : IsChordSum (1, false) (0, false) (addAffIdx (1, false) (0, false)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (1, false)) (j := (0, false)) (by decide),
        slopeDen_ne (i := (1, false)) (j := (0, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (0) * tParam_relation
  · rw [slopeNum_ne (i := (1, false)) (j := (0, false)) (by decide),
        slopeDen_ne (i := (1, false)) (j := (0, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination ((-2) * c ^ 2) * tParam_relation
theorem chord_1f_0t : IsChordSum (1, false) (0, true) (addAffIdx (1, false) (0, true)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (1, false)) (j := (0, true)) (by decide),
        slopeDen_ne (i := (1, false)) (j := (0, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination ((-3) * c ^ 4) * tParam_relation
  · rw [slopeNum_ne (i := (1, false)) (j := (0, true)) (by decide),
        slopeDen_ne (i := (1, false)) (j := (0, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination ((-3) * c ^ 3) * tParam_relation
theorem chord_1f_1f : IsChordSum (1, false) (1, false) (addAffIdx (1, false) (1, false)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_eq (i := (1, false)) (j := (1, false)) (by decide),
        slopeDen_eq (i := (1, false)) (j := (1, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (0) * tParam_relation
  · rw [slopeNum_eq (i := (1, false)) (j := (1, false)) (by decide),
        slopeDen_eq (i := (1, false)) (j := (1, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (0) * tParam_relation
theorem chord_1f_1t : IsChordSum (1, false) (1, true) (addAffIdx (1, false) (1, true)) := by
  refine ⟨rfl, ?_⟩
  simp only [secX, secY]
  linear_combination yc_add_yc 1
theorem chord_1f_2f : IsChordSum (1, false) (2, false) (addAffIdx (1, false) (2, false)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (1, false)) (j := (2, false)) (by decide),
        slopeDen_ne (i := (1, false)) (j := (2, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (c * tParam + 4 * c * tParam ^ 2 + 3 * c * tParam ^ 3 + c ^ 2 * tParam + c ^ 2 * tParam ^ 2 + 2 * c ^ 3 + (-3) * c ^ 4) * tParam_relation
  · rw [slopeNum_ne (i := (1, false)) (j := (2, false)) (by decide),
        slopeDen_ne (i := (1, false)) (j := (2, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (c * tParam + c * tParam ^ 2 - c ^ 2 - c ^ 2 * tParam + 3 * c ^ 3 * tParam + 9 * c ^ 4) * tParam_relation
theorem chord_1f_2t : IsChordSum (1, false) (2, true) (addAffIdx (1, false) (2, true)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (1, false)) (j := (2, true)) (by decide),
        slopeDen_ne (i := (1, false)) (j := (2, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (c * tParam + 3 * c * tParam ^ 2 + 2 * c * tParam ^ 3 + 5 * c ^ 2 * tParam + 6 * c ^ 2 * tParam ^ 2 + 3 * c ^ 3 + 9 * c ^ 3 * tParam) * tParam_relation
  · rw [slopeNum_ne (i := (1, false)) (j := (2, true)) (by decide),
        slopeDen_ne (i := (1, false)) (j := (2, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (c ^ 2) * tParam_relation
theorem chord_1f_3f : IsChordSum (1, false) (3, false) (addAffIdx (1, false) (3, false)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (1, false)) (j := (3, false)) (by decide),
        slopeDen_ne (i := (1, false)) (j := (3, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination ((-6) * c ^ 3 + (-9) * c ^ 3 * tParam + (-12) * c ^ 4 + (-9) * c ^ 5 + (-27) * c ^ 6) * tParam_relation
  · rw [slopeNum_ne (i := (1, false)) (j := (3, false)) (by decide),
        slopeDen_ne (i := (1, false)) (j := (3, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (3 * c ^ 3) * tParam_relation
theorem chord_1f_3t : IsChordSum (1, false) (3, true) (addAffIdx (1, false) (3, true)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (1, false)) (j := (3, true)) (by decide),
        slopeDen_ne (i := (1, false)) (j := (3, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (c ^ 2 + 4 * c ^ 2 * tParam + 3 * c ^ 2 * tParam ^ 2 + 5 * c ^ 3 + 6 * c ^ 3 * tParam + 3 * c ^ 4 + 9 * c ^ 5 + (-27) * c ^ 6) * tParam_relation
  · rw [slopeNum_ne (i := (1, false)) (j := (3, true)) (by decide),
        slopeDen_ne (i := (1, false)) (j := (3, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (-c * tParam - c * tParam ^ 2 - c ^ 2 + (-2) * c ^ 2 * tParam + (-3) * c ^ 3 + (-3) * c ^ 3 * tParam + (-9) * c ^ 4) * tParam_relation
theorem chord_1t_0f : IsChordSum (1, true) (0, false) (addAffIdx (1, true) (0, false)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (1, true)) (j := (0, false)) (by decide),
        slopeDen_ne (i := (1, true)) (j := (0, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination ((-3) * c ^ 4) * tParam_relation
  · rw [slopeNum_ne (i := (1, true)) (j := (0, false)) (by decide),
        slopeDen_ne (i := (1, true)) (j := (0, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (3 * c ^ 3) * tParam_relation
theorem chord_1t_0t : IsChordSum (1, true) (0, true) (addAffIdx (1, true) (0, true)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (1, true)) (j := (0, true)) (by decide),
        slopeDen_ne (i := (1, true)) (j := (0, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (0) * tParam_relation
  · rw [slopeNum_ne (i := (1, true)) (j := (0, true)) (by decide),
        slopeDen_ne (i := (1, true)) (j := (0, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (c ^ 2) * tParam_relation
theorem chord_1t_1f : IsChordSum (1, true) (1, false) (addAffIdx (1, true) (1, false)) := by
  refine ⟨rfl, ?_⟩
  simp only [secX, secY]
  linear_combination yc_add_yc 1
theorem chord_1t_1t : IsChordSum (1, true) (1, true) (addAffIdx (1, true) (1, true)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_eq (i := (1, true)) (j := (1, true)) (by decide),
        slopeDen_eq (i := (1, true)) (j := (1, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (0) * tParam_relation
  · rw [slopeNum_eq (i := (1, true)) (j := (1, true)) (by decide),
        slopeDen_eq (i := (1, true)) (j := (1, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (0) * tParam_relation
theorem chord_1t_2f : IsChordSum (1, true) (2, false) (addAffIdx (1, true) (2, false)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (1, true)) (j := (2, false)) (by decide),
        slopeDen_ne (i := (1, true)) (j := (2, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (2 * c * tParam + 6 * c * tParam ^ 2 + 4 * c * tParam ^ 3 + (-2) * c ^ 2 + 4 * c ^ 2 * tParam + 6 * c ^ 2 * tParam ^ 2 + 6 * c ^ 3 + 18 * c ^ 3 * tParam) * tParam_relation
  · rw [slopeNum_ne (i := (1, true)) (j := (2, false)) (by decide),
        slopeDen_ne (i := (1, true)) (j := (2, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination ((-2) * c ^ 2) * tParam_relation
theorem chord_1t_2t : IsChordSum (1, true) (2, true) (addAffIdx (1, true) (2, true)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (1, true)) (j := (2, true)) (by decide),
        slopeDen_ne (i := (1, true)) (j := (2, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (c * tParam ^ 2 + c * tParam ^ 3 + c ^ 2 * tParam ^ 2 - c ^ 3 + (-3) * c ^ 3 * tParam + (-3) * c ^ 4) * tParam_relation
  · rw [slopeNum_ne (i := (1, true)) (j := (2, true)) (by decide),
        slopeDen_ne (i := (1, true)) (j := (2, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (-c * tParam - c * tParam ^ 2 - c ^ 2 + (-2) * c ^ 2 * tParam + (-3) * c ^ 3 + (-3) * c ^ 3 * tParam + (-9) * c ^ 4) * tParam_relation
theorem chord_1t_3f : IsChordSum (1, true) (3, false) (addAffIdx (1, true) (3, false)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (1, true)) (j := (3, false)) (by decide),
        slopeDen_ne (i := (1, true)) (j := (3, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (c ^ 2 + 4 * c ^ 2 * tParam + 3 * c ^ 2 * tParam ^ 2 + 5 * c ^ 3 + 6 * c ^ 3 * tParam + 3 * c ^ 4 + 9 * c ^ 5 + (-27) * c ^ 6) * tParam_relation
  · rw [slopeNum_ne (i := (1, true)) (j := (3, false)) (by decide),
        slopeDen_ne (i := (1, true)) (j := (3, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (c * tParam + c * tParam ^ 2 - c ^ 2 - c ^ 2 * tParam + 3 * c ^ 3 * tParam + 9 * c ^ 4) * tParam_relation
theorem chord_1t_3t : IsChordSum (1, true) (3, true) (addAffIdx (1, true) (3, true)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (1, true)) (j := (3, true)) (by decide),
        slopeDen_ne (i := (1, true)) (j := (3, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination ((-6) * c ^ 3 + (-9) * c ^ 3 * tParam + (-12) * c ^ 4 + (-9) * c ^ 5 + (-27) * c ^ 6) * tParam_relation
  · rw [slopeNum_ne (i := (1, true)) (j := (3, true)) (by decide),
        slopeDen_ne (i := (1, true)) (j := (3, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination ((-3) * c ^ 3) * tParam_relation
theorem chord_2f_0f : IsChordSum (2, false) (0, false) (addAffIdx (2, false) (0, false)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (2, false)) (j := (0, false)) (by decide),
        slopeDen_ne (i := (2, false)) (j := (0, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (2 * c * tParam + 5 * c * tParam ^ 2 + 3 * c * tParam ^ 3 + c ^ 2 * tParam + c ^ 2 * tParam ^ 2 + (-2) * c ^ 3 + (-3) * c ^ 4) * tParam_relation
  · rw [slopeNum_ne (i := (2, false)) (j := (0, false)) (by decide),
        slopeDen_ne (i := (2, false)) (j := (0, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (-c * tParam - c * tParam ^ 2 + c ^ 2 * tParam + 3 * c ^ 3 + 3 * c ^ 3 * tParam + 9 * c ^ 4) * tParam_relation
theorem chord_2f_0t : IsChordSum (2, false) (0, true) (addAffIdx (2, false) (0, true)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (2, false)) (j := (0, true)) (by decide),
        slopeDen_ne (i := (2, false)) (j := (0, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (2 * c * tParam + 6 * c * tParam ^ 2 + 4 * c * tParam ^ 3 + 8 * c ^ 2 * tParam + 6 * c ^ 2 * tParam ^ 2 + 12 * c ^ 3 + 18 * c ^ 3 * tParam) * tParam_relation
  · rw [slopeNum_ne (i := (2, false)) (j := (0, true)) (by decide),
        slopeDen_ne (i := (2, false)) (j := (0, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination ((-2) * c ^ 2) * tParam_relation
theorem chord_2f_1f : IsChordSum (2, false) (1, false) (addAffIdx (2, false) (1, false)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (2, false)) (j := (1, false)) (by decide),
        slopeDen_ne (i := (2, false)) (j := (1, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (c * tParam + 4 * c * tParam ^ 2 + 3 * c * tParam ^ 3 + c ^ 2 * tParam + c ^ 2 * tParam ^ 2 + 2 * c ^ 3 + (-3) * c ^ 4) * tParam_relation
  · rw [slopeNum_ne (i := (2, false)) (j := (1, false)) (by decide),
        slopeDen_ne (i := (2, false)) (j := (1, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (-c * tParam - c * tParam ^ 2 + c ^ 2 + c ^ 2 * tParam + (-3) * c ^ 3 * tParam + (-9) * c ^ 4) * tParam_relation
theorem chord_2f_1t : IsChordSum (2, false) (1, true) (addAffIdx (2, false) (1, true)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (2, false)) (j := (1, true)) (by decide),
        slopeDen_ne (i := (2, false)) (j := (1, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (2 * c * tParam + 6 * c * tParam ^ 2 + 4 * c * tParam ^ 3 + (-2) * c ^ 2 + 4 * c ^ 2 * tParam + 6 * c ^ 2 * tParam ^ 2 + 6 * c ^ 3 + 18 * c ^ 3 * tParam) * tParam_relation
  · rw [slopeNum_ne (i := (2, false)) (j := (1, true)) (by decide),
        slopeDen_ne (i := (2, false)) (j := (1, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (2 * c ^ 2) * tParam_relation
theorem chord_2f_2f : IsChordSum (2, false) (2, false) (addAffIdx (2, false) (2, false)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_eq (i := (2, false)) (j := (2, false)) (by decide),
        slopeDen_eq (i := (2, false)) (j := (2, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (tParam ^ 3 + 3 * tParam ^ 4 + 3 * tParam ^ 5 + tParam ^ 6 + (-2) * c * tParam + (-24) * c * tParam ^ 2 + (-76) * c * tParam ^ 3 + (-90) * c * tParam ^ 4 + (-36) * c * tParam ^ 5 + (-31) * c ^ 2 * tParam + (-202) * c ^ 2 * tParam ^ 2 + (-342) * c ^ 2 * tParam ^ 3 + (-171) * c ^ 2 * tParam ^ 4 + (-171) * c ^ 3 * tParam + (-513) * c ^ 3 * tParam ^ 2 + (-342) * c ^ 3 * tParam ^ 3 + (-108) * c ^ 4 + (-486) * c ^ 4 * tParam + (-486) * c ^ 4 * tParam ^ 2 + (-54) * c ^ 5 + (-108) * c ^ 5 * tParam) * tParam_relation
  · rw [slopeNum_eq (i := (2, false)) (j := (2, false)) (by decide),
        slopeDen_eq (i := (2, false)) (j := (2, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (-c * tParam + (-3) * c * tParam ^ 2 + (-2) * c * tParam ^ 3 + 2 * c ^ 2 + 3 * c ^ 2 * tParam + 3 * c ^ 2 * tParam ^ 2 + (-3) * c ^ 3 + (-6) * c ^ 3 * tParam) * tParam_relation
theorem chord_2f_2t : IsChordSum (2, false) (2, true) (addAffIdx (2, false) (2, true)) := by
  refine ⟨rfl, ?_⟩
  simp only [secX, secY]
  linear_combination yc_add_yc 2
theorem chord_2f_3f : IsChordSum (2, false) (3, false) (addAffIdx (2, false) (3, false)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (2, false)) (j := (3, false)) (by decide),
        slopeDen_ne (i := (2, false)) (j := (3, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (3 * c * tParam + 8 * c * tParam ^ 2 + 5 * c * tParam ^ 3 + 9 * c ^ 2 * tParam + 11 * c ^ 2 * tParam ^ 2 + 6 * c ^ 3 * tParam + (-6) * c ^ 3 * tParam ^ 2 + 9 * c ^ 4 * tParam + (-18) * c ^ 5 + (-27) * c ^ 6) * tParam_relation
  · rw [slopeNum_ne (i := (2, false)) (j := (3, false)) (by decide),
        slopeDen_ne (i := (2, false)) (j := (3, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (c * tParam + c * tParam ^ 2 - c ^ 2 * tParam + (-3) * c ^ 3 + (-3) * c ^ 3 * tParam + (-9) * c ^ 4) * tParam_relation
theorem chord_2f_3t : IsChordSum (2, false) (3, true) (addAffIdx (2, false) (3, true)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (2, false)) (j := (3, true)) (by decide),
        slopeDen_ne (i := (2, false)) (j := (3, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (2 * c * tParam + 7 * c * tParam ^ 2 + 5 * c * tParam ^ 3 + 2 * c ^ 2 + 13 * c ^ 2 * tParam + 11 * c ^ 2 * tParam ^ 2 + 12 * c ^ 3 + 18 * c ^ 3 * tParam + 6 * c ^ 3 * tParam ^ 2 + (-9) * c ^ 4 + (-9) * c ^ 4 * tParam + 18 * c ^ 5 + (-27) * c ^ 6) * tParam_relation
  · rw [slopeNum_ne (i := (2, false)) (j := (3, true)) (by decide),
        slopeDen_ne (i := (2, false)) (j := (3, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (c * tParam + c * tParam ^ 2 - c ^ 2 - c ^ 2 * tParam + 3 * c ^ 3 * tParam + 9 * c ^ 4) * tParam_relation
theorem chord_2t_0f : IsChordSum (2, true) (0, false) (addAffIdx (2, true) (0, false)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (2, true)) (j := (0, false)) (by decide),
        slopeDen_ne (i := (2, true)) (j := (0, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (c * tParam + 3 * c * tParam ^ 2 + 2 * c * tParam ^ 3 + c ^ 2 + 7 * c ^ 2 * tParam + 6 * c ^ 2 * tParam ^ 2 + 6 * c ^ 3 + 9 * c ^ 3 * tParam) * tParam_relation
  · rw [slopeNum_ne (i := (2, true)) (j := (0, false)) (by decide),
        slopeDen_ne (i := (2, true)) (j := (0, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (c ^ 2) * tParam_relation
theorem chord_2t_0t : IsChordSum (2, true) (0, true) (addAffIdx (2, true) (0, true)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (2, true)) (j := (0, true)) (by decide),
        slopeDen_ne (i := (2, true)) (j := (0, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (c * tParam + 2 * c * tParam ^ 2 + c * tParam ^ 3 + c ^ 2 + 2 * c ^ 2 * tParam + c ^ 2 * tParam ^ 2 + (-2) * c ^ 3 + (-3) * c ^ 3 * tParam + (-3) * c ^ 4) * tParam_relation
  · rw [slopeNum_ne (i := (2, true)) (j := (0, true)) (by decide),
        slopeDen_ne (i := (2, true)) (j := (0, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (c * tParam + c * tParam ^ 2 + c ^ 2 + 2 * c ^ 2 * tParam + (-3) * c ^ 3 * tParam + (-9) * c ^ 4) * tParam_relation
theorem chord_2t_1f : IsChordSum (2, true) (1, false) (addAffIdx (2, true) (1, false)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (2, true)) (j := (1, false)) (by decide),
        slopeDen_ne (i := (2, true)) (j := (1, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (c * tParam + 3 * c * tParam ^ 2 + 2 * c * tParam ^ 3 + 5 * c ^ 2 * tParam + 6 * c ^ 2 * tParam ^ 2 + 3 * c ^ 3 + 9 * c ^ 3 * tParam) * tParam_relation
  · rw [slopeNum_ne (i := (2, true)) (j := (1, false)) (by decide),
        slopeDen_ne (i := (2, true)) (j := (1, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (-c ^ 2) * tParam_relation
theorem chord_2t_1t : IsChordSum (2, true) (1, true) (addAffIdx (2, true) (1, true)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (2, true)) (j := (1, true)) (by decide),
        slopeDen_ne (i := (2, true)) (j := (1, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (c * tParam ^ 2 + c * tParam ^ 3 + c ^ 2 * tParam ^ 2 - c ^ 3 + (-3) * c ^ 3 * tParam + (-3) * c ^ 4) * tParam_relation
  · rw [slopeNum_ne (i := (2, true)) (j := (1, true)) (by decide),
        slopeDen_ne (i := (2, true)) (j := (1, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (c * tParam + c * tParam ^ 2 + c ^ 2 + 2 * c ^ 2 * tParam + 3 * c ^ 3 + 3 * c ^ 3 * tParam + 9 * c ^ 4) * tParam_relation
theorem chord_2t_2f : IsChordSum (2, true) (2, false) (addAffIdx (2, true) (2, false)) := by
  refine ⟨rfl, ?_⟩
  simp only [secX, secY]
  linear_combination yc_add_yc 2
theorem chord_2t_2t : IsChordSum (2, true) (2, true) (addAffIdx (2, true) (2, true)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_eq (i := (2, true)) (j := (2, true)) (by decide),
        slopeDen_eq (i := (2, true)) (j := (2, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (tParam ^ 3 + 3 * tParam ^ 4 + 3 * tParam ^ 5 + tParam ^ 6 - c * tParam + (-9) * c * tParam ^ 2 + (-26) * c * tParam ^ 3 + (-30) * c * tParam ^ 4 + (-12) * c * tParam ^ 5 - c ^ 2 + (-25) * c ^ 2 * tParam + (-124) * c ^ 2 * tParam ^ 2 + (-198) * c ^ 2 * tParam ^ 3 + (-99) * c ^ 2 * tParam ^ 4 + (-15) * c ^ 3 + (-156) * c ^ 3 * tParam + (-378) * c ^ 3 * tParam ^ 2 + (-252) * c ^ 3 * tParam ^ 3 + (-63) * c ^ 4 + (-270) * c ^ 4 * tParam + (-270) * c ^ 4 * tParam ^ 2 + (-27) * c ^ 5 + (-54) * c ^ 5 * tParam) * tParam_relation
  · rw [slopeNum_eq (i := (2, true)) (j := (2, true)) (by decide),
        slopeDen_eq (i := (2, true)) (j := (2, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (c * tParam + 3 * c * tParam ^ 2 + 2 * c * tParam ^ 3 + 3 * c ^ 2 * tParam + 3 * c ^ 2 * tParam ^ 2 + 3 * c ^ 3 + 6 * c ^ 3 * tParam) * tParam_relation
theorem chord_2t_3f : IsChordSum (2, true) (3, false) (addAffIdx (2, true) (3, false)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (2, true)) (j := (3, false)) (by decide),
        slopeDen_ne (i := (2, true)) (j := (3, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (c * tParam + 4 * c * tParam ^ 2 + 3 * c * tParam ^ 3 + 2 * c ^ 2 + 11 * c ^ 2 * tParam + 11 * c ^ 2 * tParam ^ 2 + 6 * c ^ 3 + 12 * c ^ 3 * tParam + 6 * c ^ 3 * tParam ^ 2 + 9 * c ^ 4 * tParam + 18 * c ^ 5 + (-27) * c ^ 6) * tParam_relation
  · rw [slopeNum_ne (i := (2, true)) (j := (3, false)) (by decide),
        slopeDen_ne (i := (2, true)) (j := (3, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (-c * tParam - c * tParam ^ 2 - c ^ 2 + (-2) * c ^ 2 * tParam + (-3) * c ^ 3 + (-3) * c ^ 3 * tParam + (-9) * c ^ 4) * tParam_relation
theorem chord_2t_3t : IsChordSum (2, true) (3, true) (addAffIdx (2, true) (3, true)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (2, true)) (j := (3, true)) (by decide),
        slopeDen_ne (i := (2, true)) (j := (3, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (2 * c * tParam + 5 * c * tParam ^ 2 + 3 * c * tParam ^ 3 + 2 * c ^ 2 + 11 * c ^ 2 * tParam + 11 * c ^ 2 * tParam ^ 2 + (-6) * c ^ 3 * tParam ^ 2 + (-9) * c ^ 4 + (-9) * c ^ 4 * tParam + (-18) * c ^ 5 + (-27) * c ^ 6) * tParam_relation
  · rw [slopeNum_ne (i := (2, true)) (j := (3, true)) (by decide),
        slopeDen_ne (i := (2, true)) (j := (3, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (-c * tParam - c * tParam ^ 2 - c ^ 2 + (-2) * c ^ 2 * tParam + 3 * c ^ 3 * tParam + 9 * c ^ 4) * tParam_relation
theorem chord_3f_0f : IsChordSum (3, false) (0, false) (addAffIdx (3, false) (0, false)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (3, false)) (j := (0, false)) (by decide),
        slopeDen_ne (i := (3, false)) (j := (0, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (2 * c ^ 2 * tParam + 3 * c ^ 2 * tParam ^ 2 + c ^ 3 + 6 * c ^ 3 * tParam + 3 * c ^ 4 + (-9) * c ^ 5 + (-27) * c ^ 6) * tParam_relation
  · rw [slopeNum_ne (i := (3, false)) (j := (0, false)) (by decide),
        slopeDen_ne (i := (3, false)) (j := (0, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (c * tParam + c * tParam ^ 2 + c ^ 2 + 2 * c ^ 2 * tParam + (-3) * c ^ 3 * tParam + (-9) * c ^ 4) * tParam_relation
theorem chord_3f_0t : IsChordSum (3, false) (0, true) (addAffIdx (3, false) (0, true)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (3, false)) (j := (0, true)) (by decide),
        slopeDen_ne (i := (3, false)) (j := (0, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination ((-3) * c ^ 3 + (-9) * c ^ 3 * tParam + (-12) * c ^ 4 + 9 * c ^ 5 + (-27) * c ^ 6) * tParam_relation
  · rw [slopeNum_ne (i := (3, false)) (j := (0, true)) (by decide),
        slopeDen_ne (i := (3, false)) (j := (0, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (3 * c ^ 3) * tParam_relation
theorem chord_3f_1f : IsChordSum (3, false) (1, false) (addAffIdx (3, false) (1, false)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (3, false)) (j := (1, false)) (by decide),
        slopeDen_ne (i := (3, false)) (j := (1, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination ((-6) * c ^ 3 + (-9) * c ^ 3 * tParam + (-12) * c ^ 4 + (-9) * c ^ 5 + (-27) * c ^ 6) * tParam_relation
  · rw [slopeNum_ne (i := (3, false)) (j := (1, false)) (by decide),
        slopeDen_ne (i := (3, false)) (j := (1, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination ((-3) * c ^ 3) * tParam_relation
theorem chord_3f_1t : IsChordSum (3, false) (1, true) (addAffIdx (3, false) (1, true)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (3, false)) (j := (1, true)) (by decide),
        slopeDen_ne (i := (3, false)) (j := (1, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (c ^ 2 + 4 * c ^ 2 * tParam + 3 * c ^ 2 * tParam ^ 2 + 5 * c ^ 3 + 6 * c ^ 3 * tParam + 3 * c ^ 4 + 9 * c ^ 5 + (-27) * c ^ 6) * tParam_relation
  · rw [slopeNum_ne (i := (3, false)) (j := (1, true)) (by decide),
        slopeDen_ne (i := (3, false)) (j := (1, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (-c * tParam - c * tParam ^ 2 + c ^ 2 + c ^ 2 * tParam + (-3) * c ^ 3 * tParam + (-9) * c ^ 4) * tParam_relation
theorem chord_3f_2f : IsChordSum (3, false) (2, false) (addAffIdx (3, false) (2, false)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (3, false)) (j := (2, false)) (by decide),
        slopeDen_ne (i := (3, false)) (j := (2, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (3 * c * tParam + 8 * c * tParam ^ 2 + 5 * c * tParam ^ 3 + 9 * c ^ 2 * tParam + 11 * c ^ 2 * tParam ^ 2 + 6 * c ^ 3 * tParam + (-6) * c ^ 3 * tParam ^ 2 + 9 * c ^ 4 * tParam + (-18) * c ^ 5 + (-27) * c ^ 6) * tParam_relation
  · rw [slopeNum_ne (i := (3, false)) (j := (2, false)) (by decide),
        slopeDen_ne (i := (3, false)) (j := (2, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (-c * tParam - c * tParam ^ 2 + c ^ 2 * tParam + 3 * c ^ 3 + 3 * c ^ 3 * tParam + 9 * c ^ 4) * tParam_relation
theorem chord_3f_2t : IsChordSum (3, false) (2, true) (addAffIdx (3, false) (2, true)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (3, false)) (j := (2, true)) (by decide),
        slopeDen_ne (i := (3, false)) (j := (2, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (c * tParam + 4 * c * tParam ^ 2 + 3 * c * tParam ^ 3 + 2 * c ^ 2 + 11 * c ^ 2 * tParam + 11 * c ^ 2 * tParam ^ 2 + 6 * c ^ 3 + 12 * c ^ 3 * tParam + 6 * c ^ 3 * tParam ^ 2 + 9 * c ^ 4 * tParam + 18 * c ^ 5 + (-27) * c ^ 6) * tParam_relation
  · rw [slopeNum_ne (i := (3, false)) (j := (2, true)) (by decide),
        slopeDen_ne (i := (3, false)) (j := (2, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (c * tParam + c * tParam ^ 2 + c ^ 2 + 2 * c ^ 2 * tParam + 3 * c ^ 3 + 3 * c ^ 3 * tParam + 9 * c ^ 4) * tParam_relation
theorem chord_3f_3f : IsChordSum (3, false) (3, false) (addAffIdx (3, false) (3, false)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_eq (i := (3, false)) (j := (3, false)) (by decide),
        slopeDen_eq (i := (3, false)) (j := (3, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (3 * c ^ 3 + 6 * c ^ 3 * tParam + (-54) * c ^ 4 + (-243) * c ^ 4 * tParam + (-243) * c ^ 4 * tParam ^ 2 + (-216) * c ^ 5 + (-432) * c ^ 5 * tParam + (-162) * c ^ 6 + (-486) * c ^ 7 + (-972) * c ^ 7 * tParam + (-729) * c ^ 8) * tParam_relation
  · rw [slopeNum_eq (i := (3, false)) (j := (3, false)) (by decide),
        slopeDen_eq (i := (3, false)) (j := (3, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (0) * tParam_relation
theorem chord_3f_3t : IsChordSum (3, false) (3, true) (addAffIdx (3, false) (3, true)) := by
  refine ⟨rfl, ?_⟩
  simp only [secX, secY]
  linear_combination yc_add_yc 3
theorem chord_3t_0f : IsChordSum (3, true) (0, false) (addAffIdx (3, true) (0, false)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (3, true)) (j := (0, false)) (by decide),
        slopeDen_ne (i := (3, true)) (j := (0, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination ((-3) * c ^ 3 + (-9) * c ^ 3 * tParam + (-12) * c ^ 4 + 9 * c ^ 5 + (-27) * c ^ 6) * tParam_relation
  · rw [slopeNum_ne (i := (3, true)) (j := (0, false)) (by decide),
        slopeDen_ne (i := (3, true)) (j := (0, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination ((-3) * c ^ 3) * tParam_relation
theorem chord_3t_0t : IsChordSum (3, true) (0, true) (addAffIdx (3, true) (0, true)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (3, true)) (j := (0, true)) (by decide),
        slopeDen_ne (i := (3, true)) (j := (0, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (2 * c ^ 2 * tParam + 3 * c ^ 2 * tParam ^ 2 + c ^ 3 + 6 * c ^ 3 * tParam + 3 * c ^ 4 + (-9) * c ^ 5 + (-27) * c ^ 6) * tParam_relation
  · rw [slopeNum_ne (i := (3, true)) (j := (0, true)) (by decide),
        slopeDen_ne (i := (3, true)) (j := (0, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (-c * tParam - c * tParam ^ 2 + c ^ 2 * tParam + 3 * c ^ 3 + 3 * c ^ 3 * tParam + 9 * c ^ 4) * tParam_relation
theorem chord_3t_1f : IsChordSum (3, true) (1, false) (addAffIdx (3, true) (1, false)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (3, true)) (j := (1, false)) (by decide),
        slopeDen_ne (i := (3, true)) (j := (1, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (c ^ 2 + 4 * c ^ 2 * tParam + 3 * c ^ 2 * tParam ^ 2 + 5 * c ^ 3 + 6 * c ^ 3 * tParam + 3 * c ^ 4 + 9 * c ^ 5 + (-27) * c ^ 6) * tParam_relation
  · rw [slopeNum_ne (i := (3, true)) (j := (1, false)) (by decide),
        slopeDen_ne (i := (3, true)) (j := (1, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (c * tParam + c * tParam ^ 2 + c ^ 2 + 2 * c ^ 2 * tParam + 3 * c ^ 3 + 3 * c ^ 3 * tParam + 9 * c ^ 4) * tParam_relation
theorem chord_3t_1t : IsChordSum (3, true) (1, true) (addAffIdx (3, true) (1, true)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (3, true)) (j := (1, true)) (by decide),
        slopeDen_ne (i := (3, true)) (j := (1, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination ((-6) * c ^ 3 + (-9) * c ^ 3 * tParam + (-12) * c ^ 4 + (-9) * c ^ 5 + (-27) * c ^ 6) * tParam_relation
  · rw [slopeNum_ne (i := (3, true)) (j := (1, true)) (by decide),
        slopeDen_ne (i := (3, true)) (j := (1, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (3 * c ^ 3) * tParam_relation
theorem chord_3t_2f : IsChordSum (3, true) (2, false) (addAffIdx (3, true) (2, false)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (3, true)) (j := (2, false)) (by decide),
        slopeDen_ne (i := (3, true)) (j := (2, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (2 * c * tParam + 7 * c * tParam ^ 2 + 5 * c * tParam ^ 3 + 2 * c ^ 2 + 13 * c ^ 2 * tParam + 11 * c ^ 2 * tParam ^ 2 + 12 * c ^ 3 + 18 * c ^ 3 * tParam + 6 * c ^ 3 * tParam ^ 2 + (-9) * c ^ 4 + (-9) * c ^ 4 * tParam + 18 * c ^ 5 + (-27) * c ^ 6) * tParam_relation
  · rw [slopeNum_ne (i := (3, true)) (j := (2, false)) (by decide),
        slopeDen_ne (i := (3, true)) (j := (2, false)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (-c * tParam - c * tParam ^ 2 + c ^ 2 + c ^ 2 * tParam + (-3) * c ^ 3 * tParam + (-9) * c ^ 4) * tParam_relation
theorem chord_3t_2t : IsChordSum (3, true) (2, true) (addAffIdx (3, true) (2, true)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_ne (i := (3, true)) (j := (2, true)) (by decide),
        slopeDen_ne (i := (3, true)) (j := (2, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (2 * c * tParam + 5 * c * tParam ^ 2 + 3 * c * tParam ^ 3 + 2 * c ^ 2 + 11 * c ^ 2 * tParam + 11 * c ^ 2 * tParam ^ 2 + (-6) * c ^ 3 * tParam ^ 2 + (-9) * c ^ 4 + (-9) * c ^ 4 * tParam + (-18) * c ^ 5 + (-27) * c ^ 6) * tParam_relation
  · rw [slopeNum_ne (i := (3, true)) (j := (2, true)) (by decide),
        slopeDen_ne (i := (3, true)) (j := (2, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (c * tParam + c * tParam ^ 2 + c ^ 2 + 2 * c ^ 2 * tParam + (-3) * c ^ 3 * tParam + (-9) * c ^ 4) * tParam_relation
theorem chord_3t_3f : IsChordSum (3, true) (3, false) (addAffIdx (3, true) (3, false)) := by
  refine ⟨rfl, ?_⟩
  simp only [secX, secY]
  linear_combination yc_add_yc 3
theorem chord_3t_3t : IsChordSum (3, true) (3, true) (addAffIdx (3, true) (3, true)) := by
  refine ⟨?_, ?_⟩
  · rw [slopeNum_eq (i := (3, true)) (j := (3, true)) (by decide),
        slopeDen_eq (i := (3, true)) (j := (3, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (3 * c ^ 3 + 6 * c ^ 3 * tParam + (-54) * c ^ 4 + (-243) * c ^ 4 * tParam + (-243) * c ^ 4 * tParam ^ 2 + (-216) * c ^ 5 + (-432) * c ^ 5 * tParam + (-162) * c ^ 6 + (-486) * c ^ 7 + (-972) * c ^ 7 * tParam + (-729) * c ^ 8) * tParam_relation
  · rw [slopeNum_eq (i := (3, true)) (j := (3, true)) (by decide),
        slopeDen_eq (i := (3, true)) (j := (3, true)) (by decide)]
    simp only [secX, secY, xc, yc, a1_formula, a3_ct]
    linear_combination (0) * tParam_relation

theorem addAffIdx_spec : ∀ i j : Fin 4 × Bool, IsChordSum i j (addAffIdx i j)
  | (0, false), (0, false) => chord_0f_0f
  | (0, false), (0, true) => chord_0f_0t
  | (0, false), (1, false) => chord_0f_1f
  | (0, false), (1, true) => chord_0f_1t
  | (0, false), (2, false) => chord_0f_2f
  | (0, false), (2, true) => chord_0f_2t
  | (0, false), (3, false) => chord_0f_3f
  | (0, false), (3, true) => chord_0f_3t
  | (0, true), (0, false) => chord_0t_0f
  | (0, true), (0, true) => chord_0t_0t
  | (0, true), (1, false) => chord_0t_1f
  | (0, true), (1, true) => chord_0t_1t
  | (0, true), (2, false) => chord_0t_2f
  | (0, true), (2, true) => chord_0t_2t
  | (0, true), (3, false) => chord_0t_3f
  | (0, true), (3, true) => chord_0t_3t
  | (1, false), (0, false) => chord_1f_0f
  | (1, false), (0, true) => chord_1f_0t
  | (1, false), (1, false) => chord_1f_1f
  | (1, false), (1, true) => chord_1f_1t
  | (1, false), (2, false) => chord_1f_2f
  | (1, false), (2, true) => chord_1f_2t
  | (1, false), (3, false) => chord_1f_3f
  | (1, false), (3, true) => chord_1f_3t
  | (1, true), (0, false) => chord_1t_0f
  | (1, true), (0, true) => chord_1t_0t
  | (1, true), (1, false) => chord_1t_1f
  | (1, true), (1, true) => chord_1t_1t
  | (1, true), (2, false) => chord_1t_2f
  | (1, true), (2, true) => chord_1t_2t
  | (1, true), (3, false) => chord_1t_3f
  | (1, true), (3, true) => chord_1t_3t
  | (2, false), (0, false) => chord_2f_0f
  | (2, false), (0, true) => chord_2f_0t
  | (2, false), (1, false) => chord_2f_1f
  | (2, false), (1, true) => chord_2f_1t
  | (2, false), (2, false) => chord_2f_2f
  | (2, false), (2, true) => chord_2f_2t
  | (2, false), (3, false) => chord_2f_3f
  | (2, false), (3, true) => chord_2f_3t
  | (2, true), (0, false) => chord_2t_0f
  | (2, true), (0, true) => chord_2t_0t
  | (2, true), (1, false) => chord_2t_1f
  | (2, true), (1, true) => chord_2t_1t
  | (2, true), (2, false) => chord_2t_2f
  | (2, true), (2, true) => chord_2t_2t
  | (2, true), (3, false) => chord_2t_3f
  | (2, true), (3, true) => chord_2t_3t
  | (3, false), (0, false) => chord_3f_0f
  | (3, false), (0, true) => chord_3f_0t
  | (3, false), (1, false) => chord_3f_1f
  | (3, false), (1, true) => chord_3f_1t
  | (3, false), (2, false) => chord_3f_2f
  | (3, false), (2, true) => chord_3f_2t
  | (3, false), (3, false) => chord_3f_3f
  | (3, false), (3, true) => chord_3f_3t
  | (3, true), (0, false) => chord_3t_0f
  | (3, true), (0, true) => chord_3t_0t
  | (3, true), (1, false) => chord_3t_1f
  | (3, true), (1, true) => chord_3t_1t
  | (3, true), (2, false) => chord_3t_2f
  | (3, true), (2, true) => chord_3t_2t
  | (3, true), (3, false) => chord_3t_3f
  | (3, true), (3, true) => chord_3t_3t


/-! ## Uniqueness -/

/-- The chord–tangent relation determines the coordinates of the sum: the slope
denominator is a unit, so the two identities have at most one solution. -/
theorem IsChordSum_unique {i j k l : Fin 4 × Bool}
    (hk : IsChordSum i j (Sum.inr k)) (hl : IsChordSum i j (Sum.inr l)) :
    secX k = secX l ∧ secY k = secY l := by
  obtain ⟨hk1, hk2⟩ := hk
  obtain ⟨hl1, hl2⟩ := hl
  have hd : IsUnit (slopeDen i j ^ 2) := (slopeDen_isUnit i j).pow 2
  have hx : secX k = secX l := by
    have h : (secX k - secX l) * slopeDen i j ^ 2 = 0 := by
      linear_combination hk1 - hl1
    exact sub_eq_zero.mp ((hd.mul_left_eq_zero).mp h)
  refine ⟨hx, ?_⟩
  have h : (secY k - secY l) * slopeDen i j = 0 := by
    linear_combination hk2 - hl2 - a1 * slopeDen i j * hx - slopeNum i j * hx
  exact sub_eq_zero.mp (((slopeDen_isUnit i j).mul_left_eq_zero).mp h)

/-! ## The index group -/

/-- The index set of the nine universal three-torsion sections. -/
def SecIdx : Type := Unit ⊕ (Fin 4 × Bool)

instance : DecidableEq SecIdx := inferInstanceAs (DecidableEq (Unit ⊕ (Fin 4 × Bool)))
instance : Fintype SecIdx := inferInstanceAs (Fintype (Unit ⊕ (Fin 4 × Bool)))

/-- The origin, i.e. the point at infinity. -/
def secZero : SecIdx := Sum.inl ()

/-- Chord–tangent addition of two of the nine sections. -/
def addIdx : SecIdx → SecIdx → SecIdx
  | Sum.inl _, j => j
  | Sum.inr i, Sum.inl _ => Sum.inr i
  | Sum.inr i, Sum.inr j => addAffIdx i j

/-- The Weierstrass involution on the nine sections. -/
def negIdx : SecIdx → SecIdx
  | Sum.inl _ => Sum.inl ()
  | Sum.inr (k, s) => Sum.inr (k, !s)

theorem addIdx_assoc : ∀ a b c : SecIdx, addIdx (addIdx a b) c = addIdx a (addIdx b c) := by
  decide

theorem addIdx_comm : ∀ a b : SecIdx, addIdx a b = addIdx b a := by decide

theorem addIdx_zero : ∀ a : SecIdx, addIdx a secZero = a := by decide

theorem zero_addIdx : ∀ a : SecIdx, addIdx secZero a = a := by decide

theorem addIdx_left_neg : ∀ a : SecIdx, addIdx (negIdx a) a = secZero := by decide

/-- Iterated chord–tangent addition. -/
def nsmulIdx : ℕ → SecIdx → SecIdx
  | 0, _ => secZero
  | n + 1, a => addIdx (nsmulIdx n a) a

/-- Iterated chord–tangent addition, with integer multiplicities. -/
def zsmulIdx : ℤ → SecIdx → SecIdx
  | Int.ofNat n, a => nsmulIdx n a
  | Int.negSucc n, a => negIdx (nsmulIdx (n + 1) a)

/-- **The nine sections form a group under the chord–tangent law of the
universal curve.** -/
instance : AddCommGroup SecIdx where
  add := addIdx
  add_assoc := addIdx_assoc
  zero := secZero
  zero_add := zero_addIdx
  add_zero := addIdx_zero
  neg := negIdx
  neg_add_cancel := addIdx_left_neg
  add_comm := addIdx_comm
  nsmul := nsmulIdx
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := zsmulIdx
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  sub := fun a b => addIdx a (negIdx b)
  sub_eq_add_neg := fun _ _ => rfl

@[simp] theorem SecIdx_add_def (a b : SecIdx) : a + b = addIdx a b := rfl

@[simp] theorem SecIdx_zero_def : (0 : SecIdx) = secZero := rfl

/-- The labelling of the nine sections by `(ℤ/3ℤ)²` used to define the
universal level-three basis is an isomorphism of groups, where `SecIdx` carries
the curve's own chord–tangent addition. -/
def secIdxEquiv : (ZMod 3 × ZMod 3) ≃+ SecIdx where
  toFun := toIdx
  invFun := ofIdx
  left_inv := ofIdx_toIdx
  right_inv := toIdx_ofIdx
  map_add' := by decide

@[simp] theorem secIdxEquiv_apply (g : ZMod 3 × ZMod 3) : secIdxEquiv g = toIdx g := rfl

@[simp] theorem secIdxEquiv_symm_apply (i : SecIdx) : secIdxEquiv.symm i = ofIdx i := rfl

/-- The first universal section `(0,0)` is the image of `(1,0)`. -/
theorem secIdxEquiv_one_zero : secIdxEquiv (1, 0) = Sum.inr (0, false) := by decide

/-- The second universal section `(C, B+C)` is the image of `(0,1)`. -/
theorem secIdxEquiv_zero_one : secIdxEquiv (0, 1) = Sum.inr (1, false) := by decide

/-! ## Arbitrary base change -/

section BaseChange

variable {A : Type*} [CommRing A] (phi : CoordinateRing →+* A)

/-- **The chord–tangent identities are preserved by an arbitrary base change**
(affine case).  Every identity of `IsChordSum` is an identity in
`CoordinateRing`, hence maps to the corresponding identity for the base-changed
family. -/
theorem IsChordSum_map_inr {i j k : Fin 4 × Bool} (h : IsChordSum i j (Sum.inr k)) :
    (phi (secX k) + phi (secX i) + phi (secX j)) * phi (slopeDen i j) ^ 2
        = phi (slopeNum i j) ^ 2 + phi a1 * phi (slopeNum i j) * phi (slopeDen i j)
      ∧ (phi (secY k) + phi a1 * phi (secX k) + phi a3 + phi (secY i))
          * phi (slopeDen i j)
        = -(phi (slopeNum i j) * (phi (secX k) - phi (secX i))) := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · have := congrArg phi h1
    simpa using! this
  · have := congrArg phi h2
    simpa using! this

/-- **The chord–tangent identities are preserved by an arbitrary base change**
(the case of two sections summing to the origin). -/
theorem IsChordSum_map_inl {i j : Fin 4 × Bool} (h : IsChordSum i j (Sum.inl ())) :
    phi (secX i) = phi (secX j) ∧
      phi (secY i) + phi (secY j) + phi a1 * phi (secX i) + phi a3 = 0 := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by rw [h1], ?_⟩
  have := congrArg phi h2
  simpa using! this

end BaseChange

end

end StandardModularFineLevelThreeScheme
end VasiuICM
