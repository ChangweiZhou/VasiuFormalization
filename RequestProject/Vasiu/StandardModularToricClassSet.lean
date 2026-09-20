import RequestProject.Vasiu.StandardModularMultiplicativePoints
import RequestProject.Vasiu.StandardModularIdeleFactorization
import RequestProject.Vasiu.StandardModularPrincipalLevelEquality
import RequestProject.Vasiu.StandardModularIntegralResidueThree

/-!
# The toric class set at the exact production level is a singleton

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.2.7(3): in the *toric-part replacement* the target
  Shimura pair is `(G₁ × 𝔾ₘ, X₁ × {pt})`; the toric factor contributes to
  `Sh_{H₂}(G₂,X₂)` exactly the idele class set `ℚ^× \ 𝔸_f^× / H₂^{tor}`.
* `Vasiu_integral_models_streamlined.tex`, §8.1, and Va3 Lemma 6.2.3, which
  consume the resulting finite map of the toric target to the Hodge cover.

**What is proved here** is the exact arithmetic theorem demanded by the
round-2 audit, at the *exact production toric level*
`multiplicativePrimeToPAssembledPrincipalSubgroup p hp 3`
(integral at every finite place and congruent to `1` modulo three away from
`p`, for `p ≥ 5`):

`toric_double_coset_singleton` —
every finite-adelic point of `𝔾ₘ` is a rational point times a point of the
exact toric level; equivalently `ℚ^× \ 𝔸_f^× / H^{tor}` has exactly one
element (`toricClassSet_unique`).

The argument is assembled from actual repository theorems, not by citation:

* `𝔸_f^× = ℚ^× · Ẑ^×`
  (`StandardModularIdeleFactorization.exists_rational_mul_integralUnit`, itself
  obtained from the proved rank-two lattice saturation of `GL₂`);
* the residue computation `(ℤ/3)ˣ = {±1}`, applied to the level-three residue
  of an integral idele
  (`StandardModularIntegralResidueThree.integralFiniteAdeleModThree`);
* the identification of divisibility by three in the full integral adeles with
  the away-from-`p` congruence of the production level
  (`finiteAdeleIntegralMultiple_iff_away`, valid because `3` is coprime to
  `p ≥ 5`).
-/

noncomputable section

namespace VasiuICM
namespace StandardModularToricClassSet

open StandardModularMultiplicativePoints StandardModularIdeleFactorization
open AffineGroupHopf LaurentPolynomial

/-! ## The integral product maps to the adeles as a ring -/

theorem integralMap_mul (a b : RationalFiniteAdeleIntegralProduct) :
    rationalFiniteAdeleIntegralMap (a * b) =
      rationalFiniteAdeleIntegralMap a * rationalFiniteAdeleIntegralMap b := by
  apply Subtype.ext
  funext v
  rfl

theorem integralMap_one :
    rationalFiniteAdeleIntegralMap (1 : RationalFiniteAdeleIntegralProduct) = 1 := by
  apply Subtype.ext
  funext v
  rfl

/-! ## The level-three residue of an integral idele is `±1` -/

/-- **The level-three residue of an integral idele is a global unit `±1`.**

If `w` is a finite adele which is integral together with its inverse, then its
residue modulo the level-three place is `1` or `-1`: this is `(ℤ/3)ˣ = {±1}`
at the exact production level. -/
theorem exists_sign_mul_sub_one_multiple_three
    (w : RationalFiniteAdeleRingˣ)
    (hw : (w : RationalFiniteAdeleRing) ∈ rationalFiniteAdeleIntegralSet)
    (hwinv : ((w⁻¹ : RationalFiniteAdeleRingˣ) : RationalFiniteAdeleRing) ∈
      rationalFiniteAdeleIntegralSet) :
    ∃ s : ℚˣ, ((s : ℚ) = 1 ∨ (s : ℚ) = -1) ∧
      finiteAdeleIntegralMultiple 3
        (algebraMap ℚ RationalFiniteAdeleRing (s : ℚ) * (w : RationalFiniteAdeleRing) - 1) := by
  classical
  obtain ⟨W, hW⟩ := hw
  obtain ⟨W', hW'⟩ := hwinv
  have hWW' : W * W' = 1 := by
    apply rationalFiniteAdeleIntegralMap_injective
    rw [integralMap_mul, hW, hW', integralMap_one]
    exact w.mul_inv
  have hres : integralFiniteAdeleModThree W * integralFiniteAdeleModThree W' = 1 := by
    rw [← map_mul, hWW', map_one]
  have hsign : integralFiniteAdeleModThree W = 1 ∨ integralFiniteAdeleModThree W = -1 := by
    have hdec : ∀ a b : ZMod 3, a * b = 1 → a = 1 ∨ a = -1 := by decide
    exact hdec _ _ hres
  -- choose the global sign
  refine ⟨if integralFiniteAdeleModThree W = 1 then 1 else -1, ?_, ?_⟩
  · split <;> simp
  · have key : ∀ (s : ℚˣ) (Z : RationalFiniteAdeleIntegralProduct),
        rationalFiniteAdeleIntegralMap Z = (w : RationalFiniteAdeleRing) →
        integralFiniteAdeleModThree Z = 1 → (s : ℚ) = 1 →
        finiteAdeleIntegralMultiple 3
          (algebraMap ℚ RationalFiniteAdeleRing (s : ℚ) *
            (w : RationalFiniteAdeleRing) - 1) := by
      intro s Z hZ hres1 hs1
      have h0 : integralFiniteAdeleModThree (Z - 1) = 0 := by
        rw [map_sub, hres1, map_one, sub_self]
      have hmul := (integralFiniteAdeleModThree_eq_zero_iff_multiple (Z - 1)).mp h0
      have hcoe : rationalFiniteAdeleIntegralMap (Z - 1) =
          (w : RationalFiniteAdeleRing) - 1 := by
        have : rationalFiniteAdeleIntegralMap (Z - 1) =
            rationalFiniteAdeleIntegralMap Z - rationalFiniteAdeleIntegralMap 1 := by
          apply Subtype.ext
          funext v
          rfl
        rw [this, hZ, integralMap_one]
      rw [hcoe] at hmul
      rw [hs1, map_one, one_mul]
      exact hmul
    by_cases hcase : integralFiniteAdeleModThree W = 1
    · rw [if_pos hcase]
      exact key 1 W hW hcase rfl
    · rw [if_neg hcase]
      have hneg : integralFiniteAdeleModThree W = -1 := hsign.resolve_left hcase
      -- replace `W` by `-W`, whose residue is `1`
      have hZ : rationalFiniteAdeleIntegralMap (-W) =
          algebraMap ℚ RationalFiniteAdeleRing ((-1 : ℚˣ) : ℚ) *
            (w : RationalFiniteAdeleRing) := by
        have hminus : rationalFiniteAdeleIntegralMap (-W) =
            -rationalFiniteAdeleIntegralMap W := by
          apply Subtype.ext
          funext v
          rfl
        rw [hminus, hW]
        push_cast
        simp
      have hres1 : integralFiniteAdeleModThree (-W) = 1 := by
        rw [map_neg, hneg, neg_neg]
      have h0 : integralFiniteAdeleModThree ((-W) - 1) = 0 := by
        rw [map_sub, hres1, map_one, sub_self]
      have hmul := (integralFiniteAdeleModThree_eq_zero_iff_multiple ((-W) - 1)).mp h0
      have hcoe : rationalFiniteAdeleIntegralMap ((-W) - 1) =
          algebraMap ℚ RationalFiniteAdeleRing ((-1 : ℚˣ) : ℚ) *
            (w : RationalFiniteAdeleRing) - 1 := by
        have hsub : rationalFiniteAdeleIntegralMap ((-W) - 1) =
            rationalFiniteAdeleIntegralMap (-W) - rationalFiniteAdeleIntegralMap 1 := by
          apply Subtype.ext
          funext v
          rfl
        rw [hsub, hZ, integralMap_one]
      rw [hcoe] at hmul
      exact hmul

/-! ## Membership in the exact toric production level -/

variable {p : ℕ}

/-- Integral finite adeles restrict to integral away-from-`p` adeles. -/
theorem awayRestriction_mem_integral (hp : p.Prime) {x : RationalFiniteAdeleRing}
    (hx : x ∈ rationalFiniteAdeleIntegralSet) :
    rationalFiniteAdeleAwayRestriction p hp x ∈ rationalAwayFromPIntegralSet p hp := by
  rw [RationalAwayFromPIntegralSet.mem_iff]
  intro v
  exact (RationalFiniteAdeleIntegralSet.mem_iff _).mp hx v.1

/-- **The exact toric production level, in terms of the associated unit.**

A point of `𝔾ₘ(𝔸_f)` lies in the assembled principal level-three subgroup iff
its unit and the inverse unit are integral and congruent to `1` modulo three. -/
theorem mem_toricLevel_of_unit (hp : p.Prime) (hp5 : 5 ≤ p)
    (g : MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing)
    (hint : ((unitOfPoint g : RationalFiniteAdeleRingˣ) : RationalFiniteAdeleRing) ∈
      rationalFiniteAdeleIntegralSet)
    (hintinv : (((unitOfPoint g)⁻¹ : RationalFiniteAdeleRingˣ) : RationalFiniteAdeleRing) ∈
      rationalFiniteAdeleIntegralSet)
    (hcongr : finiteAdeleIntegralMultiple 3
      (((unitOfPoint g : RationalFiniteAdeleRingˣ) : RationalFiniteAdeleRing) - 1))
    (hcongrinv : finiteAdeleIntegralMultiple 3
      ((((unitOfPoint g)⁻¹ : RationalFiniteAdeleRingˣ) : RationalFiniteAdeleRing) - 1)) :
    g ∈ multiplicativePrimeToPAssembledPrincipalSubgroup p hp 3 := by
  have hcop : p.Coprime 3 := (three_coprime_of_prime_five_le p hp hp5).symm
  have hx1 : g (T 1) = ((unitOfPoint g : RationalFiniteAdeleRingˣ) : RationalFiniteAdeleRing) := rfl
  have hx2 : g (T (-1)) =
      (((unitOfPoint g)⁻¹ : RationalFiniteAdeleRingˣ) : RationalFiniteAdeleRing) := rfl
  refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
  · exact ⟨by rw [hx1]; exact hint, by rw [hx2]; exact hintinv⟩
  · rw [Subgroup.mem_comap]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · show rationalFiniteAdeleAwayRestriction p hp (g (T 1)) ∈ _
      rw [hx1]
      exact awayRestriction_mem_integral hp hint
    · show rationalFiniteAdeleAwayRestriction p hp (g (T (-1))) ∈ _
      rw [hx2]
      exact awayRestriction_mem_integral hp hintinv
    · show awayFromPIntegralMultiple p hp 3
        (rationalFiniteAdeleAwayRestriction p hp (g (T 1)) - 1)
      have hsub : rationalFiniteAdeleAwayRestriction p hp (g (T 1)) - 1 =
          rationalFiniteAdeleAwayRestriction p hp (g (T 1) - 1) := by
        rw [map_sub, map_one]
      rw [hsub, hx1]
      refine (finiteAdeleIntegralMultiple_iff_away p 3 hp hcop (by norm_num) _ ?_).mp hcongr
      exact sub_mem_integralSet hint RationalFiniteAdeleIntegralSet.one_mem
    · show awayFromPIntegralMultiple p hp 3
        (rationalFiniteAdeleAwayRestriction p hp (g (T (-1))) - 1)
      have hsub : rationalFiniteAdeleAwayRestriction p hp (g (T (-1))) - 1 =
          rationalFiniteAdeleAwayRestriction p hp (g (T (-1)) - 1) := by
        rw [map_sub, map_one]
      rw [hsub, hx2]
      refine (finiteAdeleIntegralMultiple_iff_away p 3 hp hcop (by norm_num) _ ?_).mp hcongrinv
      exact sub_mem_integralSet hintinv RationalFiniteAdeleIntegralSet.one_mem

/-! ## The class set is a singleton -/

/-- Scalar extension of rational points of `𝔾ₘ` to finite-adelic points.  It is
definitionally the map `rationalPointToFiniteAdele` used by the transfer
carrier. -/
def ratPointToIdelePoint :
    (multiplicativeGroup ℚ).Points ℚ →*
      (multiplicativeGroup ℚ).Points RationalFiniteAdeleRing :=
  AffineGroupHopf.Points.mapAlg (multiplicativeGroup ℚ)
    (Algebra.ofId ℚ RationalFiniteAdeleRing)

/-- The image of a rational unit in the finite ideles. -/
def ideleOfRatUnit : ℚˣ →* RationalFiniteAdeleRingˣ :=
  Units.map (Algebra.ofId ℚ RationalFiniteAdeleRing : ℚ →* RationalFiniteAdeleRing)

@[simp] theorem ideleOfRatUnit_val (s : ℚˣ) :
    ((ideleOfRatUnit s : RationalFiniteAdeleRingˣ) : RationalFiniteAdeleRing) =
      algebraMap ℚ RationalFiniteAdeleRing (s : ℚ) := rfl

theorem ratSign_inv_self {s : ℚˣ} (hs : (s : ℚ) = 1 ∨ (s : ℚ) = -1) : s⁻¹ = s := by
  rcases hs with h | h
  · have : s = 1 := Units.ext h
    rw [this]
    simp
  · have : s = -1 := Units.ext h
    rw [this]
    simp

theorem algebraMap_ratSign_mem_integral {s : ℚˣ} (hs : (s : ℚ) = 1 ∨ (s : ℚ) = -1) :
    algebraMap ℚ RationalFiniteAdeleRing (s : ℚ) ∈ rationalFiniteAdeleIntegralSet := by
  rcases hs with h | h
  · rw [h, map_one]
    exact RationalFiniteAdeleIntegralSet.one_mem
  · rw [h]
    have : algebraMap ℚ RationalFiniteAdeleRing (-1 : ℚ) =
        -(1 : RationalFiniteAdeleRing) := by
      rw [map_neg, map_one]
    rw [this]
    exact RationalFiniteAdeleIntegralSet.neg_mem RationalFiniteAdeleIntegralSet.one_mem

/-- **`ℚ^× \ 𝔸_f^× / H^{tor}` is a singleton at the exact production level.**

Every finite-adelic point of `𝔾ₘ` is a rational point times a point of the
exact toric level of the modular prime-to-`p` production.  Equivalently, the
toric class set of Va3 §3.2.7(3) at that level has exactly one element. -/
theorem toric_double_coset_singleton (hp : p.Prime) (hp5 : 5 ≤ p)
    (x : MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing) :
    ∃ q : (multiplicativeGroup ℚ).Points ℚ,
      ∃ h ∈ multiplicativePrimeToPAssembledPrincipalSubgroup p hp 3,
        x = ratPointToIdelePoint q * h := by
  classical
  obtain ⟨r, w, hw, hwinv, hu⟩ := exists_rational_mul_integralUnit (unitOfPoint x)
  obtain ⟨s, hs, hcong⟩ := exists_sign_mul_sub_one_multiple_three w hw hwinv
  set q : (multiplicativeGroup ℚ).Points ℚ := pointOfUnit (r * s) with hq
  set qA := ratPointToIdelePoint q with hqA
  refine ⟨q, qA⁻¹ * x, ?_, ?_⟩
  swap
  · rw [← hqA]
    group
  -- the unit of the rational factor
  have hqAunit : unitOfPoint qA = ideleOfRatUnit (r * s) := by
    rw [hqA, hq]
    rw [show ratPointToIdelePoint (pointOfUnit (r * s)) =
        AffineGroupHopf.Points.mapAlg (multiplicativeGroup ℚ)
          (Algebra.ofId ℚ RationalFiniteAdeleRing) (pointOfUnit (r * s)) from rfl]
    rw [unitOfPoint_mapAlg, unitOfPoint_pointOfUnit]
    rfl
  have hxunit : unitOfPoint x = ideleOfRatUnit r * w := by
    apply Units.ext
    rw [hu]
    rfl
  -- the unit of the level factor
  have hhunit : unitOfPoint (qA⁻¹ * x) = ideleOfRatUnit s * w := by
    rw [unitOfPoint_mul, unitOfPoint_inv_point, hqAunit, hxunit, map_mul]
    rw [mul_inv_rev]
    rw [show (ideleOfRatUnit s)⁻¹ * (ideleOfRatUnit r)⁻¹ * (ideleOfRatUnit r * w) =
        (ideleOfRatUnit s)⁻¹ * w by group]
    rw [← map_inv, ratSign_inv_self hs]
  have hsmem := algebraMap_ratSign_mem_integral hs
  have hval : ((unitOfPoint (qA⁻¹ * x) : RationalFiniteAdeleRingˣ) : RationalFiniteAdeleRing) =
      algebraMap ℚ RationalFiniteAdeleRing (s : ℚ) * (w : RationalFiniteAdeleRing) := by
    rw [hhunit]
    rfl
  have hvalinv : (((unitOfPoint (qA⁻¹ * x))⁻¹ : RationalFiniteAdeleRingˣ) :
      RationalFiniteAdeleRing) =
      algebraMap ℚ RationalFiniteAdeleRing (s : ℚ) *
        ((w⁻¹ : RationalFiniteAdeleRingˣ) : RationalFiniteAdeleRing) := by
    rw [hhunit, mul_inv_rev, ← map_inv, ratSign_inv_self hs]
    rw [Units.val_mul]
    rw [mul_comm]
    rfl
  refine mem_toricLevel_of_unit hp hp5 _ ?_ ?_ ?_ ?_
  · rw [hval]
    exact RationalFiniteAdeleIntegralSet.mul_mem hsmem hw
  · rw [hvalinv]
    exact RationalFiniteAdeleIntegralSet.mul_mem hsmem hwinv
  · rw [hval]
    exact hcong
  · rw [hvalinv]
    -- `b - 1 = -(b * (a - 1))` where `a * b = 1`
    have hba : (algebraMap ℚ RationalFiniteAdeleRing (s : ℚ) *
        ((w⁻¹ : RationalFiniteAdeleRingˣ) : RationalFiniteAdeleRing)) *
        (algebraMap ℚ RationalFiniteAdeleRing (s : ℚ) * (w : RationalFiniteAdeleRing)) = 1 := by
      have hs2 : algebraMap ℚ RationalFiniteAdeleRing (s : ℚ) *
          algebraMap ℚ RationalFiniteAdeleRing (s : ℚ) = 1 := by
        rw [← map_mul]
        rcases hs with h | h <;> rw [h] <;> norm_num
      calc (algebraMap ℚ RationalFiniteAdeleRing (s : ℚ) * (w⁻¹ : RationalFiniteAdeleRingˣ)) *
            (algebraMap ℚ RationalFiniteAdeleRing (s : ℚ) * (w : RationalFiniteAdeleRing))
          = (algebraMap ℚ RationalFiniteAdeleRing (s : ℚ) *
              algebraMap ℚ RationalFiniteAdeleRing (s : ℚ)) *
              (((w⁻¹ : RationalFiniteAdeleRingˣ) : RationalFiniteAdeleRing) *
                (w : RationalFiniteAdeleRing)) := by ring
        _ = 1 := by rw [hs2, one_mul]; exact w.inv_mul
    have hrewrite : algebraMap ℚ RationalFiniteAdeleRing (s : ℚ) *
        ((w⁻¹ : RationalFiniteAdeleRingˣ) : RationalFiniteAdeleRing) - 1 =
        -((algebraMap ℚ RationalFiniteAdeleRing (s : ℚ) *
          ((w⁻¹ : RationalFiniteAdeleRingˣ) : RationalFiniteAdeleRing)) *
          (algebraMap ℚ RationalFiniteAdeleRing (s : ℚ) * (w : RationalFiniteAdeleRing) - 1)) := by
      rw [mul_sub, hba]
      ring
    rw [hrewrite]
    exact FiniteAdeleIntegralMultiple.neg
      (FiniteAdeleIntegralMultiple.mul_left
        (RationalFiniteAdeleIntegralSet.mul_mem hsmem hwinv) hcong)

end StandardModularToricClassSet
end VasiuICM
