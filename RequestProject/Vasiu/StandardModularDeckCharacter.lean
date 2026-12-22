import Mathlib.Tactic.NormNum.Prime
import RequestProject.Vasiu.StandardModularIntegralMatrixResidueThree
import RequestProject.Vasiu.StandardModularToricTargetPrimeToPLevel

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-!
# The standard modular level-three determinant (deck) character

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.2.3(1): the prime-to-`p` Hecke action of
  `G₂(𝔸_f)` on the tower of Shimura varieties; the level-`N` determinant
  (Weil-pairing) character of that action.
* `Va3_src/Va3_2003.tex`, §3.2.7(2)–(3): the adjoint replacement and the toric
  factor `G₂ = G₁ × 𝔾ₘ`; passing to the adjoint datum forgets exactly the
  determinant datum of the level-three basis, whose residual symmetry is the
  deck involution of `StandardModularDeckInvolution`.

## What is constructed here

Earlier rounds carried the level-three determinant character as a *caller
parameter* `chi : FullAmbientGroup →* Multiplicative (ZMod 2)`.  This module
removes that parameter by constructing the character from the represented
finite-adelic group itself, as the four-step composite requested by the
production plan:

1. project `G₂(𝔸_f) = (GL₂ × 𝔾ₘ)(𝔸_f)` to its `GL₂` factor
   (`ModularCurveToricTarget.toCover`);
2. take the determinant of the represented matrix, an idele
   (`Matrix.GeneralLinearGroup.det`);
3. reduce that idele at the level-three place: take its component at the place
   `(3)`, split off the unit part of its `3`-adic valuation and reduce that
   unit modulo `3` (`padicUnitResidue`);
4. identify `(ℤ/3)ˣ` with the two-element multiplicative group
   `Multiplicative (ZMod 2)` used by the existing deck action
   (`unitsThreeSign`).

The resulting character is `standardModularDeckCharacter`.  Because the
valuation unit part is used in step 3, the character is defined on the *whole*
finite-adelic group, not only on its integral part, and it is genuinely a
group homomorphism.

The two computations that the corrected compact open subgroup needs are also
proved here:

* `standardModularDeckCharacter_eq_one_of_principal_three` — the character is
  trivial on the principal level-three subgroup (the reason the principal
  level-three specialization could not see the deck symmetry);
* `levelThreeIdeleCharacter_intCast_neg_one` — its value on the idele `-1` is
  the nontrivial class, which is what makes the deck lift of
  `StandardModularDeckLift` visible.
-/

noncomputable section

namespace VasiuICM
namespace StandardModularDeckCharacter

open IsDedekindDomain GeneralLinearCoordinate

/-! ## 1. The unit-part residue character of a `q`-adic field -/

section Padic

variable {q : ℕ} [hq : Fact q.Prime]

/-- The unit part of a nonzero `q`-adic number: `x · q^{-v(x)}`, which has
norm one. -/
def padicUnitPartVal (u : ℚ_[q]ˣ) : ℚ_[q] :=
  (u : ℚ_[q]) * (q : ℚ_[q]) ^ (-(u : ℚ_[q]).valuation)

theorem norm_padicUnitPartVal (u : ℚ_[q]ˣ) : ‖padicUnitPartVal u‖ = 1 := by
  have hx : (u : ℚ_[q]) ≠ 0 := u.ne_zero
  have hppos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.out.pos
  rw [padicUnitPartVal, norm_mul, Padic.norm_eq_zpow_neg_valuation hx, Padic.norm_p_zpow,
    neg_neg, ← zpow_add₀ (ne_of_gt hppos)]
  simp

theorem padicUnitPartVal_mul (u w : ℚ_[q]ˣ) :
    padicUnitPartVal (u * w) = padicUnitPartVal u * padicUnitPartVal w := by
  have hu : (u : ℚ_[q]) ≠ 0 := u.ne_zero
  have hw : (w : ℚ_[q]) ≠ 0 := w.ne_zero
  have hp0 : (q : ℚ_[q]) ≠ 0 := by
    simpa using! (Nat.cast_ne_zero (R := ℚ_[q])).2 hq.out.ne_zero
  simp only [padicUnitPartVal, Units.val_mul, Padic.valuation_mul hu hw, neg_add,
    zpow_add₀ hp0]
  ring

/-- The unit part of a `q`-adic unit, as a `q`-adic integer. -/
def padicUnitPart (u : ℚ_[q]ˣ) : ℤ_[q] :=
  ⟨padicUnitPartVal u, le_of_eq (norm_padicUnitPartVal u)⟩

theorem padicUnitPart_isUnit (u : ℚ_[q]ˣ) : IsUnit (padicUnitPart u) :=
  PadicInt.isUnit_iff.2 (norm_padicUnitPartVal u)

/-- **The unit-part residue character** `ℚ_[q]ˣ → (ℤ/q)ˣ`: reduce the
valuation unit part of a `q`-adic unit modulo `q`.  This is the local
ingredient of the level-`q` determinant character. -/
def padicUnitResidue : ℚ_[q]ˣ →* (ZMod q)ˣ where
  toFun u := ((padicUnitPart_isUnit u).map (PadicInt.toZMod : ℤ_[q] →+* ZMod q)).unit
  map_one' := by
    apply Units.ext
    rw [IsUnit.unit_spec]
    have h : padicUnitPart (1 : ℚ_[q]ˣ) = 1 := by
      apply Subtype.ext
      simp [padicUnitPart, padicUnitPartVal]
    rw [h, map_one, Units.val_one]
  map_mul' u w := by
    apply Units.ext
    rw [IsUnit.unit_spec, Units.val_mul, IsUnit.unit_spec, IsUnit.unit_spec, ← map_mul]
    exact congrArg _ (Subtype.ext (padicUnitPartVal_mul u w))

theorem padic_valuation_eq_zero_of_norm_one {x : ℚ_[q]} (hx : x ≠ 0) (h : ‖x‖ = 1) :
    x.valuation = 0 := by
  have h1 := Padic.norm_eq_zpow_neg_valuation hx
  rw [h] at h1
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.out.one_lt
  have h2 : ((q : ℝ)) ^ (-x.valuation) = ((q : ℝ)) ^ (0 : ℤ) := by rw [← h1]; simp
  have := zpow_right_injective₀ (by positivity) (ne_of_gt hq1) h2
  omega

/-- The coercion `ℤ_[q]ˣ → ℚ_[q]ˣ`. -/
def padicIntUnitsToField : ℤ_[q]ˣ →* ℚ_[q]ˣ :=
  Units.map (PadicInt.Coe.ringHom : ℤ_[q] →+* ℚ_[q]).toMonoidHom

theorem padicUnitPart_of_padicIntUnit (z : ℤ_[q]ˣ) :
    padicUnitPart (padicIntUnitsToField z) = (z : ℤ_[q]) := by
  have hz : ‖(z : ℤ_[q])‖ = 1 := PadicInt.isUnit_iff.1 z.isUnit
  have hcoe : ‖((z : ℤ_[q]) : ℚ_[q])‖ = 1 := hz
  have hne : ((z : ℤ_[q]) : ℚ_[q]) ≠ 0 := by
    intro h
    rw [h] at hcoe
    simp at hcoe
  apply Subtype.ext
  show padicUnitPartVal _ = ((z : ℤ_[q]) : ℚ_[q])
  have hval : ((padicIntUnitsToField z : ℚ_[q]ˣ) : ℚ_[q]) = ((z : ℤ_[q]) : ℚ_[q]) := rfl
  rw [padicUnitPartVal, hval, padic_valuation_eq_zero_of_norm_one hne hcoe]
  simp

/-- On `q`-adic integral units the unit-part residue character is simply
reduction modulo `q`. -/
theorem padicUnitResidue_padicIntUnit (z : ℤ_[q]ˣ) :
    padicUnitResidue (padicIntUnitsToField z) =
      Units.map (PadicInt.toZMod : ℤ_[q] →+* ZMod q).toMonoidHom z := by
  apply Units.ext
  show PadicInt.toZMod (padicUnitPart (padicIntUnitsToField z)) = _
  rw [padicUnitPart_of_padicIntUnit]
  rfl

end Padic

/-! ## 2. The order-two identification `(ℤ/3)ˣ ≃ ℤ/2` -/

/-- The identification of `(ℤ/3)ˣ` with the two-element multiplicative group
`Multiplicative (ZMod 2)` used by the deck action of
`StandardModularDeckTargetAction`. -/
def unitsThreeSign : (ZMod 3)ˣ →* Multiplicative (ZMod 2) where
  toFun u := Multiplicative.ofAdd (if u = 1 then 0 else 1)
  map_one' := by simp
  map_mul' := by decide

@[simp] theorem unitsThreeSign_one : unitsThreeSign 1 = 1 := by decide

theorem unitsThreeSign_neg_one_ne_one : unitsThreeSign (-1) ≠ 1 := by decide

theorem unitsThreeSign_eq_one_iff (u : (ZMod 3)ˣ) : unitsThreeSign u = 1 ↔ u = 1 := by
  revert u; decide

/-! ## 3. The level-three component of a finite idele -/

instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

/-- Evaluation of a finite adele at a finite place, as a ring homomorphism. -/
def adeleComponentHom (v : HeightOneSpectrum ℤ) :
    RationalFiniteAdeleRing →+* v.adicCompletion ℚ where
  toFun x := x v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The completion of `ℚ` at the level-three place is `ℚ₃`. -/
def levelThreeFieldEquiv : ℚ_[3] ≃+* levelThreePlace.adicCompletion ℚ :=
  (Padic.adicCompletionEquiv ℤ levelThreePrime).toRingEquiv

/-- The level-three component of a finite adele, as an element of `ℚ₃`. -/
def adeleAtThree : RationalFiniteAdeleRing →+* ℚ_[3] :=
  (levelThreeFieldEquiv.symm : levelThreePlace.adicCompletion ℚ →+* ℚ_[3]).comp
    (adeleComponentHom levelThreePlace)

/-- The level-three component of a finite idele. -/
def ideleAtThree : RationalFiniteAdeleRingˣ →* ℚ_[3]ˣ :=
  Units.map adeleAtThree.toMonoidHom

/-- **The level-three determinant character of the finite ideles**: reduce the
level-three component modulo three, and read the result in `ℤ/2`. -/
def levelThreeIdeleCharacter : RationalFiniteAdeleRingˣ →* Multiplicative (ZMod 2) :=
  unitsThreeSign.comp (padicUnitResidue.comp ideleAtThree)

/-- The value of the character is computed by any `3`-adic integral unit
representing the level-three component. -/
theorem levelThreeIdeleCharacter_of_padicIntUnit
    (x : RationalFiniteAdeleRingˣ) (z : ℤ_[3]ˣ)
    (hz : adeleAtThree (x : RationalFiniteAdeleRing) = ((z : ℤ_[3]) : ℚ_[3])) :
    levelThreeIdeleCharacter x =
      unitsThreeSign (Units.map (PadicInt.toZMod : ℤ_[3] →+* ZMod 3).toMonoidHom z) := by
  have hx : ideleAtThree x = padicIntUnitsToField z := by
    apply Units.ext
    exact hz
  show unitsThreeSign (padicUnitResidue (ideleAtThree x)) = _
  rw [hx, padicUnitResidue_padicIntUnit]

/-! ## 4. The character on the represented ambient group -/

/-- The represented ambient group `G₂(𝔸_f) = (GL₂ × 𝔾ₘ)(𝔸_f)` of Va3 6.2.3. -/
abbrev AmbientGroup : Type :=
  ModularCurveToricTarget.group.Points RationalFiniteAdeleRing

/-- Step 1 and 2 of the construction: project to the `GL₂` factor and take the
determinant of the represented matrix. -/
def coverDeterminant : AmbientGroup →* RationalFiniteAdeleRingˣ :=
  (Matrix.GeneralLinearGroup.det).comp
    (((affineGroupPointsMulEquiv (Fin 2) ℚ).toMonoidHom).comp
      (AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing)
        ModularCurveToricTarget.toCover))

/-- **The standard modular level-three determinant (deck) character.**

This is the actual character of [Va3, §3.2.3(1)] at level three, constructed
from the represented finite-adelic group: project `G₂(𝔸_f)` to `GL₂`, take the
determinant, reduce the resulting idele at the level-three place, and identify
`(ℤ/3)ˣ` with the order-two group `ℤ/2`.  It replaces the caller parameter
`chi` of the earlier rounds. -/
def standardModularDeckCharacter : AmbientGroup →* Multiplicative (ZMod 2) :=
  levelThreeIdeleCharacter.comp coverDeterminant

theorem standardModularDeckCharacter_apply (g : AmbientGroup) :
    standardModularDeckCharacter g = levelThreeIdeleCharacter (coverDeterminant g) := rfl

/-! ## 5. The character on integral and level-three elements -/

theorem adeleAtThree_apply (x : RationalFiniteAdeleRing) :
    adeleAtThree x = levelThreeFieldEquiv.symm (x levelThreePlace) := by
  rw [adeleAtThree, RingHom.comp_apply]
  rfl

theorem levelThreeCompletionEquiv_coe (z : ℤ_[3]) :
    ((levelThreeCompletionEquiv z : levelThreePlace.adicCompletionIntegers ℚ) :
      levelThreePlace.adicCompletion ℚ) = levelThreeFieldEquiv (z : ℚ_[3]) :=
  PadicInt.coe_adicCompletionIntegersEquiv_apply ℤ levelThreePrime z

/-- The level-three component of an integral finite adele is a `3`-adic
integer. -/
theorem exists_padicInt_of_integral (x : RationalFiniteAdeleRing)
    (hx : x ∈ rationalFiniteAdeleIntegralSet) :
    ∃ z : ℤ_[3], adeleAtThree x = (z : ℚ_[3]) := by
  have hmem : x levelThreePlace ∈ levelThreePlace.adicCompletionIntegers ℚ :=
    (RationalFiniteAdeleIntegralSet.mem_iff x).mp hx levelThreePlace
  refine ⟨levelThreeCompletionInverse ⟨x levelThreePlace, hmem⟩, ?_⟩
  have h1 := levelThreeCompletionEquiv_coe
    (levelThreeCompletionInverse ⟨x levelThreePlace, hmem⟩)
  rw [levelThreeCompletionInverse, levelThreeCompletionEquiv.apply_symm_apply] at h1
  rw [adeleAtThree_apply, levelThreeCompletionInverse]
  refine levelThreeFieldEquiv.symm_apply_eq.2 ?_
  rw [← h1]

theorem toZMod_three : PadicInt.toZMod (3 : ℤ_[3]) = 0 := by
  have h : PadicInt.toZMod (3 : ℤ_[3]) = ((3 : ℕ) : ZMod 3) := by
    rw [show ((3 : ℤ_[3])) = ((3 : ℕ) : ℤ_[3]) by norm_num, map_natCast]
  rw [h]
  exact ZMod.natCast_self 3

theorem toZMod_one_add_three_mul (w : ℤ_[3]) : PadicInt.toZMod (1 + 3 * w) = 1 := by
  rw [map_add, map_mul, map_one, toZMod_three, zero_mul, add_zero]

theorem isUnit_one_add_three_mul (w : ℤ_[3]) : IsUnit (1 + 3 * w) := by
  rw [← IsLocalRing.notMem_maximalIdeal (R := ℤ_[3]), ← PadicInt.ker_toZMod, RingHom.mem_ker,
    toZMod_one_add_three_mul]
  exact one_ne_zero

theorem coe_three_padicInt : (((3 : ℤ_[3])) : ℚ_[3]) = (3 : ℚ_[3]) := by
  rw [show ((3 : ℤ_[3])) = ((3 : ℕ) : ℤ_[3]) by norm_num, PadicInt.coe_natCast]
  norm_num

/-- **The character is trivial on ideles congruent to one modulo three.** -/
theorem levelThreeIdeleCharacter_eq_one_of_one_add_three_mul
    (u : RationalFiniteAdeleRingˣ) (t : RationalFiniteAdeleRing)
    (ht : t ∈ rationalFiniteAdeleIntegralSet)
    (hu : (u : RationalFiniteAdeleRing) = 1 + 3 * t) :
    levelThreeIdeleCharacter u = 1 := by
  obtain ⟨w, hw⟩ := exists_padicInt_of_integral t ht
  have hval : adeleAtThree (u : RationalFiniteAdeleRing) =
      (((isUnit_one_add_three_mul w).unit : ℤ_[3]) : ℚ_[3]) := by
    rw [hu, map_add, map_mul, map_one, hw, IsUnit.unit_spec, map_ofNat]
    push_cast
    rw [coe_three_padicInt]
  rw [levelThreeIdeleCharacter_of_padicIntUnit u _ hval, unitsThreeSign_eq_one_iff]
  apply Units.ext
  show PadicInt.toZMod ((isUnit_one_add_three_mul w).unit : ℤ_[3]) = 1
  rw [IsUnit.unit_spec, toZMod_one_add_three_mul]

/-- **The character is nontrivial on the idele `-1`** — the determinant of the
deck lift. -/
theorem levelThreeIdeleCharacter_neg_one :
    levelThreeIdeleCharacter (-1 : RationalFiniteAdeleRingˣ) ≠ 1 := by
  have hval : adeleAtThree ((-1 : RationalFiniteAdeleRingˣ) : RationalFiniteAdeleRing) =
      (((-1 : ℤ_[3]ˣ) : ℤ_[3]) : ℚ_[3]) := by
    rw [Units.val_neg, Units.val_one, map_neg, map_one]
    push_cast
    ring
  rw [levelThreeIdeleCharacter_of_padicIntUnit _ _ hval]
  have hneg : Units.map (PadicInt.toZMod : ℤ_[3] →+* ZMod 3).toMonoidHom (-1 : ℤ_[3]ˣ)
      = (-1 : (ZMod 3)ˣ) := by
    apply Units.ext
    show PadicInt.toZMod ((-1 : ℤ_[3]ˣ) : ℤ_[3]) = ((-1 : (ZMod 3)ˣ) : ZMod 3)
    rw [Units.val_neg, Units.val_one, Units.val_neg, Units.val_one, map_neg, map_one]
  rw [hneg]
  exact unitsThreeSign_neg_one_ne_one

theorem three_mem_integralSet :
    (3 : RationalFiniteAdeleRing) ∈ rationalFiniteAdeleIntegralSet := by
  have h1 := RationalFiniteAdeleIntegralSet.one_mem
  have h2 := RationalFiniteAdeleIntegralSet.add_mem h1 h1
  have h3 := RationalFiniteAdeleIntegralSet.add_mem h2 h1
  norm_num at h3
  exact h3

/-- The determinant of a matrix congruent to the identity modulo three is
`1 + 3·(integral adele)`. -/
theorem det_eq_one_add_three_mul_of_principal
    (M : GeneralLinearTwoFiniteAdeleMatrixGroup)
    (hM : generalLinearTwoMatrixPrincipalCongruent 3 M) :
    ∃ t : RationalFiniteAdeleRing, t ∈ rationalFiniteAdeleIntegralSet ∧
      (M : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing).det = 1 + 3 * t := by
  obtain ⟨a00, ha00, h00⟩ := hM 0 0
  obtain ⟨a01, ha01, h01⟩ := hM 0 1
  obtain ⟨a10, ha10, h10⟩ := hM 1 0
  obtain ⟨a11, ha11, h11⟩ := hM 1 1
  simp only [show ((0 : Fin 2) = 1) = False by simp, show ((1 : Fin 2) = 0) = False by simp,
    if_true, if_false, sub_zero, Nat.cast_ofNat] at h00 h01 h10 h11
  refine ⟨a00 + a11 + 3 * a00 * a11 - 3 * a01 * a10, ?_, ?_⟩
  · have hthree := three_mem_integralSet
    have hsub : ∀ {x y : RationalFiniteAdeleRing}, x ∈ rationalFiniteAdeleIntegralSet →
        y ∈ rationalFiniteAdeleIntegralSet → x - y ∈ rationalFiniteAdeleIntegralSet := by
      intro x y hx hy
      rw [sub_eq_add_neg]
      exact RationalFiniteAdeleIntegralSet.add_mem hx (RationalFiniteAdeleIntegralSet.neg_mem hy)
    exact hsub
      (RationalFiniteAdeleIntegralSet.add_mem
        (RationalFiniteAdeleIntegralSet.add_mem ha00 ha11)
        (RationalFiniteAdeleIntegralSet.mul_mem
          (RationalFiniteAdeleIntegralSet.mul_mem hthree ha00) ha11))
      (RationalFiniteAdeleIntegralSet.mul_mem
        (RationalFiniteAdeleIntegralSet.mul_mem hthree ha01) ha10)
  · rw [Matrix.det_fin_two]
    have e00 : (M : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) 0 0 = 1 + 3 * a00 := by
      linear_combination h00
    have e01 : (M : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) 0 1 = 3 * a01 := by
      linear_combination h01
    have e10 : (M : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) 1 0 = 3 * a10 := by
      linear_combination h10
    have e11 : (M : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing) 1 1 = 1 + 3 * a11 := by
      linear_combination h11
    rw [e00, e01, e10, e11]
    ring

/-- **The level-three determinant character is trivial on the principal
level-three compact open subgroup.**

This is the precise reason the earlier production choice `H₀ = K(3)` could not
see the deck symmetry: `g ≡ 1 (mod 3)` forces `det g ≡ 1 (mod 3)`. -/
theorem standardModularDeckCharacter_eq_one_of_levelThree
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (g : AmbientGroup)
    (hg : g ∈ (toricTargetPrimeToPFiniteAdelicLevel p hp
      (ModularPrincipalLevelIndex.three p hp hp5)).subgroup) :
    standardModularDeckCharacter g = 1 := by
  have hcover := hg.1
  rw [standardModularCoverPrimeToPFiniteAdelicLevel_subgroup_eq_principal] at hcover
  have hmat : generalLinearTwoMatrixPrincipalCongruent 3
      (affineGroupPointsMulEquiv (Fin 2) ℚ
        (AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing)
          ModularCurveToricTarget.toCover g)) := hcover.2
  obtain ⟨t, ht, hdet⟩ := det_eq_one_add_three_mul_of_principal _ hmat
  exact levelThreeIdeleCharacter_eq_one_of_one_add_three_mul (coverDeterminant g) t ht hdet

end StandardModularDeckCharacter
end VasiuICM
