import RequestProject.Vasiu.StandardModularIntegralComponentBase

/-!
# The cyclotomic component base is integrally closed in its generic fibre

## The source clauses

* [Va3, 6.1.2] constructs the Hodge-cover integral model as *the normalization
  of `𝓜_{O_(v₁)}` in the ring of fractions of `Sh_{H₁}(G₁,X₁)`*, and
* [Va3, 3.2.15] uses the same normalization operation for the base model:
  "`𝓜` is the normalization of the Zariski closure of `Sh_H(G,X)` in
  `𝓜₁ O_(v)`".

Deciding what those normalizations *are* at the modular indices fixed by this
repository requires knowing that the integral objects occurring there are
already integrally closed in their generic fibres.  The arithmetic base is
`O_(v) = ℤ_(p)` (`VasiuICM.IntLocalizedAt`), and the component base of the fixed
integral fine level-three model is the cyclotomic order

`Extension R = R[X]/(X² + X + 1)`

of `RequestProject/Vasiu/StandardModularIntegralComponentBase.lean`; it is the
ring carrying the primitive cube root of unity `ζ = B/(B + C)` of the
level-three algebra (`StandardModularIntegralLevelThree.zeta_cyclotomic`), and
its spectrum is the upper level of the constructed finite-level tower
`StandardModularLevelThreeComponentTower.tower`.

## What is proved here

For a base ring `R` in which `2` and `3` are units and which is integrally
closed in a ring extension `S` (the hypothesis `hcl` below), the quadratic
order `Extension R` is integrally closed in `Extension S`:

* `extMap` — the base-change map `R[X]/(X²+X+1) → S[X]/(X²+X+1)`, i.e. the ring
  map underlying the passage to the generic fibre;
* `trace_eq`, `norm_eq` — the trace `2a - b` and the norm `a² - ab + b²` of the
  generic element `a + bζ`;
* `isIntegral_coeffs` — if `a + bζ` is integral over `R` then so are `a` and
  `b`;
* `mem_range_extMap_of_isIntegral`, `range_extMap_eq_integralClosure` — hence
  the image of `Extension R` in `Extension S` is exactly the set of elements
  integral over `R`;
* `modular_mem_range_extMap_of_isIntegral`,
  `modular_range_extMap_eq_integralClosure` — the same statements at the fixed
  modular arithmetic base `R = ℤ_(p)`, `S = ℚ`, `p ≥ 5`, which is the index at
  which the Va3 normalizations above are taken.

The proof is the classical one for a quadratic order of unit discriminant.  If
`x = a + bζ` is integral over `R`, so is its conjugate `a + b(-ζ-1)` (the
conjugation of `StandardModularIntegralComponentBase.conjugationHom` is an
algebra map), hence so are the trace `2a - b` and the norm `a² - ab + b²`;
both lie in `S`, hence in `R`.  Then `3b² = 4·(norm) - (trace)²` gives `b² ∈ R`,
hence `b ∈ R` because `3` is a unit and `R` is integrally closed in `S`, and
`2a = trace + b` gives `a ∈ R` because `2` is a unit.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace VasiuICM
namespace StandardModularCyclotomicOrderIntegrallyClosed

open Polynomial StandardModularIntegralComponentBase

/-! ## 1. The generic fibre of the component base -/

section BaseChange

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]

/-- **The generic fibre of the cyclotomic component base.**

The `R`-algebra map `R[X]/(X²+X+1) → S[X]/(X²+X+1)` sending the root to the
root.  For `R = ℤ_(p)` and `S = ℚ` this is the ring map underlying the generic
fibre of the component base of the modular integral model of
[Va3, 3.2.3 1)]. -/
def extMap : Extension R →ₐ[R] Extension S :=
  AdjoinRoot.liftAlgHom (polynomial R) (Algebra.ofId R (Extension S))
    (AdjoinRoot.root (polynomial S)) (by
      have h := root_relation S
      simp only [polynomial] at h ⊢
      simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one]
      linear_combination h)

@[simp] theorem extMap_root :
    extMap R S (AdjoinRoot.root (polynomial R)) = AdjoinRoot.root (polynomial S) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

end BaseChange

/-! ## 2. Trace and norm of a generic element -/

section TraceNorm

variable (S : Type) [CommRing S]

/-- Conjugation applied to an element written in the basis `1, ζ`. -/
theorem conjugationHom_apply (a b : S) :
    conjugationHom S (algebraMap S (Extension S) a
        + algebraMap S (Extension S) b * AdjoinRoot.root (polynomial S))
      = algebraMap S (Extension S) a
        + algebraMap S (Extension S) b * (-AdjoinRoot.root (polynomial S) - 1) := by
  rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes, conjugationHom_root]

/-- **The trace of `a + bζ` is `2a - b`.** -/
theorem trace_eq (a b : S) :
    (algebraMap S (Extension S) a
        + algebraMap S (Extension S) b * AdjoinRoot.root (polynomial S)) +
      conjugationHom S (algebraMap S (Extension S) a
        + algebraMap S (Extension S) b * AdjoinRoot.root (polynomial S))
      = algebraMap S (Extension S) (2 * a - b) := by
  rw [conjugationHom_apply]
  simp only [map_sub, map_mul, map_ofNat]
  ring

/-- **The norm of `a + bζ` is `a² - ab + b²`.** -/
theorem norm_eq (a b : S) :
    (algebraMap S (Extension S) a
        + algebraMap S (Extension S) b * AdjoinRoot.root (polynomial S)) *
      conjugationHom S (algebraMap S (Extension S) a
        + algebraMap S (Extension S) b * AdjoinRoot.root (polynomial S))
      = algebraMap S (Extension S) (a * a - a * b + b * b) := by
  have h := root_relation S
  rw [conjugationHom_apply]
  simp only [map_add, map_sub, map_mul]
  linear_combination (-(algebraMap S (Extension S) b) ^ 2) * h

/-- The coordinates of an element of `Extension S` in the basis `1, ζ` are
unique: if `a + bζ = 0` then `a = b = 0`. -/
theorem coeff_eq_zero_of_eq_zero [Nontrivial S] (a b : S)
    (h : algebraMap S (Extension S) a
      + algebraMap S (Extension S) b * AdjoinRoot.root (polynomial S) = 0) :
    a = 0 ∧ b = 0 := by
  have hbasis : algebraMap S (Extension S) a
      + algebraMap S (Extension S) b * AdjoinRoot.root (polynomial S)
      = a • basis S 0 + b • basis S 1 := by
    rw [basis_zero, basis_one, Algebra.smul_def, Algebra.smul_def, mul_one]
  rw [hbasis] at h
  have hrepr := congrArg (basis S).repr h
  rw [map_add, map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self,
    map_zero] at hrepr
  constructor
  · simpa using! DFunLike.congr_fun hrepr 0
  · simpa using! DFunLike.congr_fun hrepr 1

end TraceNorm

/-! ## 3. The integral-closedness clause -/

section Main

variable (R S : Type) [CommRing R] [CommRing S] [Nontrivial S] [Algebra R S]

/-- Integrality over `R` descends along the injective structural map
`S → S[X]/(X²+X+1)`. -/
theorem isIntegral_of_isIntegral_algebraMap {t : S}
    (h : IsIntegral R (algebraMap S (Extension S) t)) : IsIntegral R t := by
  obtain ⟨f, hf, hf0⟩ := h
  refine ⟨f, hf, ?_⟩
  apply structureMap_injective S
  rw [map_zero]
  show algebraMap S (Extension S) (aeval t f) = 0
  rw [← aeval_algebraMap_apply]
  exact hf0

/-- **The coefficients of an integral element are integral.**

If `a + bζ` is integral over `R`, then `a` and `b` are integral over `R`.
Here `2` and `3` are units in `R` and `R` is integrally closed in `S` — both
hold at the modular arithmetic base `ℤ_(p) ⊆ ℚ` with `p ≥ 5`. -/
theorem isIntegral_coeffs (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (hcl : ∀ t : S, IsIntegral R t → ∃ r : R, algebraMap R S r = t) (a b : S)
    (hx : IsIntegral R (algebraMap S (Extension S) a
      + algebraMap S (Extension S) b * AdjoinRoot.root (polynomial S))) :
    IsIntegral R a ∧ IsIntegral R b := by
  set x : Extension S :=
    algebraMap S (Extension S) a
      + algebraMap S (Extension S) b * AdjoinRoot.root (polynomial S) with hxdef
  have hconj : IsIntegral R (conjugationHom S x) :=
    hx.map ((conjugationHom S).restrictScalars R)
  have hT : IsIntegral R (x + conjugationHom S x) := hx.add hconj
  have hN : IsIntegral R (x * conjugationHom S x) := hx.mul hconj
  rw [hxdef, trace_eq] at hT
  rw [hxdef, norm_eq] at hN
  have hT' : IsIntegral R (2 * a - b) := isIntegral_of_isIntegral_algebraMap R S hT
  have hN' : IsIntegral R (a * a - a * b + b * b) := isIntegral_of_isIntegral_algebraMap R S hN
  have h4 : IsIntegral R (4 : S) := by
    rw [show (4 : S) = algebraMap R S 4 from (map_ofNat _ _).symm]
    exact isIntegral_algebraMap
  have h3b : IsIntegral R (3 * b ^ 2) := by
    have he : (3 : S) * b ^ 2 = 4 * (a * a - a * b + b * b) - (2 * a - b) ^ 2 := by ring
    rw [he]
    exact (h4.mul hN').sub (hT'.pow 2)
  obtain ⟨u, hu⟩ := h3
  have hb2 : IsIntegral R (b ^ 2) := by
    have he : b ^ 2 = algebraMap R S (u⁻¹ : Rˣ) * (3 * b ^ 2) := by
      rw [show ((3 : S)) = algebraMap R S 3 from (map_ofNat _ _).symm, ← hu, ← mul_assoc,
        ← map_mul, show ((u⁻¹ : Rˣ) : R) * (u : R) = 1 from u.inv_mul, map_one, one_mul]
    rw [he]
    exact isIntegral_algebraMap.mul h3b
  have hb : IsIntegral R b := by
    obtain ⟨c, hc⟩ := hcl _ hb2
    exact ⟨X ^ 2 - C c, monic_X_pow_sub_C c (by norm_num), by simp [hc]⟩
  obtain ⟨v, hv⟩ := h2
  refine ⟨?_, hb⟩
  have h2a : IsIntegral R (2 * a) := by
    have he : (2 : S) * a = (2 * a - b) + b := by ring
    rw [he]
    exact hT'.add hb
  have he : a = algebraMap R S (v⁻¹ : Rˣ) * (2 * a) := by
    rw [show ((2 : S)) = algebraMap R S 2 from (map_ofNat _ _).symm, ← hv, ← mul_assoc,
      ← map_mul, show ((v⁻¹ : Rˣ) : R) * (v : R) = 1 from v.inv_mul, map_one, one_mul]
  rw [he]
  exact isIntegral_algebraMap.mul h2a

/-- **The cyclotomic component base is integrally closed in its generic
fibre.**

Every element of `Extension S = S[X]/(X²+X+1)` that is integral over `R` comes
from `Extension R = R[X]/(X²+X+1)`.  This is the clause needed to identify the
normalizations of [Va3, 6.1.2] and [Va3, 3.2.15] at the component base of the
fixed modular integral model. -/
theorem mem_range_extMap_of_isIntegral (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (hcl : ∀ t : S, IsIntegral R t → ∃ r : R, algebraMap R S r = t)
    (x : Extension S) (hx : IsIntegral R x) : x ∈ (extMap R S).range := by
  obtain ⟨a, b, rfl⟩ : ∃ a b : S, x = algebraMap S (Extension S) a
      + algebraMap S (Extension S) b * AdjoinRoot.root (polynomial S) := by
    refine ⟨(basis S).repr x 0, (basis S).repr x 1, ?_⟩
    simpa only [Algebra.smul_def, mul_one] using! expansion S x
  obtain ⟨ha, hb⟩ := isIntegral_coeffs R S h2 h3 hcl a b hx
  obtain ⟨a₀, ha₀⟩ := hcl _ ha
  obtain ⟨b₀, hb₀⟩ := hcl _ hb
  refine ⟨algebraMap R (Extension R) a₀
    + algebraMap R (Extension R) b₀ * AdjoinRoot.root (polynomial R), ?_⟩
  show extMap R S (algebraMap R (Extension R) a₀
      + algebraMap R (Extension R) b₀ * AdjoinRoot.root (polynomial R)) = _
  rw [map_add, map_mul, extMap_root, AlgHom.commutes, AlgHom.commutes]
  rw [IsScalarTower.algebraMap_apply R S (Extension S) a₀,
    IsScalarTower.algebraMap_apply R S (Extension S) b₀, ha₀, hb₀]

/-- **The image of the integral component base is exactly the integral closure
of the arithmetic base in the generic component base.**

Packaged form of `mem_range_extMap_of_isIntegral`; the reverse inclusion holds
because `Extension R` is finite over `R`. -/
theorem range_extMap_eq_integralClosure (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (hcl : ∀ t : S, IsIntegral R t → ∃ r : R, algebraMap R S r = t) :
    ((extMap R S).range : Set (Extension S)) = {x : Extension S | IsIntegral R x} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (IsIntegral.of_finite R y).map (extMap R S)
  · exact mem_range_extMap_of_isIntegral R S h2 h3 hcl x

/-- **The base-change map of component bases is injective** whenever the base
map `R → S` is; this is the statement that the integral component base really
is a subring of the generic one. -/
theorem extMap_injective [Nontrivial R] (hinj : Function.Injective (algebraMap R S)) :
    Function.Injective (extMap R S) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, b, rfl⟩ : ∃ a b : R, x = algebraMap R (Extension R) a
      + algebraMap R (Extension R) b * AdjoinRoot.root (polynomial R) := by
    refine ⟨(basis R).repr x 0, (basis R).repr x 1, ?_⟩
    simpa only [Algebra.smul_def, mul_one] using! expansion R x
  rw [map_add, map_mul, extMap_root, AlgHom.commutes, AlgHom.commutes,
    IsScalarTower.algebraMap_apply R S (Extension S) a,
    IsScalarTower.algebraMap_apply R S (Extension S) b] at hx
  obtain ⟨ha, hb⟩ := coeff_eq_zero_of_eq_zero S _ _ hx
  have ha' : a = 0 := hinj (by rw [ha, map_zero])
  have hb' : b = 0 := hinj (by rw [hb, map_zero])
  rw [ha', hb', map_zero]
  ring

end Main

/-! ## 4. The clause at the fixed modular arithmetic base -/

section Modular

variable (p : ℕ) (hp : p.Prime)

/-- `2` is a unit in the modular arithmetic base `ℤ_(p)` when `p ≥ 5`; the
companion of `StandardModularIntegralComponentBase.integral_three_unit`. -/
theorem integral_two_unit (h : 5 ≤ p) : IsUnit (2 : IntLocalizedAt p hp) := by
  have hm : (2 : ℤ) ∈ intPrimeCompl p hp := by
    rw [mem_intPrimeCompl_iff hp]
    intro hd
    have hd' : p ∣ 2 := by exact_mod_cast hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd'
    omega
  simpa using! IsLocalization.map_units (IntLocalizedAt p hp)
    (⟨2, hm⟩ : intPrimeCompl p hp)

/-- The modular arithmetic base `ℤ_(p)` is integrally closed in its fraction
field `ℚ`. -/
theorem modular_integrally_closed (t : ℚ) (ht : IsIntegral (IntLocalizedAt p hp) t) :
    ∃ r : IntLocalizedAt p hp, algebraMap (IntLocalizedAt p hp) ℚ r = t :=
  IsIntegrallyClosed.isIntegral_iff.mp ht

/-- **The modular instance of the integral-closedness clause.**

At the fixed modular arithmetic base `O_(v) = ℤ_(p)` with `p ≥ 5` — the base of
the integral fine level-three model of [Va3, 3.2.3 1)] used throughout the
modular production — every element of the generic component base `ℚ[X]/(X²+X+1)`
integral over `ℤ_(p)` already lies in the integral component base
`ℤ_(p)[X]/(X²+X+1)`. -/
theorem modular_mem_range_extMap_of_isIntegral (h : 5 ≤ p)
    (x : Extension ℚ) (hx : IsIntegral (IntLocalizedAt p hp) x) :
    x ∈ (extMap (IntLocalizedAt p hp) ℚ).range :=
  mem_range_extMap_of_isIntegral _ _ (integral_two_unit p hp h)
    (integral_three_unit p hp h) (modular_integrally_closed p hp) x hx

/-- **The modular instance in packaged form**: the integral component base is
exactly the integral closure of `ℤ_(p)` in the generic component base. -/
theorem modular_range_extMap_eq_integralClosure (h : 5 ≤ p) :
    ((extMap (IntLocalizedAt p hp) ℚ).range : Set (Extension ℚ)) =
      {x : Extension ℚ | IsIntegral (IntLocalizedAt p hp) x} :=
  range_extMap_eq_integralClosure _ _ (integral_two_unit p hp h)
    (integral_three_unit p hp h) (modular_integrally_closed p hp)

end Modular

end StandardModularCyclotomicOrderIntegrallyClosed
end VasiuICM
