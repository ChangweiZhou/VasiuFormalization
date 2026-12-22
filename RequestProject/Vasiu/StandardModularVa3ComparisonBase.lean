import RequestProject.Vasiu.StandardModularVa3ReflexGaloisBase
import RequestProject.Vasiu.StandardModularFineLevelThreeComponentField
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Va3's geometric comparison base `K₀` at the modular indices

Va3, Lemma 6.2.3 (`Va3_src/Va3_2003.tex`, line 4712) compares connected
components, and invokes geometric connectedness, over `K₀`; and `K₀` is fixed
by Va3's conventions (line 664) as the fraction field of `V₀ = W(𝔽)`, the Witt
ring of an algebraically closed field of characteristic `p`.  This is a
different base from the reflex-generated finite Galois extension `E_(p)` that
carries the Galois-descent datum, which at the modular indices is trivial
(`StandardModularVa3ReflexGaloisBase`).

This module constructs that base:

* `wittFractionField p = Frac(W(𝔽̄_p))`, proved to have characteristic zero;
* `exists_primitive_cube_root`: for `p ≠ 3` it contains an element `z ≠ 1`
  with `z³ = 1` and `z² + z + 1 = 0`, obtained from the Teichmüller lift of a
  primitive cube root of unity in `𝔽̄_p`;
* `componentFieldEmbedding`: consequently the quadratic component field
  `ℚ[X]/(X²+X+1)` carried by the fine level-three coordinate ring
  (`StandardModularComponentField.K`) embeds into `K₀`;
* `localRingToK0`: the inclusion `ℤ_(p) ↪ ℚ ↪ K₀` of the modular
  reflex-prime local ring, proved injective.

Together with the trivial reflex-generated Galois base this exhibits the
distinction that the repaired Va3 6.2.3 contract preserves: the Galois base is
trivial at the modular indices, while the component-splitting field `ℚ(ζ₃)`
lives inside the geometric comparison base `K₀`.  No component comparison and
no geometric-connectedness statement about any modular scheme is asserted
here.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry Polynomial

namespace VasiuICM.StandardModularVa3ComparisonBase

/-! ## The Witt ring of a perfect field of characteristic `p` has characteristic zero -/

section Witt

variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p]
  [PerfectRing k p]

omit [CharP k p] [PerfectRing k p] in
/-- The zeroth coefficient of a natural number in the Witt ring is its image
in the residue field. -/
theorem wittVector_natCast_coeff_zero (n : ℕ) :
    ((n : WittVector p k)).coeff 0 = (n : k) :=
  map_natCast (WittVector.constantCoeff (p := p) (R := k)) n

/-- A natural number prime to `p` is a unit in the Witt ring. -/
theorem isUnit_wittVector_natCast {m : ℕ} (hm : ¬ p ∣ m) :
    IsUnit ((m : WittVector p k)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [wittVector_natCast_coeff_zero]
  intro h
  exact hm ((CharP.cast_eq_zero_iff k p m).mp h)

/-- Every nonzero natural number is nonzero in the Witt ring: write it as
`p ^ a * m` with `m` prime to `p`, note that `m` is a unit and that `p` is a
nonzero element of a domain. -/
theorem wittVector_natCast_ne_zero {n : ℕ} (hn : n ≠ 0) :
    (n : WittVector p k) ≠ 0 := by
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.out.ne_one
  have hu : IsUnit ((m : ℕ) : WittVector p k) := isUnit_wittVector_natCast hm
  have hpne : ((p : ℕ) : WittVector p k) ≠ 0 := (WittVector.irreducible p).ne_zero
  push_cast
  exact mul_ne_zero (pow_ne_zero _ hpne) hu.ne_zero

/-- **The Witt ring of a perfect field of characteristic `p` has
characteristic zero.**  This is Va3's `V₀`, and it is why `K₀ = V₀[1/p]` is a
field of characteristic zero into which the rational reflex field embeds. -/
instance wittVector_charZero : CharZero (WittVector p k) :=
  charZero_of_inj_zero fun n h => by
    by_contra hn
    exact wittVector_natCast_ne_zero hn h

end Witt

/-! ## Va3's field `K₀` -/

variable (p : ℕ) [hp : Fact p.Prime]

/-- Va3's `𝔽`: an algebraic closure of the prime field of characteristic
`p`. -/
abbrev residueClosure : Type := AlgebraicClosure (ZMod p)

/-- Va3's `V₀ = W(𝔽)`. -/
abbrev wittBase : Type := WittVector p (residueClosure p)

/-- **Va3's `K₀ = W(𝔽)[1/p]`**, the fraction field of the Witt ring of an
algebraically closed field of characteristic `p` (Va3, line 664). -/
abbrev wittFractionField : Type := FractionRing (wittBase p)

instance : CharZero (wittFractionField p) :=
  charZero_of_injective_algebraMap
    (IsFractionRing.injective (wittBase p) (wittFractionField p))

/-! ## `K₀` contains a primitive cube root of unity -/

variable {p}

/-- For `p ≠ 3` the residue field contains a primitive cube root of unity: a
root of `X² + X + 1` different from `1`. -/
theorem exists_residue_cube_root (hp3 : p ≠ 3) :
    ∃ w : residueClosure p, w ^ 2 + w + 1 = 0 ∧ w ≠ 1 := by
  have hdeg : (X ^ 2 + X + 1 : (residueClosure p)[X]).degree ≠ 0 := by
    have : (X ^ 2 + X + 1 : (residueClosure p)[X]).degree = 2 := by
      compute_degree!
    rw [this]
    decide
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root (X ^ 2 + X + 1 : (residueClosure p)[X]) hdeg
  refine ⟨w, by simpa [Polynomial.IsRoot] using! hw, ?_⟩
  rintro rfl
  have h3 : (3 : residueClosure p) = 0 := by
    have := (by simpa [Polynomial.IsRoot] using! hw :
      (1 : residueClosure p) ^ 2 + 1 + 1 = 0)
    linear_combination this
  have hdvd : (p : ℕ) ∣ 3 := by
    have : ((3 : ℕ) : residueClosure p) = 0 := by exact_mod_cast h3
    exact (CharP.cast_eq_zero_iff (residueClosure p) p 3).mp this
  exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp hdvd)

/-- **`K₀` contains a primitive cube root of unity for `p ≠ 3`.**

The Teichmüller lift of a primitive cube root of unity of `𝔽` is a cube root
of unity of `W(𝔽)` different from `1`, hence a root of `X² + X + 1` because
`W(𝔽)` is a domain; its image in `K₀` is the required element. -/
theorem exists_primitive_cube_root (hp3 : p ≠ 3) :
    ∃ z : wittFractionField p, z ≠ 1 ∧ z ^ 3 = 1 ∧ z ^ 2 + z + 1 = 0 := by
  obtain ⟨w, hw, hw1⟩ := exists_residue_cube_root (p := p) hp3
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  set x : wittBase p := WittVector.teichmuller p w with hx
  have hx3 : x ^ 3 = 1 := by
    rw [hx, ← map_pow, hw3, map_one]
  have hxne : x ≠ 1 := by
    intro h
    apply hw1
    have h0 : x.coeff 0 = (1 : wittBase p).coeff 0 := by rw [h]
    rwa [hx, WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at h0
  have hxrel : x ^ 2 + x + 1 = 0 := by
    have hprod : (x - 1) * (x ^ 2 + x + 1) = 0 := by linear_combination hx3
    rcases mul_eq_zero.mp hprod with h | h
    · exact absurd (by linear_combination h) hxne
    · exact h
  refine ⟨algebraMap (wittBase p) (wittFractionField p) x, ?_, ?_, ?_⟩
  · intro h
    exact hxne (IsFractionRing.injective (wittBase p) (wittFractionField p)
      (by rw [h, map_one]))
  · rw [← map_pow, hx3, map_one]
  · have := congrArg (algebraMap (wittBase p) (wittFractionField p)) hxrel
    simpa using! this

/-! ## The level-three component field embeds into `K₀` -/

/-- **The quadratic component field of the fine level-three coordinate ring
embeds into Va3's `K₀`.**

`StandardModularComponentField.K = ℚ[X]/(X²+X+1)` is the field over which the
fine level-three scheme splits into cyclotomic components.  It is *not* the
reflex-generated Galois extension, which is trivial at the modular indices;
it embeds instead into the geometric comparison base `K₀`. -/
def componentFieldEmbedding (hp3 : p ≠ 3) :
    StandardModularComponentField.K →+* wittFractionField p :=
  AdjoinRoot.lift (Rat.castHom (wittFractionField p))
    (exists_primitive_cube_root (p := p) hp3).choose
    (by
      obtain ⟨-, -, hrel⟩ := (exists_primitive_cube_root (p := p) hp3).choose_spec
      simpa [StandardModularComponentField.polynomial] using! hrel)

theorem componentFieldEmbedding_injective (hp3 : p ≠ 3) :
    Function.Injective (componentFieldEmbedding (p := p) hp3) :=
  (componentFieldEmbedding (p := p) hp3).injective

/-! ## Towards the comparison base at the fixed modular reflex prime

The remaining step is the arithmetic structure morphism
`Spec K₀ ⟶ Spec Frac(O)` at `O = (basePrime p hp).localRing`, which would turn
the field above into an actual `Va3GeometricComparisonBase O`.  The inclusion
`ℤ_(p) ↪ ℚ ↪ K₀` is available (`localRingToK0` below is its transport along
the proved ring equivalence `O ≃+* ℤ_(p)`), but lifting it along
`O ↪ Frac(O)` needs `IsFractionRing O (Frac O)` at this particular carrier,
and that instance is not derivable as things stand: instance search fails on
the localization-at-a-reflex-prime carrier even with raised limits.  The
honest next step is therefore to establish the fraction-ring structure of the
modular reflex-prime local ring explicitly, mirroring the existing
`instIsFractionRingIntLocalizedAtRat` for `ℤ_(p)`, and then to lift.  No
comparison base is asserted here. -/

open ModularCurveLiteralSemantics StandardModularIntegralComponentBase

variable (p)

/-- The inclusion of the modular reflex-prime local ring into `K₀`, along
`ℤ_(p) ↪ ℚ ↪ K₀`. -/
def localRingToK0 (hp' : p.Prime) :
    (basePrime p hp').localRing →+* wittFractionField p :=
  ((Rat.castHom (wittFractionField p)).comp (intLocalizedAtToRat p hp')).comp
    (modularBasePrimeRingEquiv p hp').toRingHom

theorem localRingToK0_injective (hp' : p.Prime) :
    Function.Injective (localRingToK0 p hp') := by
  have h1 := (modularBasePrimeRingEquiv p hp').injective
  have h2 := intLocalizedAt_algebraMap_injective p hp'
  have h3 := (Rat.castHom (wittFractionField p)).injective
  intro a b hab
  apply h1
  apply h2
  apply h3
  simpa [localRingToK0, algebraMap_intLocalizedAt_rat_eq] using! hab

end VasiuICM.StandardModularVa3ComparisonBase
