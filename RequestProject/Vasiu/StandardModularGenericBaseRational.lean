import RequestProject.Vasiu.StandardModularVa3GeometricBase
import RequestProject.Vasiu.StandardModularLevelThreeGenericScheme

/-!
# The modular generic base is `Spec ℚ`, and `K₀` lies over it through `Spec ℚ`

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3, line 4712 and line 664: the components of
  `Sh_{H₁}(G₁,X₁)` are compared after base change to `K₀ = W(𝔽)[1/p]`, over the
  reflex field `E(G₂,X₂)`.  For the modular data that reflex field is `ℚ`, and
  the arithmetic generic base of Va3 at the modular reflex prime is
  `Spec Frac(O_(v))`.
* `Vasiu_integral_models_streamlined.tex`, §8.1, proof of Proposition
  `prop:tame-going-up`: the component argument is run after extending the base
  field.

The fixed modular generic Shimura variety
(`StandardModularLevelThreeGenericScheme.fixedGenericShimuraVariety`) is the fine
level-three modular scheme over `Spec ℚ`, pushed to Va3's arithmetic generic base
`Spec Frac(O_(v))` along the ring map `genericBaseToRat : Frac(O_(v)) → ℚ`, while
Va3's comparison base is reached by `genericBaseToK0 : Frac(O_(v)) → K₀`.  To use
the proved componentwise geometric connectedness of the fine level-three base
over `K₀` (`StandardModularVa3ComparisonBase.geometrically_connectedSpace_component_baseChange_K0`,
stated for the base change of `Spec CoordinateRing` along `Spec K₀ ⟶ Spec ℚ`) at
Va3's own index, the two arithmetic maps have to be compared.  This module does
that:

* `fractionRingLift_algebraMap`, `fractionRingLift_surjective`,
  `fractionRingLift_comp` — elementary properties of the fraction-field
  extension `StandardModularVa3ComparisonBase.fractionRingLift`, stated for an
  arbitrary domain so that the tautological localization structure of
  `FractionRing O` is the one used;
* `genericBaseToRat_bijective`, `genericBaseRatEquiv`, `ratToGenericBase_isIso`
  — the modular arithmetic generic base *is* `Spec ℚ`: the canonical map
  `Frac(O_(v)) → ℚ` is a ring isomorphism, because `O_(v) ≃ ℤ_(p)` and `ℚ` is the
  fraction field of `ℤ_(p)`;
* `genericBaseToK0_eq`, `specMap_genericBaseToK0_eq` — Va3's comparison base maps
  to the arithmetic generic base *through* `Spec ℚ`: the ring map
  `Frac(O_(v)) → K₀` is the composite `Frac(O_(v)) → ℚ → K₀`.

Nothing here asserts a component comparison, a descent datum, a model, or a
transfer conclusion.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry

namespace VasiuICM
namespace StandardModularGenericBaseRational

open ModularCurveLiteralSemantics StandardModularLevelThreeGenericScheme
open StandardModularVa3ComparisonBase StandardModularIntegralComponentBase

/-! ## Elementary properties of the fraction-field extension -/

section Generic

variable {O : Type} [CommRing O] [IsDomain O] {K : Type} [Field K] {L : Type} [Field L]

/-- The fraction-field extension of `g : O → K` restricts to `g` on `O`. -/
theorem fractionRingLift_algebraMap (g : O →+* K) (hg : Function.Injective g) (a : O) :
    fractionRingLift g hg (algebraMap O (FractionRing O) a) = g a :=
  IsFractionRing.lift_algebraMap hg a

/-- The fraction-field extension of `g : O → K` is surjective as soon as every
element of `K` is a ratio of two elements of the image of `g`. -/
theorem fractionRingLift_surjective (g : O →+* K) (hg : Function.Injective g)
    (hsurj : ∀ z : K, ∃ a b : O, g b ≠ 0 ∧ z * g b = g a) :
    Function.Surjective (fractionRingLift g hg) := by
  intro z
  obtain ⟨a, b, hb, hz⟩ := hsurj z
  refine ⟨algebraMap O (FractionRing O) a / algebraMap O (FractionRing O) b, ?_⟩
  rw [map_div₀, fractionRingLift_algebraMap, fractionRingLift_algebraMap]
  field_simp
  linear_combination -hz

/-- Postcomposing the fraction-field extension of `g` with a homomorphism of
fields is the fraction-field extension of the composite. -/
theorem fractionRingLift_comp (g : O →+* K) (hg : Function.Injective g) (f : K →+* L) :
    f.comp (fractionRingLift g hg) = fractionRingLift (f.comp g) (f.injective.comp hg) := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors O)
  ext a
  simp [fractionRingLift, IsFractionRing.lift_algebraMap]

end Generic

/-! ## The modular arithmetic generic base is `Spec ℚ` -/

variable (p : ℕ) (hp : p.Prime)

/-- The embedding of the modular reflex-prime local ring into `ℚ`, computed
through the proved ring equivalence with `ℤ_(p)`. -/
theorem localRingToRat_apply (a : (basePrime p hp).localRing) :
    localRingToRat p hp a = intLocalizedAtToRat p hp (modularBasePrimeRingEquiv p hp a) := rfl

/-- The canonical map `ℤ_(p) → ℚ` sends an integer to itself. -/
theorem intLocalizedAtToRat_intCast (x : ℤ) :
    intLocalizedAtToRat p hp (algebraMap ℤ (IntLocalizedAt p hp) x) = (x : ℚ) := by
  rw [intLocalizedAtToRat, IsLocalization.lift_eq]
  simp

/-- **The modular arithmetic generic base is `Spec ℚ`, first half**: the
canonical map `Frac(O_(v)) → ℚ` is surjective, because every rational number is
a ratio of two integers, and integers lie in `O_(v)`. -/
theorem genericBaseToRat_surjective : Function.Surjective (genericBaseToRat p hp) := by
  refine fractionRingLift_surjective _ _ ?_
  intro q
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := ℤ) (K := ℚ) q
  have hyne : (y : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hy
  refine ⟨(modularBasePrimeRingEquiv p hp).symm (algebraMap ℤ (IntLocalizedAt p hp) x),
    (modularBasePrimeRingEquiv p hp).symm (algebraMap ℤ (IntLocalizedAt p hp) y), ?_, ?_⟩
  · rw [localRingToRat_apply, RingEquiv.apply_symm_apply, intLocalizedAtToRat_intCast]
    exact_mod_cast hyne
  · rw [localRingToRat_apply, RingEquiv.apply_symm_apply, intLocalizedAtToRat_intCast,
      localRingToRat_apply, RingEquiv.apply_symm_apply, intLocalizedAtToRat_intCast]
    have hyq : (y : ℚ) ≠ 0 := by exact_mod_cast hyne
    rw [← hxy, show (algebraMap ℤ ℚ) x = (x : ℚ) from rfl,
      show (algebraMap ℤ ℚ) y = (y : ℚ) from rfl]
    field_simp

/-- **The modular arithmetic generic base is `Spec ℚ`**: the canonical map
`Frac(O_(v)) → ℚ` is a ring isomorphism. -/
theorem genericBaseToRat_bijective : Function.Bijective (genericBaseToRat p hp) :=
  ⟨(genericBaseToRat p hp).injective, genericBaseToRat_surjective p hp⟩

/-- The resulting ring equivalence `Frac(O_(v)) ≃ ℚ`. -/
def genericBaseRatEquiv : FractionRing ((basePrime p hp).localRing) ≃+* ℚ :=
  RingEquiv.ofBijective (genericBaseToRat p hp) (genericBaseToRat_bijective p hp)

@[simp] theorem genericBaseRatEquiv_toRingHom :
    (genericBaseRatEquiv p hp).toRingHom = genericBaseToRat p hp := rfl

/-- **`Spec ℚ` is Va3's arithmetic generic base at the modular reflex prime**:
the structure morphism `ratToGenericBase` is an isomorphism of schemes. -/
instance ratToGenericBase_isIso : IsIso (ratToGenericBase p hp) := by
  change IsIso (Spec.map (CommRingCat.ofHom (genericBaseToRat p hp)))
  have : CommRingCat.ofHom (genericBaseToRat p hp) =
      (genericBaseRatEquiv p hp).toCommRingCatIso.hom := rfl
  rw [this]
  infer_instance

/-! ## `K₀` lies over the arithmetic generic base through `Spec ℚ` -/

variable [Fact p.Prime]

/-- The embedding `O_(v) ↪ K₀` factors through `ℚ`. -/
theorem localRingToK0_eq :
    localRingToK0 p hp =
      (algebraMap ℚ (wittFractionField p)).comp (localRingToRat p hp) := by
  have hrat : (algebraMap ℚ (wittFractionField p)) = Rat.castHom (wittFractionField p) :=
    Subsingleton.elim _ _
  rw [hrat]
  rfl

/-- **Va3's comparison base maps to the arithmetic generic base through
`Spec ℚ`**: the ring map `Frac(O_(v)) → K₀` used by the modular comparison base
is the composite `Frac(O_(v)) → ℚ → K₀`. -/
theorem genericBaseToK0_eq :
    genericBaseToK0 p hp =
      (algebraMap ℚ (wittFractionField p)).comp (genericBaseToRat p hp) := by
  rw [genericBaseToRat, genericBaseToK0, fractionRingLift_comp]
  congr 1

/-- The scheme-level form: `Spec K₀ ⟶ Spec Frac(O_(v))` factors through
`Spec ℚ`. -/
theorem specMap_genericBaseToK0_eq :
    Spec.map (CommRingCat.ofHom (genericBaseToK0 p hp)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℚ (wittFractionField p))) ≫
        ratToGenericBase p hp := by
  rw [ratToGenericBase, ← Spec.map_comp, genericBaseToK0_eq]
  rfl

end StandardModularGenericBaseRational
end VasiuICM
