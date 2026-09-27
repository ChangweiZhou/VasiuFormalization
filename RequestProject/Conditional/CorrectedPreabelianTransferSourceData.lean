import RequestProject.Conditional.CorrectedHodgeCoverSourceData
import RequestProject.Conditional.VasiuProEtaleCover
import RequestProject.Conditional.FiniteLevelIntegralModels
import RequestProject.Conditional.IntegralCanonicalModelGeometry
import RequestProject.Conditional.AllLevelCoverWithEP
import RequestProject.Conditional.ICMBaseChangeCore
import RequestProject.Conditional.ICMExtensionPropertyBaseChange
import RequestProject.Foundations.SmoothFppfDescent
import RequestProject.Concrete.GlobalFpqcTorsorQuotient
import RequestProject.Vasiu.StandardModularPAdicLevel
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Geometrically.Basic
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.Topology.Connected.Clopen

/-!
# The corrected preabelian transfer source package (GST §8.2.4, Vasiu §6.2.3)

## The source clauses

Adrian Vasiu, *Generalized Serre–Tate Ordinary Theory* (arXiv `math/0208216`),
§8.2.4 (`GST_src/ST.tex`, lines 2893–2897), read verbatim:

> **8.2.4. Applications to [Va3].**  We continue to assume that `p ≥ 3` and
> that the order `o` of Corollary 8.2.3 is a power of `2`. […]  We consider now
> a map `(G₂,X₂) → (G,X)` of Shimura pairs such that the homomorphism
> `G₂^der → G^der` is an isogeny, the group `G_{2,ℚ_p}` is unramified over
> `ℚ_p`, and there exists a hyperspecial subgroup `H_{2p}` of `G₂(ℚ_p)` that
> maps to `H_p`.  Let `v₂` be a prime of the reflex field `E(G₂,X₂)` that
> divides `v`.  Let `O_(v₂)` be the localization of the ring of integers of
> `E(G₂,X₂)` with respect to `v₂`.  We now choose the map of Shimura pairs
> `(G₁,X₁) → (G,X)` such that (besides conditions 8.2 (i) to (iii)) we also
> have `G₁^der = G₂^der`, cf. [Va3, Rm. 3.2.7 10)].
>
> We check the following claim that the normalization of `M_{O_(v₂)}` in
> `Sh(G₂,X₂)/H_{2p}` is: (i) a pro-étale cover of an open closed subscheme of
> `M_{O_(v₂)}` and (ii) an integral canonical model of `(G₂,X₂,H_{2p},v₂)`.  As
> `M₁` is a pro-étale cover of `M` and as we have
> `E(G₂,X₂) ⊇ E(G₁,X₁) = E(G,X)` and `G₁^der = G₂^der`, the claim follows from
> the proof of either [Va3, Lem. 6.2.3] or [Va6, Prop. 2.4.3] […].

and, from the proof of Corollary 8.2.3 (line 2891), the finite-level layer:

> Let `H^(p)` be a compact open subgroup of `G(𝔸_f^(p))` such that `M` is a
> pro-étale cover of `M/H^(p)` and the `O_(v)`-scheme `M/H^(p)` is of finite
> type […].  It is easy to see that the quotient `M₁/H₁^(p)` of `M₁` exists: it
> is the *normalization* of `M/H^(p)` in the ring of fractions of
> `M_{1,E(G,X)}`.  […]  `M₁/H₁^(p)` is an étale cover of `M/H^(p)`. […]  If
> `H₁'^(p)` is a compact open subgroup of `H₁^(p)`, then the natural
> epimorphism `M₁/H₁'^(p) → M₁/H₁^(p)` is an étale cover.

## The defect this file repairs

`VasiuICM.CorrectedPreabelianSourceData`
(`RequestProject/Conditional/PreabelianCorrectedPassage.lean`) carried the whole
of §8.2.4 in caller-chosen vocabulary: `SourceNormalization : Type u`,
`TargetNormalization : Type u`, `LowerIntegralModel : Type u`,
`FiniteLevel : LevelIndex → Type u`, and four bare
`…Identification : Prop` fields each with its own witness field — the
`BARE_PROP_PLACEHOLDER` architecture.  Nothing in it referred to a ring, a
field, a scheme, a group or a subgroup.

Here every object of the source clause that this repository *can* build is
built:

* the reflex fields are actual `VasiuICM.ReflexNumberField`s and the two
  identifications of the source are an actual **equality** `E(G₁,X₁) = E(G,X)`
  and an actual **inclusion** `E(G,X) ≤ E(G₂,X₂)` of subfields of one fixed
  `AlgebraicClosure ℚ` — no `Prop` field with a witness;
* the primes `v`, `v₂` are actual prime ideals of the actual rings of integers
  `𝓞 E(G,X)`, `𝓞 E(G₂,X₂)`, "`v₂` divides `v`" is the actual equality
  `v = (v₂)^c` of ideals under the actual constructed ring homomorphism
  `𝓞 E(G,X) → 𝓞 E(G₂,X₂)`, and `O_(v)`, `O_(v₂)` are Mathlib's actual
  `Localization.AtPrime`s, with the actual constructed local homomorphism
  `O_(v) → O_(v₂)` between them;
* the models `M`, `M₁`, `M₂` are actual `AlgebraicGeometry.Scheme`s equipped
  with actual structure morphisms to the actual `Spec O_(v)` / `Spec O_(v₂)`,
  `M_{O_(v₂)}` is the actual **pullback**, smoothness is Mathlib's actual
  `AlgebraicGeometry.Smooth`, "open closed subscheme" is Mathlib's actual
  `IsOpenImmersion` together with `IsClosedImmersion`;
* the finite-level tower is an actual diagram of actual schemes whose
  transition morphisms are actually `AlgebraicGeometry.Etale`;
* the normalization *operation* is Mathlib's actual `integralClosure`, together
  with proved integrality and idempotence;
* the named local levels are actual subgroups of actual `p`-adic point groups,
  and the compatibility `H_{2p} ↦ H_p` is an actual containment; the stronger
  assertion that these subgroups are hyperspecial is still an unresolved
  source theorem and is not inferred from `IntegralModelAtP`;
* the groups `G`, `G₁`, `G₂` and the isogeny `G₂^der → G^der` are actual
  represented affine groups and an actual morphism, and the isogeny property is
  the shared `AffineGroupHopf.Hom.IsCentralIsogeny` of the derived-centre
  cluster.

Canonical Shimura geometry remains external in
`ModelGeometryBoundary`: the choice of each actual generic Shimura variety and
the actual-object-indexed functoriality/pro-finiteness theorem cited to
[De2, Cor. 5.4] and Va3 §2.4.
Vasiu's pro-étale cover is the concrete finite-tower/limit carrier; scheme normalization
and the integral-canonical-model property are now the concrete
`ICMGeometry` definition, so the endpoint derives actual smoothness,
surjectivity, generic-fibre compatibility, and the extension property.

The remaining external *transfer theorem* of the source, [Va3, Lem. 6.2.3] /
[Va6, Prop. 2.4.3], is isolated as `Va3Lemma623TransferTheorem`; it consumes
the actual objects listed by GST.  The target generic morphism is constructed
from the finite quadruple map through the preceding cited functoriality boundary.  The target
model is the relative normalization constructed by Mathlib; the theorem proves
its open-component, pro-étale, and integral-canonical-model properties, so no
target integral canonical model is faked as data.  The local-algebraic part of
that proof is separately narrowed below to `Va3CommonStrictHenselization`,
whose only external clauses are the cited reflex-prime etaleness and standard
strict-henselization base-change facts.
-/

namespace VasiuICM

universe u v w

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField

/-! ## 1. Actual arithmetic carriers: reflex fields, primes, localizations

Objective C2.  Replaces `SourceReflexFieldIdentification : Prop` and
`TargetReflexFieldIdentification : Prop` (each with a witness field) by actual
number fields, actual prime ideals of their actual rings of integers, and
actual localizations. -/

/-- A reflex field is an actual number field.  (`ReflexNumberField` already
carries `FiniteDimensional ℚ E.field`, and every intermediate field of
`AlgebraicClosure ℚ` has characteristic zero.) -/
noncomputable instance ReflexNumberField.instNumberField (E : ReflexNumberField) :
    NumberField E.field := ⟨⟩

/-- **The actual ring homomorphism `𝓞 E → 𝓞 F` attached to an actual inclusion
`E ≤ F` of reflex fields.**  This is the carrier of the source phrase
"`E(G₂,X₂) ⊇ E(G,X)`": the inclusion is an actual order relation between actual
subfields of one algebraic closure, and it induces an actual map of actual
rings of integers. -/
noncomputable def ReflexNumberField.ringOfIntegersHom {E F : ReflexNumberField}
    (h : E.field ≤ F.field) : 𝓞 E.field →+* 𝓞 F.field :=
  RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom

/-- The identity inclusion induces the identity on rings of integers. -/
theorem ReflexNumberField.ringOfIntegersHom_refl (E : ReflexNumberField) :
    ReflexNumberField.ringOfIntegersHom (le_refl E.field) = RingHom.id _ := rfl

/-- The map on rings of integers induced by an inclusion of reflex fields is
injective.  This is the integral arithmetic form of the actual subfield
inclusion `E ≤ F`. -/
theorem ReflexNumberField.ringOfIntegersHom_injective {E F : ReflexNumberField}
    (h : E.field ≤ F.field) :
    Function.Injective (ReflexNumberField.ringOfIntegersHom h) := by
  intro x y hxy
  apply Subtype.ext
  apply (IntermediateField.inclusion h).injective
  exact congrArg Subtype.val hxy

/-- The algebra structure on rings of integers induced by an inclusion of
actual reflex fields. -/
noncomputable def ReflexNumberField.ringOfIntegersAlgebra
    {E F : ReflexNumberField} (h : E.field ≤ F.field) :
    Algebra (𝓞 E.field) (𝓞 F.field) :=
  (ReflexNumberField.ringOfIntegersHom h).toAlgebra

/-- The induced extension of rings of integers is module-finite.  The target
ring of integers is finite over `ℤ`; the same finite generating set generates
over the intermediate source ring of integers. -/
theorem ReflexNumberField.ringOfIntegersHom_finite
    {E F : ReflexNumberField} (h : E.field ≤ F.field) :
    letI := ReflexNumberField.ringOfIntegersAlgebra h
    Module.Finite (𝓞 E.field) (𝓞 F.field) := by
  letI := ReflexNumberField.ringOfIntegersAlgebra h
  exact Module.Finite.of_restrictScalars_finite ℤ (𝓞 E.field) (𝓞 F.field)

/-- Every nonzero target algebraic integer divides the image of a nonzero
source algebraic integer.  The witness is its integral norm.  This is the
cofinality statement needed to identify the generic fibre after localizing at
a chosen prime, including the case where the base prime splits upstairs. -/
theorem ReflexNumberField.exists_ne_zero_dvd_ringOfIntegersHom
    {E F : ReflexNumberField} (h : E.field ≤ F.field)
    {x : 𝓞 F.field} (hx : x ≠ 0) :
    ∃ a : 𝓞 E.field, a ≠ 0 ∧
      x ∣ ReflexNumberField.ringOfIntegersHom h a := by
  letI := ReflexNumberField.ringOfIntegersAlgebra h
  letI : Module.Finite (𝓞 E.field) (𝓞 F.field) :=
    ReflexNumberField.ringOfIntegersHom_finite h
  letI : Module.IsTorsionFree (𝓞 E.field) (𝓞 F.field) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (by
      simpa [ReflexNumberField.ringOfIntegersAlgebra] using
        ReflexNumberField.ringOfIntegersHom_injective h)
  letI : Algebra E.field F.field :=
    (IntermediateField.inclusion h).toRingHom.toAlgebra
  refine ⟨Algebra.intNorm (𝓞 E.field) (𝓞 F.field) x,
    (Algebra.intNorm_ne_zero (A := 𝓞 E.field) (B := 𝓞 F.field)).2 hx, ?_⟩
  simpa [ReflexNumberField.ringOfIntegersAlgebra] using
    (Algebra.dvd_algebraMap_intNorm_self (𝓞 E.field) (𝓞 F.field) x)

/-- **A prime of a reflex field** (Vasiu's `v`, GST's `v₂`): an actual prime
ideal of the actual ring of integers.

This replaces nothing in the old carrier — the old carrier had no primes at all,
although the source speaks of `v`, `v₂` and `O_(v)`, `O_(v₂)` throughout. -/
structure ReflexPrimeDatum (E : ReflexNumberField) where
  /-- The actual prime ideal of `𝓞 E`. -/
  prime : Ideal (𝓞 E.field)
  /-- It is actually prime. -/
  isPrime : prime.IsPrime

attribute [instance] ReflexPrimeDatum.isPrime

/-- **`O_(v)`**: the actual localization of the actual ring of integers of the
actual reflex field at the actual prime `v`. -/
noncomputable abbrev ReflexPrimeDatum.localRing {E : ReflexNumberField}
    (w : ReflexPrimeDatum E) : Type := Localization.AtPrime w.prime

/-- **`v₂` divides `v`**, as an actual relation between actual ideals: `v` is
the contraction of `v₂` along the actual map of rings of integers induced by
the actual field inclusion. -/
def ReflexPrimeDatum.LiesOver {E F : ReflexNumberField} (h : E.field ≤ F.field)
    (v : ReflexPrimeDatum E) (w : ReflexPrimeDatum F) : Prop :=
  v.prime = Ideal.comap (ReflexNumberField.ringOfIntegersHom h) w.prime

/-- **The actual local homomorphism `O_(v) → O_(v₂)`** determined by the actual
divisibility `v₂ ∣ v`.  Vasiu forms `M_{O_(v₂)}` along exactly this map. -/
noncomputable def ReflexPrimeDatum.localizationHom {E F : ReflexNumberField}
    {h : E.field ≤ F.field} {v : ReflexPrimeDatum E} {w : ReflexPrimeDatum F}
    (hvw : v.LiesOver h w) : v.localRing →+* w.localRing :=
  Localization.localRingHom v.prime w.prime (ReflexNumberField.ringOfIntegersHom h) hvw

/-- The actual local homomorphism `O_(v) → O_(w)` induced by an inclusion of
reflex fields and a prime above is injective.  Localizing an injective map of
domains at prime complements cannot identify two fractions. -/
theorem ReflexPrimeDatum.localizationHom_injective {E F : ReflexNumberField}
    {h : E.field ≤ F.field} {v : ReflexPrimeDatum E} {w : ReflexPrimeDatum F}
    (hvw : v.LiesOver h w) :
    Function.Injective (ReflexPrimeDatum.localizationHom hvw) := by
  unfold ReflexPrimeDatum.localizationHom Localization.localRingHom
  apply IsLocalization.map_injective_of_injective'
    (R := 𝓞 E.field) (S := 𝓞 F.field)
    (M := v.prime.primeCompl) (Rₘ := Localization.AtPrime v.prime)
    (f := ReflexNumberField.ringOfIntegersHom h)
    (Sₘ := Localization.AtPrime w.prime) (N := w.prime.primeCompl)
  · exact fun hzero => hzero w.prime.zero_mem
  · exact ReflexNumberField.ringOfIntegersHom_injective h

/-- Nonzero elements of the target prime localization divide images of
nonzero elements of the source prime localization.  For an integral
representative this is norm divisibility; its denominator is already a unit
in the target localization.  This is the cofinality needed for the generic
localization pushout. -/
theorem ReflexPrimeDatum.exists_ne_zero_dvd_localizationHom
    {E F : ReflexNumberField} {h : E.field ≤ F.field}
    {v : ReflexPrimeDatum E} {w : ReflexPrimeDatum F}
    (hvw : v.LiesOver h w) {x : w.localRing} (hx : x ≠ 0) :
    ∃ a : v.localRing, a ≠ 0 ∧
      x ∣ ReflexPrimeDatum.localizationHom hvw a := by
  obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq w.prime.primeCompl x
  have hb : b ≠ 0 := by
    intro hb
    apply hx
    simp [hb]
  obtain ⟨a, ha, c, hc⟩ :=
    ReflexNumberField.exists_ne_zero_dvd_ringOfIntegersHom h hb
  refine ⟨algebraMap (𝓞 E.field) v.localRing a, ?_, ?_⟩
  · simpa using (IsLocalization.injective (S := v.localRing)
      v.prime.primeCompl_le_nonZeroDivisors).ne ha
  · apply dvd_trans
    · exact ⟨algebraMap (𝓞 F.field) w.localRing s.1,
        (IsLocalization.mk'_spec (Localization.AtPrime w.prime) b s).symm⟩
    · refine ⟨algebraMap (𝓞 F.field) w.localRing c, ?_⟩
      rw [ReflexPrimeDatum.localizationHom, Localization.localRingHom_to_map,
        ← map_mul, ← hc]

/-- The fraction field of the larger prime localization is already the
localization obtained by inverting the images of the nonzero elements of the
smaller prime localization.  The substantive input is the norm-cofinality
lemma above: every target denominator divides an image denominator. -/
theorem ReflexPrimeDatum.fractionRing_isLocalization_map_nonZeroDivisors
    {E F : ReflexNumberField} {h : E.field ≤ F.field}
    {v : ReflexPrimeDatum E} {w : ReflexPrimeDatum F}
    (hvw : v.LiesOver h w) :
    letI : Algebra w.localRing (FractionRing w.localRing) :=
      OreLocalization.instAlgebra
    IsLocalization
      ((nonZeroDivisors v.localRing).map
        (ReflexPrimeDatum.localizationHom hvw))
      (FractionRing w.localRing) := by
  letI : Algebra w.localRing (FractionRing w.localRing) :=
    OreLocalization.instAlgebra
  have hle :
      (nonZeroDivisors v.localRing).map
          (ReflexPrimeDatum.localizationHom hvw) ≤
        nonZeroDivisors w.localRing := by
    rintro _ ⟨a, ha, rfl⟩
    have ha0 : a ≠ 0 := by
      simpa [mem_nonZeroDivisors_iff_ne_zero] using ha
    simpa [mem_nonZeroDivisors_iff_ne_zero] using
      (ReflexPrimeDatum.localizationHom_injective hvw).ne ha0
  have hcofinal : ∀ x ∈ nonZeroDivisors w.localRing,
      ∃ y ∈ (nonZeroDivisors v.localRing).map
        (ReflexPrimeDatum.localizationHom hvw), x ∣ y := by
    intro x hx
    rw [mem_nonZeroDivisors_iff_ne_zero] at hx
    obtain ⟨a, ha, hxa⟩ :=
      ReflexPrimeDatum.exists_ne_zero_dvd_localizationHom hvw hx
    refine ⟨ReflexPrimeDatum.localizationHom hvw a, ?_, hxa⟩
    exact ⟨a, by simpa [mem_nonZeroDivisors_iff_ne_zero], rfl⟩
  exact (IsLocalization.iff_of_le_of_exists_dvd
    (M := (nonZeroDivisors v.localRing).map
      (ReflexPrimeDatum.localizationHom hvw))
    (S := FractionRing w.localRing) (nonZeroDivisors w.localRing)
    hle hcofinal).mpr Localization.isLocalization

/-- The fraction field of a prime localization is canonically equivalent to
the fraction field of the original domain, with Mathlib's distinguished
`AtPrime` algebra structure. -/
noncomputable def ReflexPrimeDatum.localFractionEquiv {E : ReflexNumberField}
    (v : ReflexPrimeDatum E) :
    FractionRing v.localRing ≃+* FractionRing (𝓞 E.field) :=
  (Classical.choice (show Nonempty
      (FractionRing v.localRing ≃ₐ[v.localRing]
        FractionRing (𝓞 E.field)) by
    refine ⟨?_⟩
    convert FractionRing.algEquiv v.localRing (FractionRing (𝓞 E.field)) using 1
    ext
    simp [instAlgebraAtPrimeFractionRing]
    convert rfl
    exact Algebra.algebra_ext OreLocalization.instAlgebra
      OreLocalization.numeratorRingHom.toAlgebra (congrFun rfl))).toRingEquiv

/-- The local fraction-field equivalence respects the canonical map from the
prime localization. -/
theorem ReflexPrimeDatum.localFractionEquiv_algebraMap
    {E : ReflexNumberField} (v : ReflexPrimeDatum E) (x : v.localRing) :
    v.localFractionEquiv
        (algebraMap v.localRing (FractionRing v.localRing) x) =
      algebraMap v.localRing (FractionRing (𝓞 E.field)) x :=
  (Classical.choice (show Nonempty
      (FractionRing v.localRing ≃ₐ[v.localRing]
        FractionRing (𝓞 E.field)) by
    refine ⟨?_⟩
    convert FractionRing.algEquiv v.localRing (FractionRing (𝓞 E.field)) using 1
    ext
    simp [instAlgebraAtPrimeFractionRing]
    convert rfl
    exact Algebra.algebra_ext OreLocalization.instAlgebra
      OreLocalization.numeratorRingHom.toAlgebra (congrFun rfl))).commutes x

/-- The induced map on the actual fraction fields used by
`ICMGeometry.genericBase`.  It is constructed through the canonical
fraction-field identifications of the two prime localizations, avoiding any
change of algebra instance. -/
noncomputable def ReflexPrimeDatum.fractionRingHom {E F : ReflexNumberField}
    {h : E.field ≤ F.field} {v : ReflexPrimeDatum E} {w : ReflexPrimeDatum F}
    (hvw : v.LiesOver h w) :
    FractionRing v.localRing →+* FractionRing w.localRing := by
  let g : v.localRing →+* FractionRing (𝓞 F.field) :=
    (algebraMap w.localRing (FractionRing (𝓞 F.field))).comp
      (ReflexPrimeDatum.localizationHom hvw)
  exact w.localFractionEquiv.symm.toRingHom.comp
    ((IsFractionRing.lift (A := v.localRing)
      (K := FractionRing (𝓞 E.field)) (L := FractionRing (𝓞 F.field)) (g := g)
      ((IsFractionRing.injective w.localRing (FractionRing (𝓞 F.field))).comp
        (ReflexPrimeDatum.localizationHom_injective hvw))).comp
      v.localFractionEquiv.toRingHom)

/-- The generic fraction-field map restricts to the actual localized map. -/
theorem ReflexPrimeDatum.fractionRingHom_algebraMap
    {E F : ReflexNumberField} {h : E.field ≤ F.field}
    {v : ReflexPrimeDatum E} {w : ReflexPrimeDatum F}
    (hvw : v.LiesOver h w) (x : v.localRing) :
    ReflexPrimeDatum.fractionRingHom hvw
        (algebraMap v.localRing (FractionRing v.localRing) x) =
      algebraMap w.localRing (FractionRing w.localRing)
        (ReflexPrimeDatum.localizationHom hvw x) := by
  let g : v.localRing →+* FractionRing (𝓞 F.field) :=
    (algebraMap w.localRing (FractionRing (𝓞 F.field))).comp
      (ReflexPrimeDatum.localizationHom hvw)
  let hg : Function.Injective g :=
    (IsFractionRing.injective w.localRing (FractionRing (𝓞 F.field))).comp
      (ReflexPrimeDatum.localizationHom_injective hvw)
  change w.localFractionEquiv.symm
      ((IsFractionRing.lift (A := v.localRing)
        (K := FractionRing (𝓞 E.field)) (L := FractionRing (𝓞 F.field))
        (g := g) hg)
        (v.localFractionEquiv
          (algebraMap v.localRing (FractionRing v.localRing) x))) = _
  rw [ReflexPrimeDatum.localFractionEquiv_algebraMap,
    IsFractionRing.lift_algebraMap, RingEquiv.symm_apply_eq]
  exact (ReflexPrimeDatum.localFractionEquiv_algebraMap w
    (ReflexPrimeDatum.localizationHom hvw x)).symm

/-- The arithmetic square of local rings and their fraction fields is a
pushout.  Equivalently, extending the chosen prime-local ring and then passing
to the generic point gives precisely the larger fraction field. -/
theorem ReflexPrimeDatum.fractionRing_isPushout
    {E F : ReflexNumberField} {h : E.field ≤ F.field}
    {v : ReflexPrimeDatum E} {w : ReflexPrimeDatum F}
    (hvw : v.LiesOver h w) :
    letI : Algebra v.localRing (FractionRing v.localRing) :=
      OreLocalization.instAlgebra
    letI : Algebra w.localRing (FractionRing w.localRing) :=
      OreLocalization.instAlgebra
    IsPushout
      (CommRingCat.ofHom (ReflexPrimeDatum.localizationHom hvw))
      (CommRingCat.ofHom
        (algebraMap v.localRing (FractionRing v.localRing)))
      (CommRingCat.ofHom
        (algebraMap w.localRing (FractionRing w.localRing)))
      (CommRingCat.ofHom (ReflexPrimeDatum.fractionRingHom hvw)) := by
  letI : Algebra v.localRing (FractionRing v.localRing) :=
    OreLocalization.instAlgebra
  letI : Algebra w.localRing (FractionRing w.localRing) :=
    OreLocalization.instAlgebra
  letI : IsLocalization
      ((nonZeroDivisors v.localRing).map
        (ReflexPrimeDatum.localizationHom hvw))
      (FractionRing w.localRing) :=
    ReflexPrimeDatum.fractionRing_isLocalization_map_nonZeroDivisors hvw
  refine CommRingCat.isPushout_of_isLocalization
    (ReflexPrimeDatum.localizationHom hvw)
    (ReflexPrimeDatum.fractionRingHom hvw) ?_
    (nonZeroDivisors v.localRing)
  ext x
  simpa [instAlgebraAtPrimeFractionRing] using
    (ReflexPrimeDatum.fractionRingHom_algebraMap hvw x)

/-- A prime always exists: every ring of integers of a number field is
nontrivial, hence has a maximal — in particular prime — ideal.  Used to inhabit
the corrected carrier. -/
noncomputable def ReflexPrimeDatum.some (E : ReflexNumberField) : ReflexPrimeDatum E :=
  ⟨(Ideal.exists_maximal (𝓞 E.field)).choose,
    (Ideal.exists_maximal (𝓞 E.field)).choose_spec.isPrime⟩

/-- **Lying over constructs a prime upstairs.**  For an actual inclusion of
reflex fields `E ⊆ F`, the induced extension of rings of integers is finite,
hence integral.  The going-up theorem therefore constructs an actual prime of
`F` above any chosen prime of `E`; no target prime needs to be selected by a
transfer caller. -/
private noncomputable def ReflexPrimeDatum.liftViaGoingUp
    {E F : ReflexNumberField} (h : E.field ≤ F.field)
    (v : ReflexPrimeDatum E) : ReflexPrimeDatum F := by
  letI := ReflexNumberField.ringOfIntegersAlgebra h
  letI : Module.Finite (NumberField.RingOfIntegers E.field)
      (NumberField.RingOfIntegers F.field) :=
    ReflexNumberField.ringOfIntegersHom_finite h
  letI : Algebra E.field F.field :=
    (IntermediateField.inclusion h).toRingHom.toAlgebra
  let Q := Classical.choose
    (Ideal.exists_ideal_over_prime_of_isIntegral v.prime
      (⊥ : Ideal (NumberField.RingOfIntegers F.field)) (by simp))
  exact ⟨Q, (Classical.choose_spec
    (Ideal.exists_ideal_over_prime_of_isIntegral v.prime
      (⊥ : Ideal (NumberField.RingOfIntegers F.field)) (by simp))).2.1⟩

private theorem ReflexPrimeDatum.liftViaGoingUp_liesOver
    {E F : ReflexNumberField} (h : E.field ≤ F.field)
    (v : ReflexPrimeDatum E) : v.LiesOver h (v.liftViaGoingUp h) := by
  letI := ReflexNumberField.ringOfIntegersAlgebra h
  letI : Module.Finite (NumberField.RingOfIntegers E.field)
      (NumberField.RingOfIntegers F.field) :=
    ReflexNumberField.ringOfIntegersHom_finite h
  letI : Algebra E.field F.field :=
    (IntermediateField.inclusion h).toRingHom.toAlgebra
  exact (Classical.choose_spec
    (Ideal.exists_ideal_over_prime_of_isIntegral v.prime
      (⊥ : Ideal (NumberField.RingOfIntegers F.field)) (by simp))).2.2.symm

/-- **Lying over constructs a prime upstairs**, preserving the selected prime
definitionally in the reflexive case. -/
noncomputable def ReflexPrimeDatum.lift
    {E F : ReflexNumberField} (h : E.field ≤ F.field)
    (v : ReflexPrimeDatum E) : ReflexPrimeDatum F := by
  classical
  exact if hEF : E = F then hEF ▸ v else v.liftViaGoingUp h

@[simp]
theorem ReflexPrimeDatum.lift_refl
    {E : ReflexNumberField} (v : ReflexPrimeDatum E) :
    v.lift (le_refl E.field) = v := by
  simp [ReflexPrimeDatum.lift]

/-- The prime constructed by `ReflexPrimeDatum.lift` contracts to the original
prime. -/
theorem ReflexPrimeDatum.lift_liesOver
    {E F : ReflexNumberField} (h : E.field ≤ F.field)
    (v : ReflexPrimeDatum E) : v.LiesOver h (v.lift h) := by
  classical
  by_cases hEF : E = F
  · subst F
    have hh : h = le_refl E.field := Subsingleton.elim _ _
    subst h
    rw [ReflexPrimeDatum.lift_refl]
    rw [ReflexPrimeDatum.LiesOver,
      ReflexNumberField.ringOfIntegersHom_refl, Ideal.comap_id]
  · rw [ReflexPrimeDatum.lift, dif_neg hEF]
    exact v.liftViaGoingUp_liesOver h

/-- The reflexive divisibility relation holds for a prime over itself. -/
theorem ReflexPrimeDatum.liesOver_refl {E : ReflexNumberField} (v : ReflexPrimeDatum E) :
    v.LiesOver (le_refl E.field) v := by
  rw [ReflexPrimeDatum.LiesOver, ReflexNumberField.ringOfIntegersHom_refl, Ideal.comap_id]

/-- Lying-over is preserved when the source reflex field is replaced through
an actual equality.  This is the dependent transport used for Va3's equality
`E(G₁,X₁) = E(G,X)`. -/
theorem ReflexPrimeDatum.liesOver_transport_source
    {E F K : ReflexNumberField} (h : E = F)
    (i : F.field ≤ K.field) (v : ReflexPrimeDatum F) (w : ReflexPrimeDatum K)
    (hvw : v.LiesOver i w) :
    (h.symm ▸ v).LiesOver (by simpa [h] using i) w := by
  subst F
  exact hvw

/-- The local-ring homomorphism attached to a prime lying over itself is the
actual identity. This is the arithmetic base-change identity used in the
reflexive case of the preabelian transfer. -/
theorem ReflexPrimeDatum.localizationHom_refl {E : ReflexNumberField}
    (v : ReflexPrimeDatum E) :
    ReflexPrimeDatum.localizationHom (v.liesOver_refl) =
      RingHom.id v.localRing := by
  unfold ReflexPrimeDatum.localizationHom
  convert Localization.localRingHom_id v.prime using 1

/-- Equal reflex-prime records have canonically equivalent local rings. -/
noncomputable def ReflexPrimeDatum.localRingEquivOfEq
    {E : ReflexNumberField} {v w : ReflexPrimeDatum E} (h : v = w) :
    v.localRing ≃+* w.localRing := by
  subst w
  exact RingEquiv.refl _

/-- For equal prime records, the localization map supplied by a reflexive
lying-over proof is the canonical equivalence of their local rings. -/
theorem ReflexPrimeDatum.localizationHom_eq_localRingEquivOfEq
    {E : ReflexNumberField} {v w : ReflexPrimeDatum E}
    (h : E.field ≤ E.field) (e : v = w) (hvw : v.LiesOver h w) :
    ReflexPrimeDatum.localizationHom hvw =
      (ReflexPrimeDatum.localRingEquivOfEq e).toRingHom := by
  subst w
  have hh : h = le_refl E.field := Subsingleton.elim _ _
  subst h
  convert ReflexPrimeDatum.localizationHom_refl v using 1

/-! ## 2. The actual normalization operation

Objective C4.  GST's finite-level quotient `M₁/H₁^(p)` is *defined* in the
source as "the normalization of `M/H^(p)` in the ring of fractions of
`M_{1,E(G,X)}`".  At the level of rings this operation exists in pinned
Mathlib: it is the integral closure.  The old carrier replaced it by an
arbitrary `SourceNormalization : Type u`. -/

/-- **The normalization of the ring `A` inside the extension `L`**: Mathlib's
actual integral closure.  This is the actual content of the word
"normalization" in GST Corollary 8.2.3 and §8.2.4, at the affine level. -/
noncomputable def ringNormalization (A L : Type) [CommRing A] [CommRing L] [Algebra A L] :
    Subalgebra A L := integralClosure A L

/-- Every element of the normalization is actually integral over the base. -/
theorem ringNormalization_isIntegral {A L : Type} [CommRing A] [CommRing L] [Algebra A L]
    {x : L} (hx : x ∈ ringNormalization A L) : IsIntegral A x := hx

/-- The normalization is normal: nothing in `L` is integral over it except its
own elements.  (Mathlib's `integralClosure_idem`.) -/
theorem ringNormalization_idem (A L : Type) [CommRing A] [CommRing L] [Algebra A L] :
    integralClosure (ringNormalization A L) L = ⊥ := integralClosure_idem

/-- The normalization contains the image of the base. -/
theorem algebraMap_mem_ringNormalization {A L : Type} [CommRing A] [CommRing L] [Algebra A L]
    (a : A) : algebraMap A L a ∈ ringNormalization A L :=
  (ringNormalization A L).algebraMap_mem a

/-! ## 3. Actual integral models: schemes over `Spec O_(v)`

Objective C5.  Replaces `LowerIntegralModel : Type u`,
`SourceNormalization : Type u` and `TargetNormalization : Type u` by actual
schemes with actual structure morphisms to the actual `Spec` of the actual
localization. -/

/-- **An integral model over the actual ring `O`**: an actual scheme with an
actual morphism to the actual affine scheme `Spec O`.

This is the strongest actual model carrier available in pinned Mathlib.  Every
Vasiu/GST model of §8.2 (`M`, `M₁`, `M₂`, the finite-level quotients
`M/H^(p)`) is one of these. -/
structure IntegralModelScheme (O : Type) [CommRing O] where
  /-- The actual scheme. -/
  carrier : Scheme.{0}
  /-- The actual structure morphism to the actual `Spec O`. -/
  structureMorphism : carrier ⟶ Spec (CommRingCat.of O)

namespace IntegralModelScheme

/-- Transport an integral model across an equality of reflex fields, carrying
the prime and hence its local base ring at the same dependent index.  For the
Gate 3D cover this turns the model over the base prime into the model over the
transported cover prime, rather than pairing the cover datum with the wrong
reflex field. -/
noncomputable def transportReflexField
    {E₁ E₂ : ReflexNumberField} (h : E₁ = E₂)
    (w₂ : ReflexPrimeDatum E₂) (M : IntegralModelScheme w₂.localRing) :
    IntegralModelScheme (h.symm ▸ w₂).localRing := by
  subst E₂
  exact M

@[simp] theorem transportReflexField_rfl
    {E : ReflexNumberField} (w : ReflexPrimeDatum E)
    (M : IntegralModelScheme w.localRing) :
    transportReflexField rfl w M = M := rfl

end IntegralModelScheme

namespace IntegralModelScheme

/-- **`M_{O'}`**: the actual base change of an actual model along an actual ring
homomorphism, as an actual fibre product of schemes.  GST forms `M_{O_(v₂)}`
this way. -/
noncomputable def baseChange {O O' : Type} [CommRing O] [CommRing O'] (f : O →+* O')
    (M : IntegralModelScheme O) : IntegralModelScheme O' where
  carrier := pullback M.structureMorphism (Spec.map (CommRingCat.ofHom f))
  structureMorphism := pullback.snd _ _

/-- The actual projection `M_{O'} ⟶ M` of the base change. -/
noncomputable def baseChangeProjection {O O' : Type} [CommRing O] [CommRing O']
    (f : O →+* O') (M : IntegralModelScheme O) : (M.baseChange f).carrier ⟶ M.carrier :=
  pullback.fst _ _

/-- The affine model `Spec O` over itself: an actual scheme, used to inhabit
the carrier. -/
noncomputable def affine (O : Type) [CommRing O] : IntegralModelScheme O where
  carrier := Spec (CommRingCat.of O)
  structureMorphism := 𝟙 _

/-- `Spec O ⟶ Spec O` is actually smooth. -/
theorem affine_smooth (O : Type) [CommRing O] : Smooth (affine O).structureMorphism := by
  dsimp [affine]
  infer_instance

/-- `Spec O ⟶ Spec O` is actually étale. -/
theorem affine_etale (O : Type) [CommRing O] : Etale (affine O).structureMorphism := by
  dsimp [affine]
  infer_instance

end IntegralModelScheme

/-! ## 4. The actual finite-level tower

Objective C3/C1 (the "finite-level maps" clause).  Replaces
`FiniteLevel : LevelIndex → Type u`, `transition`, `IsFiniteEtaleTransition`
and `IsCompatibleFamily` by an actual diagram of actual schemes whose
transition morphisms are actually `AlgebraicGeometry.Etale`. -/

/-- **The finite-level tower of GST Corollary 8.2.3, on actual carriers**: the
finite-type quotients `M/H^(p)` of an actual model `M` and the actual étale
transition morphisms between them.

Étaleness is Mathlib's actual `AlgebraicGeometry.Etale`, not a caller-chosen
predicate; compatibility of the family is an actual equality of actual
morphisms. -/
structure FiniteLevelTower (O : Type) [CommRing O] (M : IntegralModelScheme O) where
  /-- The index set of compact open subgroups `H^(p)`. -/
  Level : Type
  /-- Levels are ordered by inclusion. -/
  levelPreorder : Preorder Level
  /-- There is at least one level. -/
  levelNonempty : Nonempty Level
  /-- The actual finite-level quotient model `M/H^(p)`. -/
  quotient : Level → IntegralModelScheme O
  /-- The actual projection `M ⟶ M/H^(p)`. -/
  projection : ∀ i, M.carrier ⟶ (quotient i).carrier
  /-- The projections are actually morphisms over `Spec O`. -/
  projection_over : ∀ i, projection i ≫ (quotient i).structureMorphism = M.structureMorphism
  /-- The actual transition morphism of the tower. -/
  transition : ∀ {i j : Level}, i ≤ j → ((quotient j).carrier ⟶ (quotient i).carrier)
  /-- **The transitions are actually étale** (GST: "the natural epimorphism
  `M₁/H₁'^(p) → M₁/H₁^(p)` is an étale cover"). -/
  transition_etale : ∀ {i j : Level} (hij : i ≤ j), Etale (transition hij)
  /-- The transitions are actually morphisms over `Spec O`. -/
  transition_over : ∀ {i j : Level} (hij : i ≤ j),
    transition hij ≫ (quotient i).structureMorphism = (quotient j).structureMorphism
  /-- The tower is actually compatible with the projections. -/
  projection_transition : ∀ {i j : Level} (hij : i ≤ j),
    projection j ≫ transition hij = projection i

attribute [instance] FiniteLevelTower.levelPreorder FiniteLevelTower.levelNonempty

namespace FiniteLevelTower

variable {O : Type} [CommRing O] {M : IntegralModelScheme O}

/-- **A composite of transitions is actually étale.**  Proved from Mathlib's
stability of étale morphisms under composition — in the old carrier this was
one more caller-chosen `Prop`. -/
theorem transition_comp_etale (F : FiniteLevelTower O M) {i j k : F.Level}
    (hij : i ≤ j) (hjk : j ≤ k) :
    Etale (F.transition hjk ≫ F.transition hij) := by
  haveI := F.transition_etale hij
  haveI := F.transition_etale hjk
  infer_instance

/-- The constant tower on a single level: the model is its own quotient and all
transitions are the identity.  Shows the actual tower carrier is inhabited. -/
noncomputable def const (M : IntegralModelScheme O) : FiniteLevelTower O M where
  Level := PUnit
  levelPreorder := inferInstance
  levelNonempty := inferInstance
  quotient := fun _ => M
  projection := fun _ => 𝟙 _
  projection_over := fun _ => Category.id_comp _
  transition := fun _ => 𝟙 _
  transition_etale := fun _ => inferInstance
  transition_over := fun _ => Category.id_comp _
  projection_transition := fun _ => Category.comp_id _

end FiniteLevelTower

/-! ## 5. Finite maps of Shimura triples and quadruples (Va3 §2.4)

Va3 §2.4 defines a map of Shimura pairs to be finite when its induced map on
derived groups is an isogeny.  At compatible hyperspecial levels this induces
the finite-level Shimura morphism; for quadruples the source reflex prime lies
over the target reflex prime.  The following carrier records exactly those
actual objects and relations.  It contains no generic Shimura scheme, model,
normalization, component, extension-property, or ICM conclusion. -/

/-- A finite map of Shimura triples `(G₁,X₁,H₁) → (G₂,X₂,H₂)` in the source
sense.  The derived groups are actual closed subgroups, the induced derived
map is an actual morphism whose square with the inclusions commutes, and its
isogeny property is the existing actual central-isogeny predicate. -/
structure FiniteShimuraTripleMap (S : ShimuraDatumBoundary.{v})
    (G₁ G₂ : AffineGroupHopf.{0, v} ℚ) (X₁ X₂ : S.Datum)
    (H₁ : FiniteAdelicLevel G₁) (H₂ : FiniteAdelicLevel G₂) where
  /-- The source pair satisfies Deligne's Shimura axioms. -/
  sourceIsShimuraPair : S.IsShimuraPair G₁ X₁
  /-- The target pair satisfies Deligne's Shimura axioms. -/
  targetIsShimuraPair : S.IsShimuraPair G₂ X₂
  /-- The actual map of Shimura pairs. -/
  pairMap : ShimuraPairMap S G₁ G₂ X₁ X₂
  /-- The actual closed subgroup playing the role of `G₁^der`. -/
  sourceDerived : G₁.ClosedSubgroup
  /-- The actual closed subgroup playing the role of `G₂^der`. -/
  targetDerived : G₂.ClosedSubgroup
  /-- The map induced on the two actual derived groups. -/
  derivedMap : AffineGroupHopf.Hom sourceDerived.toAffineGroup
    targetDerived.toAffineGroup
  /-- The derived map is the restriction of the underlying group map. -/
  derivedMap_commutes :
    AffineGroupHopf.Hom.comp pairMap.hom sourceDerived.inclusion =
      AffineGroupHopf.Hom.comp targetDerived.inclusion derivedMap
  /-- **Va3 §2.4 finiteness:** the induced derived-group map is an isogeny. -/
  derivedMap_isCentralIsogeny :
    AffineGroupHopf.Hom.IsCentralIsogeny derivedMap
  /-- The source finite-adelic level maps into the target level. -/
  levelCompatibility :
    H₁.MapsTo H₂ pairMap.hom

/-- A finite map of Shimura quadruples
`(G₁,X₁,H₁,v₁) → (G₂,X₂,H₂,v₂)`.  Functoriality of reflex fields gives
`E(G₂,X₂) ⊆ E(G₁,X₁)`, and `v₁` lies over `v₂`; these are actual subfield and
prime-contraction relations. -/
structure FiniteShimuraQuadrupleMap (S : ShimuraDatumBoundary.{v})
    (G₁ G₂ : AffineGroupHopf.{0, v} ℚ) (X₁ X₂ : S.Datum)
    (H₁ : FiniteAdelicLevel G₁) (H₂ : FiniteAdelicLevel G₂)
    (v₁ : ReflexPrimeDatum (S.reflexField X₁))
    (v₂ : ReflexPrimeDatum (S.reflexField X₂)) where
  /-- The underlying finite map of triples. -/
  tripleMap : FiniteShimuraTripleMap S G₁ G₂ X₁ X₂ H₁ H₂
  /-- The actual inclusion of reflex fields induced by the map. -/
  targetReflexField_le_source :
    (S.reflexField X₂).field ≤ (S.reflexField X₁).field
  /-- The source prime lies over the target prime. -/
  sourcePrime_liesOver_target :
    v₂.LiesOver targetReflexField_le_source v₁

namespace FiniteShimuraQuadrupleMap

/-- The actual morphism of generic reflex-prime bases associated to a finite
map of Shimura quadruples. -/
noncomputable def genericBaseMap
    {S : ShimuraDatumBoundary.{v}}
    {G₁ G₂ : AffineGroupHopf.{0, v} ℚ} {X₁ X₂ : S.Datum}
    {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
    {v₁ : ReflexPrimeDatum (S.reflexField X₁)}
    {v₂ : ReflexPrimeDatum (S.reflexField X₂)}
    (f : FiniteShimuraQuadrupleMap S G₁ G₂ X₁ X₂ H₁ H₂ v₁ v₂) :
    ICMGeometry.genericBase v₁.localRing ⟶
      ICMGeometry.genericBase v₂.localRing :=
  Spec.map (CommRingCat.ofHom
    (ReflexPrimeDatum.fractionRingHom f.sourcePrime_liesOver_target))

end FiniteShimuraQuadrupleMap

/-! ## 6. The external canonical-Shimura-geometry boundary

Objectives C4/C5/C6. Pinned Mathlib does not construct canonical Shimura
varieties or their functorial morphisms, so their scheme carriers and the
source-cited functoriality theorem remain external. Pro-étaleness is the concrete finite-tower/limit
notion, while scheme normalization and the integral-canonical-model property are the concrete
generic-fibre/extension-property notion of `ICMGeometry`. -/

/-- The source-facing generic Shimura variety attached to `(G,X,H,v)`.

The Shimura variety itself is not constructed in this repository, so its
scheme and structure map remain input.  Once these are fixed, however, being
an integral canonical model is the actual `ICMGeometry.IsIntegralCanonicalModel`
predicate, not another caller-chosen proposition. -/
structure GenericShimuraVariety (E : ReflexNumberField) (w : ReflexPrimeDatum E) where
  /-- The healthy-regular test schemes over `O_(v)`.  Production boundary
  data below prove that this is the single class fixed for the arithmetic
  base, rather than a group/datum/level-dependent choice. -/
  testClass : ICMGeometry.HealthyRegularTestClass w.localRing
  /-- The actual generic Shimura variety over the fraction field of `O_(v)`. -/
  carrier : Scheme.{0}
  /-- Its actual structure morphism over `Frac(O_(v))`. -/
  structureMorphism : carrier ⟶ ICMGeometry.genericBase w.localRing

/-- A represented Hodge domain for a rational affine group.  Its symmetry is
the action of the actual rational-point group `G(ℚ)`, not an unrelated
abstract group supplied by a canonical-model boundary. -/
structure RationalHodgeDomain (G : AffineGroupHopf.{0, v} ℚ) where
  /-- The points of the Hermitian symmetric domain/conjugacy class. -/
  carrier : Type v
  /-- The natural left action of `G(ℚ)` on the represented domain. -/
  rationalPointAction : MulAction (G.Points ℚ) carrier

attribute [instance] RationalHodgeDomain.rationalPointAction

/-- Scalar extension sends an actual rational point of `G` to its finite
adelic point. -/
noncomputable def rationalPointToFiniteAdele
    (G : AffineGroupHopf.{0, v} ℚ) :
    G.Points ℚ →* G.Points RationalFiniteAdeleRing :=
  AffineGroupHopf.Points.mapAlg G
    (Algebra.ofId ℚ RationalFiniteAdeleRing)

/-- The double-coset relation on `X × G(𝔸_f)`: rational points act
diagonally on the left, while the represented finite-adelic level acts on the
right. -/
def adelicEquivalent
    (G : AffineGroupHopf.{0, v} ℚ) (D : RationalHodgeDomain G)
    (H : FiniteAdelicLevel G)
    (a b : D.carrier × G.Points RationalFiniteAdeleRing) : Prop :=
  ∃ q : G.Points ℚ, ∃ h : H.subgroup,
    b.1 = q • a.1 ∧
    b.2 = rationalPointToFiniteAdele G q * a.2 * h.1

theorem adelicEquivalent_refl
    (G : AffineGroupHopf.{0, v} ℚ) (D : RationalHodgeDomain G)
    (H : FiniteAdelicLevel G)
    (a : D.carrier × G.Points RationalFiniteAdeleRing) :
    adelicEquivalent G D H a a := by
  refine ⟨1, 1, ?_, ?_⟩
  · simp
  · simp [rationalPointToFiniteAdele]

theorem adelicEquivalent_symm
    (G : AffineGroupHopf.{0, v} ℚ) (D : RationalHodgeDomain G)
    (H : FiniteAdelicLevel G)
    {a b : D.carrier × G.Points RationalFiniteAdeleRing}
    (hab : adelicEquivalent G D H a b) :
    adelicEquivalent G D H b a := by
  rcases hab with ⟨q, h, hD, hA⟩
  refine ⟨q⁻¹, h⁻¹, ?_, ?_⟩
  · rw [hD]
    simp
  · rw [hA]
    simp [rationalPointToFiniteAdele, mul_assoc]

theorem adelicEquivalent_trans
    (G : AffineGroupHopf.{0, v} ℚ) (D : RationalHodgeDomain G)
    (H : FiniteAdelicLevel G)
    {a b c : D.carrier × G.Points RationalFiniteAdeleRing}
    (hab : adelicEquivalent G D H a b)
    (hbc : adelicEquivalent G D H b c) :
    adelicEquivalent G D H a c := by
  rcases hab with ⟨q₁, h₁, hD₁, hA₁⟩
  rcases hbc with ⟨q₂, h₂, hD₂, hA₂⟩
  refine ⟨q₂ * q₁, h₁ * h₂, ?_, ?_⟩
  · rw [hD₂, hD₁]
    exact (mul_smul q₂ q₁ a.1).symm
  · rw [hA₂, hA₁]
    simp only [map_mul, Subgroup.coe_mul]
    simp [mul_assoc]

/-- The setoid presenting the adelic double quotient. -/
def adelicSetoid
    (G : AffineGroupHopf.{0, v} ℚ) (D : RationalHodgeDomain G)
    (H : FiniteAdelicLevel G) :
    Setoid (D.carrier × G.Points RationalFiniteAdeleRing) where
  r := adelicEquivalent G D H
  iseqv := ⟨adelicEquivalent_refl G D H,
    adelicEquivalent_symm G D H, adelicEquivalent_trans G D H⟩

/-- The represented complex adelic quotient
`G(ℚ) \ (X × G(𝔸_f) / H)` at the exact level subgroup `H`. -/
def AdelicDoubleQuotient
    (G : AffineGroupHopf.{0, v} ℚ) (D : RationalHodgeDomain G)
    (H : FiniteAdelicLevel G) := Quotient (adelicSetoid G D H)

/-- Enlarging the finite-adelic level enlarges the adelic equivalence
relation.  This is the exact relation-level input for the degeneracy maps in
the Shimura tower. -/
theorem adelicEquivalent_mono
    (G : AffineGroupHopf.{0, v} ℚ) (D : RationalHodgeDomain G)
    {H₁ H₂ : FiniteAdelicLevel G} (hH : H₁.subgroup ≤ H₂.subgroup)
    {a b : D.carrier × G.Points RationalFiniteAdeleRing}
    (hab : adelicEquivalent G D H₁ a b) :
    adelicEquivalent G D H₂ a b := by
  rcases hab with ⟨q, h, hD, hA⟩
  exact ⟨q, ⟨h.1, hH h.2⟩, hD, hA⟩

/-- The canonical degeneracy map from a finer finite-adelic level to a
coarser one.  Hecke equivariance for canonical models is formulated against
these exact tower maps, rather than an invalid action at an arbitrary fixed
level. -/
def adelicDoubleQuotientMapOfLE
    (G : AffineGroupHopf.{0, v} ℚ) (D : RationalHodgeDomain G)
    {H₁ H₂ : FiniteAdelicLevel G} (hH : H₁.subgroup ≤ H₂.subgroup) :
    AdelicDoubleQuotient G D H₁ → AdelicDoubleQuotient G D H₂ :=
  Quotient.map id (fun _ _ hab ↦ adelicEquivalent_mono G D hH hab)

namespace FiniteAdelicLevel

/-- The exact conjugate level `g⁻¹Hg`.  Its pointwise definition uses the
equivalent membership condition `gkg⁻¹ ∈ H`, which is the condition forced by
right multiplication on the finite-adelic coordinate of a double quotient. -/
noncomputable def conjugate
    {G : AffineGroupHopf.{0, v} ℚ} (H : FiniteAdelicLevel G)
    (g : G.Points RationalFiniteAdeleRing) : FiniteAdelicLevel G where
  subgroup := H.subgroup.comap (MulAut.conj g).toMonoidHom

/-- Conjugating by a fixed finite-adelic point preserves inclusions of exact
level subgroups. -/
theorem conjugate_mono
    {G : AffineGroupHopf.{0, v} ℚ} {H₁ H₂ : FiniteAdelicLevel G}
    (hH : H₁.subgroup ≤ H₂.subgroup)
    (g : G.Points RationalFiniteAdeleRing) :
    (H₁.conjugate g).subgroup ≤ (H₂.conjugate g).subgroup :=
  Subgroup.comap_mono hH

end FiniteAdelicLevel

private theorem rightTranslate_mul_conj
    {A : Type*} [Group A] (q a h g : A) :
    (q * a * h) * g = q * (a * g) * (g⁻¹ * h * g) := by
  calc
    (q * a * h) * g = q * (a * (h * g)) :=
      (mul_assoc (q * a) h g).trans (mul_assoc q a (h * g))
    _ = q * (a * (g * (g⁻¹ * (h * g)))) :=
      congrArg (fun z ↦ q * (a * z)) (mul_inv_cancel_left g (h * g)).symm
    _ = q * (a * (g * ((g⁻¹ * h) * g))) :=
      congrArg (fun z ↦ q * (a * (g * z))) (mul_assoc g⁻¹ h g).symm
    _ = q * ((a * g) * ((g⁻¹ * h) * g)) :=
      congrArg (fun z ↦ q * z) (mul_assoc a g ((g⁻¹ * h) * g)).symm
    _ = q * (a * g) * (g⁻¹ * h * g) :=
      (mul_assoc q (a * g) ((g⁻¹ * h) * g)).symm

/-- The conjugated level element forced by right translation, together with
the exact group identity needed to descend translation to the quotient.  This
small opaque lemma keeps the large represented point-group terms out of the
kernel reduction of `adelicEquivalent_rightTranslate`. -/
private theorem rightTranslate_conjugate_witness
    {A : Type*} [Group A] (H : Subgroup A) (g : A) (h : H) :
    ∃ h' : H.comap (MulAut.conj g).toMonoidHom,
      ∀ q a : A, (q * a * h.1) * g = q * (a * g) * h'.1 := by
  refine ⟨⟨g⁻¹ * h.1 * g, ?_⟩, ?_⟩
  · change g * (g⁻¹ * h.1 * g) * g⁻¹ ∈ H
    simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
      using h.2
  · intro q a
    exact rightTranslate_mul_conj q a h.1 g

/-- Right multiplication by `g` sends the represented adelic relation at
level `H` to the represented relation at the exact conjugate level `g⁻¹Hg`.
This is the relation-level input for the Hecke map on adelic quotients. -/
theorem adelicEquivalent_rightTranslate
    (G : AffineGroupHopf.{0, v} ℚ) (D : RationalHodgeDomain G)
    (H : FiniteAdelicLevel G) (g : G.Points RationalFiniteAdeleRing)
    {a b : D.carrier × G.Points RationalFiniteAdeleRing}
    (hab : adelicEquivalent G D H a b) :
    adelicEquivalent G D (H.conjugate g)
      (a.1, a.2 * g) (b.1, b.2 * g) := by
  rcases hab with ⟨q, h, hD, hA⟩
  rcases rightTranslate_conjugate_witness H.subgroup g h with ⟨h', hmul⟩
  refine ⟨q, h', hD, ?_⟩
  change b.2 * g =
    rationalPointToFiniteAdele G q * (a.2 * g) * h'.1
  rw [hA]
  exact hmul _ _

/-- Right multiplication by `g` on the finite-adelic coordinate descends to
the represented adelic double quotient, with target at the exact conjugate
level `g⁻¹Hg`. -/
noncomputable def adelicDoubleQuotientRightTranslate
    (G : AffineGroupHopf.{0, v} ℚ) (D : RationalHodgeDomain G)
    (H : FiniteAdelicLevel G) (g : G.Points RationalFiniteAdeleRing) :
    AdelicDoubleQuotient G D H → AdelicDoubleQuotient G D (H.conjugate g) :=
  Quotient.map (fun a ↦ (a.1, a.2 * g))
    (fun _ _ hab ↦ adelicEquivalent_rightTranslate G D H g hab)

/-- Right translation commutes with every exact level-degeneracy map.  In
particular, applying this square to a common intersection level gives the
finite-level compatibility required to define the corresponding Hecke
correspondence. -/
theorem adelicDoubleQuotientRightTranslate_natural
    (G : AffineGroupHopf.{0, v} ℚ) (D : RationalHodgeDomain G)
    {H₁ H₂ : FiniteAdelicLevel G} (hH : H₁.subgroup ≤ H₂.subgroup)
    (g : G.Points RationalFiniteAdeleRing)
    (x : AdelicDoubleQuotient G D H₁) :
    adelicDoubleQuotientMapOfLE G D (H₁.conjugate_mono hH g)
        (adelicDoubleQuotientRightTranslate G D H₁ g x) =
      adelicDoubleQuotientRightTranslate G D H₂ g
        (adelicDoubleQuotientMapOfLE G D hH x) := by
  refine Quotient.inductionOn x ?_
  intro a
  rfl

/-- The complex points of a generic Shimura scheme lying over a fixed
geometric point of its actual generic arithmetic base.  Keeping the triangle
in the type prevents a bare equivalence with all scheme morphisms from being
mistaken for algebraic complex uniformization. -/
def GenericShimuraVariety.ComplexPointsOver
    {E : ReflexNumberField} {w : ReflexPrimeDatum E}
    (V : GenericShimuraVariety E w)
    (b : Spec (CommRingCat.of ℂ) ⟶ ICMGeometry.genericBase w.localRing) :=
  {x : Spec (CommRingCat.of ℂ) ⟶ V.carrier // x ≫ V.structureMorphism = b}

/-- An actual morphism of generic Shimura schemes over the same arithmetic
base induces the corresponding map on complex points over a fixed geometric
base point.  This is the algebraic side of the finite-level Hecke square. -/
noncomputable def GenericShimuraVariety.ComplexPointsOver.map
    {E : ReflexNumberField} {w : ReflexPrimeDatum E}
    {V W : GenericShimuraVariety E w}
    {b : Spec (CommRingCat.of ℂ) ⟶ ICMGeometry.genericBase w.localRing}
    (f : V.carrier ⟶ W.carrier)
    (hf : f ≫ W.structureMorphism = V.structureMorphism) :
    V.ComplexPointsOver b → W.ComplexPointsOver b :=
  fun x ↦ ⟨x.1 ≫ f, by rw [Category.assoc, hf, x.2]⟩

/-- The absolute automorphism group of the complex coefficient field. -/
abbrev AbsoluteComplexGalois := ℂ ≃+* ℂ

/-- Absolute complex automorphisms act on complex-valued scheme points by
contravariant precomposition on `Spec ℂ`. -/
noncomputable instance complexSchemePointMulAction (X : Scheme) :
    MulAction AbsoluteComplexGalois (Spec (CommRingCat.of ℂ) ⟶ X) where
  smul σ x := Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x
  one_smul x := by
    change Spec.map (CommRingCat.ofHom
      (1 : AbsoluteComplexGalois).toRingHom) ≫ x = x
    rw [show CommRingCat.ofHom
      (1 : AbsoluteComplexGalois).toRingHom =
        𝟙 (CommRingCat.of ℂ) from rfl, Spec.map_id, Category.id_comp]
  mul_smul σ τ x := by
    change Spec.map (CommRingCat.ofHom (σ * τ).toRingHom) ≫ x =
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ x
    rw [← Category.assoc, ← Spec.map_comp]
    rfl

/-- The exact complex Galois group over a geometric point of an arithmetic
base: precisely those automorphisms whose action fixes that point. -/
noncomputable abbrev ComplexGaloisAtBasePoint {X : Scheme}
    (b : Spec (CommRingCat.of ℂ) ⟶ X) : Subgroup AbsoluteComplexGalois :=
  MulAction.stabilizer AbsoluteComplexGalois b

/-- The stabilizer of the arithmetic base point acts on the corresponding
fibre of complex points. -/
noncomputable instance GenericShimuraVariety.complexPointsOverMulAction
    {E : ReflexNumberField} {w : ReflexPrimeDatum E}
    (V : GenericShimuraVariety E w)
    (b : Spec (CommRingCat.of ℂ) ⟶ ICMGeometry.genericBase w.localRing) :
    MulAction (ComplexGaloisAtBasePoint b) (V.ComplexPointsOver b) where
  smul σ x := ⟨σ.1 • x.1, by
    change (Spec.map (CommRingCat.ofHom σ.1.toRingHom) ≫ x.1) ≫
      V.structureMorphism = b
    rw [Category.assoc, x.2]
    exact σ.2⟩
  one_smul x := Subtype.ext (one_smul AbsoluteComplexGalois x.1)
  mul_smul σ τ x := Subtype.ext (mul_smul σ.1 τ.1 x.1)

/-- Algebraic complex uniformization of an actual generic Shimura scheme by
an already constructed adelic double quotient `Q`.  The datum records the
chosen complex geometric point of the reflex-prime generic base and an
equivalence with the corresponding fibre of scheme-valued complex points.
It is deliberately only a uniformization datum: Galois/Hecke equivariance and
special-point reciprocity are separate canonical-model obligations. -/
structure AlgebraicComplexUniformization
    {E : ReflexNumberField} {w : ReflexPrimeDatum E}
    (Q : Type*) (V : GenericShimuraVariety E w) where
  basePoint : Spec (CommRingCat.of ℂ) ⟶ ICMGeometry.genericBase w.localRing
  equiv : Q ≃ V.ComplexPointsOver basePoint

/-- Every point supplied by algebraic complex uniformization lies over the
recorded complex point of the generic arithmetic base. -/
theorem AlgebraicComplexUniformization.equiv_structureMorphism
    {E : ReflexNumberField} {w : ReflexPrimeDatum E}
    {Q : Type*} {V : GenericShimuraVariety E w}
    (U : AlgebraicComplexUniformization Q V) (q : Q) :
    (U.equiv q).1 ≫ V.structureMorphism = U.basePoint :=
  (U.equiv q).2

/-- Algebraic Galois action on the represented adelic quotient, transported
through its exact complex uniformization.  The acting group is the stabilizer
of the recorded arithmetic base point, so the action remains on the exact
complex fibre rather than silently moving to a conjugate fibre. -/
noncomputable def AlgebraicComplexUniformization.galoisAction
    {E : ReflexNumberField} {w : ReflexPrimeDatum E}
    {Q : Type*} {V : GenericShimuraVariety E w}
    (U : AlgebraicComplexUniformization Q V) :
    MulAction (ComplexGaloisAtBasePoint U.basePoint) Q where
  smul σ q := U.equiv.symm (σ • U.equiv q)
  one_smul q := by
    change U.equiv.symm (1 • U.equiv q) = q
    rw [one_smul, U.equiv.symm_apply_apply]
  mul_smul σ τ q := by
    change U.equiv.symm ((σ * τ) • U.equiv q) =
      U.equiv.symm (σ • U.equiv (U.equiv.symm (τ • U.equiv q)))
    rw [U.equiv.apply_symm_apply, mul_smul]

/-- The represented uniformization is equivariant for the induced quotient
action and the actual algebraic action on its exact complex fibre. -/
theorem AlgebraicComplexUniformization.equiv_galoisAction
    {E : ReflexNumberField} {w : ReflexPrimeDatum E}
    {Q : Type*} {V : GenericShimuraVariety E w}
    (U : AlgebraicComplexUniformization Q V)
    (σ : ComplexGaloisAtBasePoint U.basePoint) (q : Q) :
    U.equiv ((U.galoisAction).smul σ q) = σ • U.equiv q := by
  simp [AlgebraicComplexUniformization.galoisAction]

/-- The generic Shimura-variety functoriality used in GST §8.2.4.  A map of
Shimura pairs with compatible level gives a morphism from the target Shimura
variety to the scalar extension of the base Shimura variety to the target
reflex field.  The source says that this morphism is pro-finite; at the scheme
level used here we retain its integral consequence.  Quasi-compactness and
quasi-separatedness then follow from affineness of integral morphisms, rather
than being two independent source obligations.  The carrier contains no
integral-model, normalization, open-component, pro-etale, extension-property,
or ICM conclusion. -/
structure GenericShimuraBaseChangeMap
    {E F : ReflexNumberField} {v : ReflexPrimeDatum E} {w : ReflexPrimeDatum F}
    (X : GenericShimuraVariety E v) (Y : GenericShimuraVariety F w)
    (b : ICMGeometry.genericBase w.localRing ⟶
      ICMGeometry.genericBase v.localRing) where
  /-- The actual map `Sh(G₂,X₂) → Sh(G,X)_{E(G₂,X₂)}`. -/
  hom : Y.carrier ⟶ Limits.pullback X.structureMorphism b
  /-- It is a morphism over the target generic arithmetic base. -/
  commutes : hom ≫ Limits.pullback.snd X.structureMorphism b = Y.structureMorphism
  /-- The pro-finite Shimura morphism is integral. -/
  [integral : IsIntegralHom hom]

attribute [instance] GenericShimuraBaseChangeMap.integral

namespace GenericShimuraBaseChangeMap

/-- Integral generic Shimura functoriality is automatically quasi-compact.
This is the finiteness input needed by relative normalization. -/
theorem quasiCompact
    {E F : ReflexNumberField} {v : ReflexPrimeDatum E} {w : ReflexPrimeDatum F}
    {X : GenericShimuraVariety E v} {Y : GenericShimuraVariety F w}
    {b : ICMGeometry.genericBase w.localRing ⟶
      ICMGeometry.genericBase v.localRing}
    (f : GenericShimuraBaseChangeMap X Y b) : QuasiCompact f.hom := by
  infer_instance

/-- Integral generic Shimura functoriality is separated, hence
quasi-separated.  Thus normalization does not require a second finiteness
assertion from the source theorem. -/
theorem quasiSeparated
    {E F : ReflexNumberField} {v : ReflexPrimeDatum E} {w : ReflexPrimeDatum F}
    {X : GenericShimuraVariety E v} {Y : GenericShimuraVariety F w}
    {b : ICMGeometry.genericBase w.localRing ⟶
      ICMGeometry.genericBase v.localRing}
    (f : GenericShimuraBaseChangeMap X Y b) : QuasiSeparated f.hom := by
  letI : IsSeparated f.hom := IsSeparated.of_isAffineHom f.hom
  infer_instance

attribute [instance] quasiCompact quasiSeparated

end GenericShimuraBaseChangeMap

/-- An actual morphism from a generic Shimura variety to an integral model,
with precisely the hypotheses required to construct its scheme-theoretic
normalization. -/
structure GenericToModelMap (X Y : Scheme.{0}) where
  /-- The generic-to-model morphism in which normalization is taken. -/
  hom : X ⟶ Y
  /-- Shimura varieties at finite level give quasi-compact generic maps. -/
  [quasiCompact : QuasiCompact hom]
  /-- The generic map is quasi-separated. -/
  [quasiSeparated : QuasiSeparated hom]

attribute [instance] GenericToModelMap.quasiCompact GenericToModelMap.quasiSeparated

@[ext]
theorem GenericToModelMap.ext {X Y : Scheme.{0}} {f g : GenericToModelMap X Y}
    (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- The generic point of an affine arithmetic base is quasi-compact. -/
theorem genericInclusion_quasiCompact (O : Type) [CommRing O] :
    QuasiCompact (ICMGeometry.genericInclusion O) := by
  change QuasiCompact (SchemeNormalization.specGenericMorphism O (FractionRing O))
  exact (SchemeNormalization.affineData O (FractionRing O)).quasiCompact

/-- The generic point of an affine arithmetic base is quasi-separated. -/
theorem genericInclusion_quasiSeparated (O : Type) [CommRing O] :
    QuasiSeparated (ICMGeometry.genericInclusion O) := by
  change QuasiSeparated (SchemeNormalization.specGenericMorphism O (FractionRing O))
  exact (SchemeNormalization.affineData O (FractionRing O)).quasiSeparated

/-- Every point of the fraction-field spectrum maps to the generic point of
the spectrum of a domain.  This elementary fact is used below to show that a
nonempty smooth component over Va3's Galois arithmetic base meets its generic
fibre. -/
theorem genericInclusion_apply_eq_genericPoint (O : Type) [CommRing O]
    [IsDomain O] (x : ICMGeometry.genericBase O) :
    ICMGeometry.genericInclusion O x = (⊥ : PrimeSpectrum O) := by
  change PrimeSpectrum.comap (algebraMap O (FractionRing O)) x = ⊥
  apply PrimeSpectrum.ext
  rw [PrimeSpectrum.comap_asIdeal, x.asIdeal.eq_bot_of_prime]
  exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective O (FractionRing O))

/-- Generic-fibre functoriality is the actual pullback of the original
morphism along the generic-point inclusion. -/
theorem ICMGeometry.isPullback_genericFibreMap
    {O : Type} [CommRing O] {M N : Scheme.{0}}
    {fM : M ⟶ ICMGeometry.baseScheme O}
    {fN : N ⟶ ICMGeometry.baseScheme O}
    (v : M ⟶ N) (hv : v ≫ fN = fM) :
    IsPullback (ICMGeometry.genericFibreMap v hv)
      (ICMGeometry.genericFibreProj fM)
      (ICMGeometry.genericFibreProj fN) v := by
  have htarget : IsPullback (ICMGeometry.genericFibreProj fN)
      (ICMGeometry.genericFibreStruct fN) fN
      (ICMGeometry.genericInclusion O) := IsPullback.of_hasPullback _ _
  have hsource : IsPullback (ICMGeometry.genericFibreProj fM)
      (ICMGeometry.genericFibreMap v hv ≫
        ICMGeometry.genericFibreStruct fN)
      (v ≫ fN) (ICMGeometry.genericInclusion O) := by
    have h := IsPullback.of_hasPullback fM (ICMGeometry.genericInclusion O)
    rwa [ICMGeometry.genericFibreMap_struct, hv]
  exact (IsPullback.of_bot hsource
    (by rw [ICMGeometry.genericFibreMap_proj]) htarget).flip

/-- The actual generic-point morphism, bundled with the QC/QS data required by
relative normalization. -/
noncomputable def genericInclusionMap (O : Type) [CommRing O] :
    GenericToModelMap (ICMGeometry.genericBase O) (ICMGeometry.baseScheme O) where
  hom := ICMGeometry.genericInclusion O
  quasiCompact := genericInclusion_quasiCompact O
  quasiSeparated := genericInclusion_quasiSeparated O

/-- For an integrally closed domain, its identity model is its actual relative
normalization in the generic point used by `ICMGeometry`. -/
theorem genericInclusion_isNormalization_id (O : Type) [CommRing O] [IsDomain O]
    [IsIntegrallyClosed O] :
    SchemeNormalization.IsNormalizationOfIn (genericInclusionMap O).hom
      (𝟙 (ICMGeometry.baseScheme O)) := by
  letI : Algebra O (FractionRing O) := OreLocalization.instAlgebra
  letI : IsFractionRing O (FractionRing O) :=
    Localization.isLocalization (R := O) (M := nonZeroDivisors O)
  exact SchemeNormalization.isNormalizationOfIn_id_of_isIntegrallyClosed
    O (FractionRing O)

attribute [local instance] genericInclusion_quasiCompact
  genericInclusion_quasiSeparated

/-- A smooth model over an integrally closed domain is its own relative
normalization in its generic fibre.  This is smooth base change of the fact
that `Spec O` is normal in `Spec Frac(O)`, transported across pullback
symmetry. -/
theorem smooth_genericFibreProj_isNormalization_id
    {O : Type} [CommRing O] [IsDomain O] [IsIntegrallyClosed O]
    {M : Scheme.{0}} (q : M ⟶ ICMGeometry.baseScheme O)
    (hq : Smooth q) :
    letI : QuasiCompact (ICMGeometry.genericFibreProj q) := by
      change QuasiCompact (Limits.pullback.fst q
        (ICMGeometry.genericInclusion O))
      infer_instance
    letI : QuasiSeparated (ICMGeometry.genericFibreProj q) := by
      change QuasiSeparated (Limits.pullback.fst q
        (ICMGeometry.genericInclusion O))
      infer_instance
    SchemeNormalization.IsNormalizationOfIn
      (ICMGeometry.genericFibreProj q) (𝟙 M) := by
  let i := ICMGeometry.genericInclusion O
  letI : QuasiCompact i := genericInclusion_quasiCompact O
  letI : QuasiSeparated i := genericInclusion_quasiSeparated O
  obtain ⟨e, he⟩ := genericInclusion_isNormalization_id O
  change e.hom ≫ i.fromNormalization = 𝟙 _ at he
  have hfrom : i.fromNormalization = e.inv := by
    apply (cancel_epi e.hom).mp
    rw [he]
    simp
  letI : IsIso i.fromNormalization := hfrom ▸ inferInstance
  letI : Smooth q := hq
  let j' := Limits.pullback.snd i q
  let c := i.normalizationPullback q
  let d := c ≫ Limits.pullback.snd i.fromNormalization q
  haveI : IsIso d := by
    dsimp only [d, c]
    infer_instance
  have hj' : SchemeNormalization.IsNormalizationOfIn j' (𝟙 M) := by
    refine ⟨(asIso d).symm, ?_⟩
    change inv d ≫ j'.fromNormalization = 𝟙 M
    rw [← Scheme.Hom.normalizationPullback_snd i q]
    change inv d ≫ d = 𝟙 M
    simp
  let s := Limits.pullbackSymmetry q i
  have hs : s.hom ≫ j' = ICMGeometry.genericFibreProj q := by
    exact Limits.pullbackSymmetry_hom_comp_snd q i
  convert SchemeNormalization.IsNormalizationOfIn.generic_precompose_iso
    j' hj' s using 1
  exact hs.symm

/-- The exact arithmetic index of a finite-level Shimura variety.

Unlike a loose tuple `(G, H, X, E, v)`, this represented object makes the
reflex prime depend definitionally on the reflex field of `X`.  It is the
index over which the canonical-model interface is to be assembled: a level
cannot accidentally be paired with a datum for another group, and a prime
cannot be supplied over an unrelated number field. -/
structure CanonicalModelIndex (S : ShimuraDatumBoundary.{v}) where
  group : AffineGroupHopf.{0, v} ℚ
  level : FiniteAdelicLevel group
  datum : S.Datum
  reflexPrime : ReflexPrimeDatum (S.reflexField datum)

/-- The analytic refinement of a canonical-model index.  Besides the exact
arithmetic tuple `(G,H,X,v)`, it carries the represented Hodge domain on which
the actual rational points of `G` act.  This is precisely the extra datum
needed to form the complex adelic quotient at the dependent group and level;
it cannot be recovered from the former loose `S.Datum` token alone. -/
structure CanonicalModelComplexIndex (S : ShimuraDatumBoundary.{v})
    extends CanonicalModelIndex S where
  hodgeDomain : RationalHodgeDomain toCanonicalModelIndex.group

/-- **The canonical-Shimura-geometry boundary of the preabelian transfer.**

Compare the old carrier, which had ten independent caller-chosen predicates on
caller-chosen types (`IsProEtaleSourceNormalization`,
`IsProEtaleTargetNormalization`, `IsOpenClosedTargetMap`,
`IsRegularFormallySmooth`, `HasSourceExtensionProperty`, `IsSourceSmooth`,
`HasTargetExtensionProperty`, `IsTargetSmooth`,
`IsSourceIntegralCanonicalModel`, `IsTargetIntegralCanonicalModel`), plus four
bare `Prop`s with witnesses.  Of those, *smoothness* and *open-closedness* are
now actual Mathlib notions (`Smooth`, `IsOpenImmersion`, `IsClosedImmersion`)
and disappear from the boundary entirely. Pro-étaleness is likewise now the
concrete finite-étale-tower/limit notion of `VasiuProEtaleCover`; what remains
here is the canonical generic Shimura scheme and the functoriality/pro-finiteness
theorem cited by Vasiu. -/

structure ModelGeometryBoundary (S : ShimuraDatumBoundary.{v}) where
  /-- Vasiu's one fixed healthy-regular test class for each reflex-prime
  arithmetic base.  This is base geometry, not data that may vary with an
  arbitrarily selected group/datum/level Shimura-scheme carrier. -/
  healthyRegularTestClass :
    (E : ReflexNumberField) → (w : ReflexPrimeDatum E) →
      ICMGeometry.HealthyRegularTestClass w.localRing
  /-- The actual generic Shimura variety `Sh_H(G,X)` over `Frac(O_(v))` and
  its structure morphism. -/
  genericShimuraVariety : (G : AffineGroupHopf.{0, v} ℚ) → FiniteAdelicLevel G →
    S.Datum → (E : ReflexNumberField) → (w : ReflexPrimeDatum E) →
    GenericShimuraVariety E w
  /-- Every indexed generic Shimura variety uses the one class fixed by its
  reflex-prime arithmetic base. -/
  genericShimuraVariety_testClass :
    ∀ (G : AffineGroupHopf.{0, v} ℚ) (H : FiniteAdelicLevel G)
      (X : S.Datum) (E : ReflexNumberField) (w : ReflexPrimeDatum E),
      (genericShimuraVariety G H X E w).testClass = healthyRegularTestClass E w
  /-- **Deligne functoriality plus Va3 §2.4 pro-finiteness.**  An actual finite
  map of actual Shimura quadruples induces the actual generic Shimura morphism
  over the actual reflex-prime base map.  The resulting integral morphism is
  the scheme-level consequence of Vasiu's `pro-finite` assertion.  This is a
  narrow canonical-Shimura-variety theorem boundary; it contains no integral
  model or transfer conclusion.  Citation: [De2, Cor. 5.4] for functoriality
  and Va3 §2.4 (definition/warning after the definition of finite maps) for
  pro-finiteness. -/
  finiteMapFunctoriality :
    ∀ {G₁ G₂ : AffineGroupHopf.{0, v} ℚ} {X₁ X₂ : S.Datum}
      {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
      {v₁ : ReflexPrimeDatum (S.reflexField X₁)}
      {v₂ : ReflexPrimeDatum (S.reflexField X₂)}
      (f : FiniteShimuraQuadrupleMap S G₁ G₂ X₁ X₂ H₁ H₂ v₁ v₂),
      GenericShimuraBaseChangeMap
        (genericShimuraVariety G₂ H₂ X₂ (S.reflexField X₂) v₂)
        (genericShimuraVariety G₁ H₁ X₁ (S.reflexField X₁) v₁)
        f.genericBaseMap

/-- The first non-negotiable part of the canonical-model interface at an
exact analytic index: algebraic complex uniformization by the represented
adelic double quotient for that same `G`, `X`, and `H`. -/
structure CanonicalModelAlgebraicUniformization
    (B : ModelGeometryBoundary S) (I : CanonicalModelComplexIndex S) where
  uniformization : AlgebraicComplexUniformization
    (AdelicDoubleQuotient I.group I.hodgeDomain I.level)
    (B.genericShimuraVariety I.group I.level I.datum
      (S.reflexField I.datum) I.reflexPrime)

/-- The exact algebraic uniformization certificate is a bijection from the
represented adelic quotient to complex scheme points over its recorded
arithmetic base point. -/
theorem CanonicalModelAlgebraicUniformization.bijective
    {B : ModelGeometryBoundary S} {I : CanonicalModelComplexIndex S}
    (C : CanonicalModelAlgebraicUniformization B I) :
    Function.Bijective C.uniformization.equiv :=
  C.uniformization.equiv.bijective

/- The former special-pair/reciprocity declarations were retired after the
4e159af audit: subgroup fixedness does not express Hodge factorization.
The valid fixed-point lemmas live in CanonicalModelSubgroupFixedPoint;
the invalid old contract is reproduced only in a focused regression. -/

/-- Represented finite-level Hecke equivariance for an exact canonical-model
index.  Right translation by `g` on the finite-adelic coordinate changes the
level from `H` to the exact conjugate `g⁻¹Hg`; the certificate supplies an
actual morphism of the two algebraic generic Shimura schemes and requires its
map on complex points to agree with that represented quotient map. -/
structure CanonicalModelHeckeEquivariance
    (B : ModelGeometryBoundary S) (I : CanonicalModelComplexIndex S)
    (C : CanonicalModelAlgebraicUniformization B I)
    (g : I.group.Points RationalFiniteAdeleRing) where
  conjugateUniformization :
    CanonicalModelAlgebraicUniformization B
      { I with level := I.level.conjugate g }
  heckeMap :
    (B.genericShimuraVariety I.group I.level I.datum
      (S.reflexField I.datum) I.reflexPrime).carrier ⟶
    (B.genericShimuraVariety I.group (I.level.conjugate g) I.datum
      (S.reflexField I.datum) I.reflexPrime).carrier
  heckeMap_over_base : heckeMap ≫
      (B.genericShimuraVariety I.group (I.level.conjugate g) I.datum
        (S.reflexField I.datum) I.reflexPrime).structureMorphism =
      (B.genericShimuraVariety I.group I.level I.datum
        (S.reflexField I.datum) I.reflexPrime).structureMorphism
  basePoint_eq : conjugateUniformization.uniformization.basePoint =
    C.uniformization.basePoint
  equivariant : ∀ q,
    conjugateUniformization.uniformization.equiv
        (adelicDoubleQuotientRightTranslate I.group I.hodgeDomain I.level g q) =
      basePoint_eq ▸
        GenericShimuraVariety.ComplexPointsOver.map heckeMap heckeMap_over_base
          (C.uniformization.equiv q)

namespace ModelGeometryBoundary

/-- **`M` is an integral canonical model of `(G,X,H,v)`**, with all clauses
expanded into actual scheme mathematics.  The witness is an actual
generic-fibre isomorphism, and `ICMGeometry.IsIntegralCanonicalModel` supplies
actual smoothness, surjectivity, compatibility over the fraction field, and
the extension property. -/
def IsIntegralCanonicalModel (B : ModelGeometryBoundary S)
    (G : AffineGroupHopf.{0, v} ℚ) (H : FiniteAdelicLevel G) (X : S.Datum)
    (E : ReflexNumberField) (w : ReflexPrimeDatum E)
    (M : IntegralModelScheme w.localRing) : Prop :=
  let V := B.genericShimuraVariety G H X E w
  ∃ e : ICMGeometry.genericFibre M.structureMorphism ≅ V.carrier,
    ICMGeometry.IsIntegralCanonicalModel V.testClass M.structureMorphism
      V.structureMorphism e

/-- An integral canonical model is actually smooth over `O_(v)`, directly
from the concrete definition rather than from a boundary implication. -/
theorem icm_smooth (B : ModelGeometryBoundary S)
    {G : AffineGroupHopf.{0, v} ℚ} {H : FiniteAdelicLevel G} {X : S.Datum}
    {E : ReflexNumberField} {w : ReflexPrimeDatum E} {M : IntegralModelScheme w.localRing}
    (h : B.IsIntegralCanonicalModel G H X E w M) : Smooth M.structureMorphism := by
  rcases h with ⟨e, he⟩
  exact he.smooth

/-- An integral canonical model is actually surjective over `Spec O_(v)`. -/
theorem icm_surjective (B : ModelGeometryBoundary S)
    {G : AffineGroupHopf.{0, v} ℚ} {H : FiniteAdelicLevel G} {X : S.Datum}
    {E : ReflexNumberField} {w : ReflexPrimeDatum E} {M : IntegralModelScheme w.localRing}
    (h : B.IsIntegralCanonicalModel G H X E w M) : Surjective M.structureMorphism := by
  rcases h with ⟨e, he⟩
  exact he.surjective

/-- An integral canonical model actually has Vasiu's extension property for
the healthy-regular test class attached to its generic Shimura variety. -/
theorem icm_extensionProperty (B : ModelGeometryBoundary S)
    {G : AffineGroupHopf.{0, v} ℚ} {H : FiniteAdelicLevel G} {X : S.Datum}
    {E : ReflexNumberField} {w : ReflexPrimeDatum E} {M : IntegralModelScheme w.localRing}
    (h : B.IsIntegralCanonicalModel G H X E w M) :
    ICMGeometry.HasExtensionProperty
      (B.genericShimuraVariety G H X E w).testClass M.structureMorphism := by
  rcases h with ⟨e, he⟩
  exact he.extensionProperty

/-- The source-facing integral-canonical-model predicate is invariant under
an actual isomorphism of integral models over `Spec O_(v)`. -/
theorem IsIntegralCanonicalModel.of_iso (B : ModelGeometryBoundary S)
    {G : AffineGroupHopf.{0, v} ℚ} {H : FiniteAdelicLevel G} {X : S.Datum}
    {E : ReflexNumberField} {w : ReflexPrimeDatum E}
    {M N : IntegralModelScheme w.localRing}
    (hM : B.IsIntegralCanonicalModel G H X E w M)
    (phi : M.carrier ≅ N.carrier)
    (hphi : phi.hom ≫ N.structureMorphism = M.structureMorphism) :
    B.IsIntegralCanonicalModel G H X E w N := by
  obtain ⟨eM, heM⟩ := hM
  exact ⟨ICMGeometry.genericIsoOfModelIso eM phi hphi,
    heM.of_iso phi hphi⟩

/-- **The isomorphic-component case of Va3 Lemma 6.2.3.** Existence of an
integral canonical model is equivalent on two actual models which are
isomorphic over `Spec O_(v)`. This is the bidirectional form needed when the
source argument identifies strict-henselian connected components. -/
theorem isIntegralCanonicalModel_iff_of_iso (B : ModelGeometryBoundary S)
    {G : AffineGroupHopf.{0, v} ℚ} {H : FiniteAdelicLevel G} {X : S.Datum}
    {E : ReflexNumberField} {w : ReflexPrimeDatum E}
    {M N : IntegralModelScheme w.localRing}
    (phi : M.carrier ≅ N.carrier)
    (hphi : phi.hom ≫ N.structureMorphism = M.structureMorphism) :
    B.IsIntegralCanonicalModel G H X E w M ↔
      B.IsIntegralCanonicalModel G H X E w N := by
  constructor
  · exact fun hM => hM.of_iso B phi hphi
  · intro hN
    apply hN.of_iso B phi.symm
    rw [← hphi]
    simp

/-- **Model-level uniqueness in the source vocabulary ([Va3, 3.2.4]).**
Two integral canonical models of the same Shimura variety and level are
actually isomorphic over `Spec O_(v)`.  Thus the component isomorphisms used
in the last clause of Va3 Lemma 6.2.3 need not be supplied as an additional
comparison assumption once both sides have been identified as integral
canonical models. -/
theorem IsIntegralCanonicalModel.exists_model_iso (B : ModelGeometryBoundary S)
    {G : AffineGroupHopf.{0, v} ℚ} {H : FiniteAdelicLevel G} {X : S.Datum}
    {E : ReflexNumberField} {w : ReflexPrimeDatum E}
    {M N : IntegralModelScheme w.localRing}
    (hM : B.IsIntegralCanonicalModel G H X E w M)
    (hN : B.IsIntegralCanonicalModel G H X E w N) :
    ∃ phi : M.carrier ≅ N.carrier,
      phi.hom ≫ N.structureMorphism = M.structureMorphism := by
  obtain ⟨eM, heM⟩ := hM
  obtain ⟨eN, heN⟩ := hN
  obtain ⟨⟨phi, hphi⟩, -, -⟩ :=
    ICMGeometry.icm_uniquely_isomorphic heM heN
  exact ⟨phi, hphi⟩

section FiniteLevelPredicates

variable {S : ShimuraDatumBoundary.{v}} (B : ModelGeometryBoundary.{v} S)

/-- **`M` is a finite-level model of `(G,X,H,v)`** — [Va3, 3.2.3 2)] at the level `H`:
smooth and surjective over `Spec O_(v)`, with an actual generic identification with the
boundary's generic Shimura variety.  No extension property. -/
def IsFiniteLevelModel (G : AffineGroupHopf.{0, v} ℚ) (H : FiniteAdelicLevel G) (X : S.Datum)
    (E : ReflexNumberField) (w : ReflexPrimeDatum E) (M : IntegralModelScheme w.localRing) :
    Prop :=
  let V := B.genericShimuraVariety G H X E w
  ∃ e : ICMGeometry.genericFibre M.structureMorphism ≅ V.carrier,
    ICMGeometry.IsSmoothIntegralModel M.structureMorphism V.structureMorphism e

/-- **`M` is the finite level `H` of an integral canonical model of `(G,X,v)`** —
[Va3, 3.2.3 1), 2), 3)] with the extension property placed where the source places it:
`M` is a finite-level model, and an all-level object with the extension property (for the
boundary's test class) is a pro-étale cover of `M`. -/
def IsFiniteLevelOfICM (G : AffineGroupHopf.{0, v} ℚ) (H : FiniteAdelicLevel G) (X : S.Datum)
    (E : ReflexNumberField) (w : ReflexPrimeDatum E) (M : IntegralModelScheme w.localRing) :
    Prop :=
  B.IsFiniteLevelModel G H X E w M ∧
    ICMGeometry.HasAllLevelCoverWithEP (B.genericShimuraVariety G H X E w).testClass
      M.structureMorphism

variable {B} {G : AffineGroupHopf.{0, v} ℚ} {H : FiniteAdelicLevel G} {X : S.Datum}
  {E : ReflexNumberField} {w : ReflexPrimeDatum E} {M : IntegralModelScheme w.localRing}

/-- The old single-object predicate gives the finite-level geometry. -/
theorem IsIntegralCanonicalModel.toIsFiniteLevelModel
    (h : B.IsIntegralCanonicalModel G H X E w M) : B.IsFiniteLevelModel G H X E w M := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, he.toIsSmoothIntegralModel⟩

/-- **The old single-object predicate implies the new one**, along the identity cover.
Everything proved against `IsIntegralCanonicalModel` therefore also proves the corrected
statement; the corrected statement is strictly weaker and is the one real data can
satisfy. -/
theorem IsIntegralCanonicalModel.toIsFiniteLevelOfICM
    (h : B.IsIntegralCanonicalModel G H X E w M) : B.IsFiniteLevelOfICM G H X E w M :=
  ⟨IsIntegralCanonicalModel.toIsFiniteLevelModel h,
    ⟨ICMGeometry.AllLevelCoverWithEP.ofHasExtensionProperty (B.icm_extensionProperty h)⟩⟩

/-- A finite-level model is smooth over `Spec O_(v)`. -/
theorem IsFiniteLevelModel.smooth (h : B.IsFiniteLevelModel G H X E w M) :
    Smooth M.structureMorphism := by
  obtain ⟨_, he⟩ := h
  exact he.smooth

/-- A finite-level model is surjective onto `Spec O_(v)`. -/
theorem IsFiniteLevelModel.surjective (h : B.IsFiniteLevelModel G H X E w M) :
    Surjective M.structureMorphism := by
  obtain ⟨_, he⟩ := h
  exact he.surjective

/-- The finite level of an integral canonical model is smooth over `Spec O_(v)`. -/
theorem IsFiniteLevelOfICM.smooth (h : B.IsFiniteLevelOfICM G H X E w M) :
    Smooth M.structureMorphism :=
  h.1.smooth

/-- A finite-level model with the extension property is an integral canonical model in
the old single-object sense. -/
theorem IsFiniteLevelModel.toIsIntegralCanonicalModel (h : B.IsFiniteLevelModel G H X E w M)
    (hep : ICMGeometry.HasExtensionProperty (B.genericShimuraVariety G H X E w).testClass
      M.structureMorphism) :
    B.IsIntegralCanonicalModel G H X E w M := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, he.toIsIntegralCanonicalModel hep⟩

end FiniteLevelPredicates

end ModelGeometryBoundary

/-! ## 6. The corrected preabelian transfer source data -/

/-! The target derived subgroup is not caller-selected.  It is the actual
scheme-theoretic image of the closed immersion from the cover derived group;
the Hopf first isomorphism theorem constructs the resulting identification. -/

namespace DerivedImageData

variable {G H : AffineGroupHopf ℚ}

noncomputable def image (f : AffineGroupHopf.Hom G H)
    (hf : Function.Surjective f) : H.ClosedSubgroup :=
  ⟨HopfIdeal.kerOfSurjective f hf⟩

noncomputable def identification (f : AffineGroupHopf.Hom G H)
    (hf : Function.Surjective f) :
    AffineGroupHopf.Hom G (image f hf).toAffineGroup :=
  HopfIdeal.quotientKerBialgHom f hf

theorem identification_isIso (f : AffineGroupHopf.Hom G H)
    (hf : Function.Surjective f) :
    (identification f hf).IsIsomorphism := by
  exact (HopfIdeal.quotientKerOfSurjectiveBialgEquiv f hf).bijective

theorem identification_commutes (f : AffineGroupHopf.Hom G H)
    (hf : Function.Surjective f) :
    AffineGroupHopf.Hom.comp (image f hf).inclusion (identification f hf) = f := by
  ext a
  rfl

end DerivedImageData

variable {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
  {Lb : GoodEmbeddingBoundary.{v}}

/- **The corrected source data of GST §8.2.4.**

Its fields are partitioned exactly as Objective C6 requires.

**Constructed / actual.**  The corrected good-Hodge-cover datum of Job B (which
carries the actual groups `G`, `G₁`, the actual morphism `G₁ → G`, the actual
centre, the actual reflex fields, the actual good lattice, the actual flat
integral models at `p` and the named local levels); the actual target group
`G₂`, the actual morphism `G₂ → G`, the actual derived closed subgroups and the
actual isogeny `G₂^der → G^der`; the actual isomorphism `G₁^der ≅ G₂^der`; the
actual equality `E(G₁,X₁) = E(G,X)` and the actual inclusion
`E(G,X) ≤ E(G₂,X₂)`; the actual primes `v`, `v₂` with the actual divisibility;
the actual models `M`, `M₁` as actual schemes over the actual `Spec O_(v)`; the
actual finite-level tower with actually étale transitions; the actual level
compatibility as an actual containment of actual subgroups.  Genuine
reductivity of the three integral models and hyperspeciality of the named
local levels remain separate source obligations.

**External boundary.**  The chosen generic Shimura varieties, the Shimura
vocabulary `S`, and the good-embedding boundary
`Lb` inherited from Jobs A and B.  The ICM clauses themselves are concrete. -/
namespace IntegralModelAtP

/-- The actual `p`-adic integral level attached to the integral model stored
in the transfer carrier: extend a `Z_p`-point to `Q_p`, identify the resulting
generic-fibre point with a point of `G`, and take the image subgroup. -/
noncomputable def padicIntegralLevel
    {p : ℕ} {hp : p.Prime} {G : AffineGroupHopf.{0, v} ℚ}
    (M : IntegralModelAtP p hp G) :
    Subgroup (G.Points (RationalPadicField p hp)) := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Algebra (IntLocalizedAt p hp) ℤ_[p] :=
    RingHom.toAlgebra (intLocalizedAtToPadicInt p)
  letI : Algebra (IntLocalizedAt p hp) ℚ_[p] :=
    RingHom.toAlgebra (intLocalizedAtToPadic p)
  letI : IsScalarTower (IntLocalizedAt p hp) ℤ_[p] ℚ_[p] :=
    IsScalarTower.of_algebraMap_eq'
      (padicInt_inclusion_comp_intLocalizedAtToPadicInt p).symm
  letI : IsScalarTower (IntLocalizedAt p hp) ℚ ℚ_[p] :=
    IsScalarTower.of_algebraMap_eq' rfl
  exact
    ((AffineGroupHopf.Hom.pointsMap (A := ℚ_[p])
        M.genericFibreComparison).comp
      ((AffineGroupHopf.pointsBaseChangeEquiv M.model ℚ ℚ_[p]).symm.toMonoidHom.comp
        (AffineGroupHopf.Points.mapAlg M.model
          (IsScalarTower.toAlgHom (IntLocalizedAt p hp) ℤ_[p] ℚ_[p])))).range

end IntegralModelAtP

/-- The cover and adjoint reflex fields are equal as soon as the toric reflex
field is already contained in the adjoint reflex field.

This is the reusable, semantically prior form of the reflex-field calculation
needed to index the cover canonical model: it depends only on the corrected
Hodge cover and the source-field inclusion, not on any integral-model data. -/
theorem coverReflexField_eq_of_toric_le
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {L : GoodEmbeddingBoundary.{v}}
    (C : CorrectedGoodHodgeCoverSourceData p hp S L)
    (h : (S.toricReflexField C.coverDatum).field ≤
      (S.reflexField C.adjointDatum).field) :
    S.reflexField C.coverDatum = S.reflexField C.adjointDatum := by
  apply ReflexNumberField.ext
  rw [C.reflexField_eq_sup]
  exact sup_eq_left.mpr h

/-- The corrected source data of GST §8.2.4, on the actual represented
groups, integral models, levels, Shimura data, reflex fields, and schemes. -/
structure CorrectedPreabelianTransferData (p : ℕ) (hp : p.Prime)
    (S : ShimuraDatumBoundary.{v})
    (Lb : GoodEmbeddingBoundary.{v}) (B : ModelGeometryBoundary.{v} S) where
  /-- **Job B, load-bearing**: the corrected good Hodge cover `(G₁,X₁) → (G,X)`
  with all of its actual carriers. -/
  hodgeCover : CorrectedGoodHodgeCoverSourceData.{v} p hp S Lb
  /-- **The target Shimura pair `(G₂,X₂)`**, on an actual represented
  `ℚ`-group. -/
  targetGroup : AffineGroupHopf.{0, v} ℚ
  /-- Its datum `X₂`. -/
  targetDatum : S.Datum
  /-- `(G₂,X₂)` is a Shimura pair. -/
  targetIsShimuraPair : S.IsShimuraPair targetGroup targetDatum
  /-- **The map of Shimura pairs `(G₂,X₂) → (G,X)`**, group side: an actual
  morphism of actual represented groups. -/
  targetToBase : AffineGroupHopf.Hom targetGroup hodgeCover.adjointGroup
  /-- The same map on the datum side: `targetToBase` takes `X₂` into `X` in
  the exact sense of Va3 §2.4. -/
  targetToBase_mapsDatum :
    S.MapsDatum targetToBase targetDatum hodgeCover.adjointDatum
  /-- The actual closed immersion of the Hodge-cover derived group into the
  target.  Its scheme-theoretic image constructs `G₂^der` internally. -/
  coverDerivedEmbedding :
    AffineGroupHopf.Hom hodgeCover.coverDerived.toAffineGroup targetGroup
  /-- The displayed morphism is a closed immersion, so the Hopf first
  isomorphism theorem identifies the cover derived group with its image. -/
  coverDerivedEmbedding_isClosedImmersion :
    Function.Surjective coverDerivedEmbedding
  /-- The semantically prior actual restriction
  `G₁^der → G₂ → G^ad` is a central isogeny after factoring through
  the internally fixed whole adjoint subgroup.  The later restriction from
  the scheme-theoretic image `G₂^der` is derived below by transport across
  the Hopf first-isomorphism identification; callers do not state the
  image-level conclusion consumed by the finite-map package. -/
  coverDerivedToBase_isCentralIsogeny :
    AffineGroupHopf.Hom.IsCentralIsogeny
      ((AffineGroupHopf.ClosedSubgroup.whole hodgeCover.adjointGroup).factorMap
        (AffineGroupHopf.Hom.comp targetToBase
          coverDerivedEmbedding)
        (by
          intro a ha
          change a = 0 at ha
          rw [ha, map_zero]))
  /-- An actual flat `Z_(p)`-model of `G₂` with the correct generic fibre.
  This field does not by itself prove that `G_{2,Q_p}` is unramified. -/
  targetIntegralModel : IntegralModelAtP.{v} p hp targetGroup
  /-- **The exact target model is unramified:** it is smooth, has genuinely
  reductive geometric fibres, and has the named target as generic fibre. -/
  targetIntegralModel_isUnramifiedAtP : targetIntegralModel.IsUnramified
  /-- The actual local level `H_{2p} <= G₂(Q_p)`. -/
  targetPAdicLevel : PAdicLevel p hp targetGroup
  /-- **The target level is hyperspecial at the chosen integral model:** the
  named subgroup `H_{2p}` is literally the `Z_p`-points of the represented
  target model.  This is the level-identification half of the GST §8.2.4
  unramified/hyperspecial source input, at the exact dependent target. -/
  targetPAdicLevel_isHyperspecial :
    targetPAdicLevel.subgroup = targetIntegralModel.padicIntegralLevel
  /-- The actual prime-to-`p` level `H₂^p <= G₂(A_f^p)`. -/
  targetAwayFromPLevel : AwayFromPLevel p hp targetGroup
  /-- The actual assembled level `H₂ <= G₂(A_f)`. -/
  targetFiniteAdelicLevel : FiniteAdelicLevel targetGroup
  /-- The target local level maps to the base local level. -/
  targetToBasePAdicLevelCompatibility :
    targetPAdicLevel.MapsTo hodgeCover.adjointPAdicLevel targetToBase
  /-- The target prime-to-`p` level maps to the base prime-to-`p` level. -/
  targetToBaseAwayFromPLevelCompatibility :
    targetAwayFromPLevel.MapsTo hodgeCover.adjointAwayFromPLevel targetToBase
  /-- The target finite-adelic level maps to the base finite-adelic level. -/
  targetToBaseFiniteAdelicLevelCompatibility :
    targetFiniteAdelicLevel.MapsTo
      hodgeCover.adjointFiniteAdelicLevel targetToBase
  /-- **The finite map used in Va3 Lemma 6.2.3**, group side.  After the
  toric-part/quasi-fibre-product replacement of Va3 3.2.7(3), the target
  quadruple maps to the auxiliary Hodge-cover quadruple.  This is an actual
  represented group morphism; it is not reconstructed from the derived-group
  isomorphism. -/
  targetToCover : AffineGroupHopf.Hom targetGroup hodgeCover.coverGroup
  /-- The same finite comparison on Shimura data. -/
  targetToCover_mapsDatum :
    S.MapsDatum targetToCover targetDatum hodgeCover.coverDatum
  /-- On the actual closed immersion of the cover derived group into the
  target, the finite comparison restricts to the cover-derived inclusion.
  This is semantically prior to the inverse-identification square used by the
  finite Shimura map; that square is derived below from the Hopf first
  isomorphism theorem. -/
  targetToCover_coverDerivedEmbedding_commutes :
    AffineGroupHopf.Hom.comp targetToCover coverDerivedEmbedding =
      hodgeCover.coverDerived.inclusion
  /-- The target local level maps into the Hodge-cover local level. -/
  targetToCoverPAdicLevelCompatibility :
    targetPAdicLevel.MapsTo hodgeCover.coverPAdicLevel targetToCover
  /-- The target prime-to-`p` level maps into the Hodge-cover level. -/
  targetToCoverAwayFromPLevelCompatibility :
    targetAwayFromPLevel.MapsTo hodgeCover.coverAwayFromPLevel targetToCover
  /-- The target finite-adelic level maps into the Hodge-cover level. -/
  targetToCoverFiniteAdelicLevelCompatibility :
    targetFiniteAdelicLevel.MapsTo hodgeCover.coverFiniteAdelicLevel targetToCover
  /-- **The toric factor introduces no larger reflex field:**
  `E(Res_{K/ℚ} 𝔾_m,h_T) ⊆ E(G,X)`.  Together with the already carried
  Vasiu 6.5.1.1(c) compositum theorem, this implies
  `E(G₁,X₁) = E(G,X)`.  The transfer carrier therefore asks only for this
  semantically prior inclusion, not for the equality consumed downstream. -/
  toricReflexField_le_adjoint :
    (S.toricReflexField hodgeCover.coverDatum).field ≤
      (S.reflexField hodgeCover.adjointDatum).field
  /-- **`E(G₂,X₂) ⊇ E(G,X)`**: an actual inclusion of actual subfields of the
  fixed `AlgebraicClosure ℚ`, replacing the old
  `TargetReflexFieldIdentification : Prop`. -/
  baseReflexField_le :
    (S.reflexField hodgeCover.adjointDatum).field ≤ (S.reflexField targetDatum).field
  /-- **The prime `v` of `E(G,X)`**, an actual prime ideal of the actual ring of
  integers. -/
  basePrime : ReflexPrimeDatum (S.reflexField hodgeCover.adjointDatum)
  /-- **`M`**, the actual integral canonical model of `(G,X,H_p,v)`: an actual
  scheme over the actual `Spec O_(v)`. -/
  baseModel : IntegralModelScheme basePrime.localRing
  /-- `M` is the finite level `H_p` of an integral canonical model ([Va3, 3.2.3]): a
  finite-level model (smooth, surjective, generically identified) with a pro-étale
  all-level object over it carrying the extension property.  (Iteration 4: this replaces
  the old single-object predicate, which asserted the extension property at the finite
  level itself — false for real non-compact data, audit item 2a.) -/
  baseGenericIso : ICMGeometry.genericFibre baseModel.structureMorphism ≅
    (B.genericShimuraVariety hodgeCover.adjointGroup
      hodgeCover.adjointFiniteAdelicLevel hodgeCover.adjointDatum
      (S.reflexField hodgeCover.adjointDatum) basePrime).carrier
  /-- The finite-level geometry of `M` along `baseGenericIso` (smooth, surjective, generic
  identification over the fraction field). -/
  baseModel_isSmoothIntegralModel : ICMGeometry.IsSmoothIntegralModel baseModel.structureMorphism
    (B.genericShimuraVariety hodgeCover.adjointGroup
      hodgeCover.adjointFiniteAdelicLevel hodgeCover.adjointDatum
      (S.reflexField hodgeCover.adjointDatum) basePrime).structureMorphism baseGenericIso
  /-- A pro-étale all-level object over `M` carries the extension property. -/
  baseModel_allLevelEP : ICMGeometry.HasAllLevelCoverWithEP
    (B.genericShimuraVariety hodgeCover.adjointGroup
      hodgeCover.adjointFiniteAdelicLevel hodgeCover.adjointDatum
      (S.reflexField hodgeCover.adjointDatum) basePrime).testClass
    baseModel.structureMorphism
  /-- **The finite-level tower `M/H^(p)`** of GST Cor. 8.2.3, with actually
  étale transitions. -/
  baseTower : FiniteLevelTower basePrime.localRing baseModel
  /-- **`M₁`**, the normalization of `M` in `Sh(G₁,X₁)/H_{1p}`: an actual scheme
  over the actual `Spec O_(v)`. -/
  coverModel : IntegralModelScheme basePrime.localRing
  /-- The actual map from the generic Shimura variety into `M`, specifying the
  generic object in which `M₁` is the normalization. -/
  coverGenericToBaseModel : GenericToModelMap
    (B.genericShimuraVariety hodgeCover.coverGroup
      hodgeCover.coverFiniteAdelicLevel hodgeCover.coverDatum
      (S.reflexField hodgeCover.adjointDatum) basePrime).carrier
    baseModel.carrier
  /-- The actual morphism `M₁ ⟶ M`. -/
  coverNormalization : coverModel.carrier ⟶ baseModel.carrier
  /-- It is actually a morphism over `Spec O_(v)`. -/
  coverNormalization_over :
    coverNormalization ≫ baseModel.structureMorphism = coverModel.structureMorphism
  /-- It actually realizes Mathlib's constructed relative normalization in
  `Sh(G₁,X₁)/H_{1p}`. -/
  coverNormalization_isNormalization : SchemeNormalization.IsNormalizationOfIn
    coverGenericToBaseModel.hom coverNormalization
  /-- **`M₁` is a pro-étale cover of `M`** (GST Cor. 8.2.3), on the actual
  morphism. -/
  coverModel_proEtale : ProEtale.IsVasiuProEtaleCover coverNormalization
  /-- `M₁` is a finite-level model of `(G₁,X₁,H_{1p},v)`: geometry only.  Its all-level
  extension property follows from the base's (`TransferCoverFromBase`, [Va3, 3.2.3.1 5)]);
  the old single-object predicate (audit item 2b) is no longer demanded. -/
  coverGenericIso : ICMGeometry.genericFibre coverModel.structureMorphism ≅
    (B.genericShimuraVariety hodgeCover.coverGroup
      hodgeCover.coverFiniteAdelicLevel hodgeCover.coverDatum
      (S.reflexField hodgeCover.adjointDatum) basePrime).carrier
  /-- The finite-level geometry of `M₁` along `coverGenericIso`. -/
  coverModel_isSmoothIntegralModel : ICMGeometry.IsSmoothIntegralModel
    coverModel.structureMorphism
    (B.genericShimuraVariety hodgeCover.coverGroup
      hodgeCover.coverFiniteAdelicLevel hodgeCover.coverDatum
      (S.reflexField hodgeCover.adjointDatum) basePrime).structureMorphism coverGenericIso
  /-- **The all-level Hodge-cover object `𝓜₁ ⟶ M₁`** (iteration 4, T2b).  Va3 6.2.3 takes its
  component `𝒞_p` in the all-level object, which has the extension property; the finite level is
  reached as a quotient.  Its existence follows from the base's all-level object by relative
  normalization (`TransferCoverFromBase.coverModel_hasAllLevelCoverWithEP_of_baseModel`). -/
  coverAllLevel : ICMGeometry.AllLevelCoverWithEP
    (B.genericShimuraVariety hodgeCover.coverGroup
      hodgeCover.coverFiniteAdelicLevel hodgeCover.coverDatum
      (S.reflexField hodgeCover.adjointDatum) basePrime).testClass
    coverModel.structureMorphism
  /-- `𝓜₁` is a healthy regular test scheme (regular formally smooth, [Va3, 6.2.3]). -/
  coverAllLevel_healthy :
    (B.genericShimuraVariety hodgeCover.coverGroup
      hodgeCover.coverFiniteAdelicLevel hodgeCover.coverDatum
      (S.reflexField hodgeCover.adjointDatum) basePrime).testClass.IsHealthyRegular
      coverAllLevel.structureMorphism
  /-- `𝓜₁ ⟶ M₁` is integral (a limit of finite étale covers). -/
  coverAllLevel_integral : IsIntegralHom coverAllLevel.proj

namespace CorrectedPreabelianTransferData

variable {B : ModelGeometryBoundary.{v} S}

/-- **`M` is the finite level of an integral canonical model** (the corrected predicate). -/
theorem baseModel_isFiniteLevelOfICM (D : CorrectedPreabelianTransferData p hp S Lb B) :
    B.IsFiniteLevelOfICM D.hodgeCover.adjointGroup
      D.hodgeCover.adjointFiniteAdelicLevel D.hodgeCover.adjointDatum
      (S.reflexField D.hodgeCover.adjointDatum) D.basePrime D.baseModel :=
  ⟨⟨D.baseGenericIso, D.baseModel_isSmoothIntegralModel⟩, D.baseModel_allLevelEP⟩

/-- **`M₁` is a finite-level model.** -/
theorem coverModel_isFiniteLevelModel (D : CorrectedPreabelianTransferData p hp S Lb B) :
    B.IsFiniteLevelModel D.hodgeCover.coverGroup
      D.hodgeCover.coverFiniteAdelicLevel D.hodgeCover.coverDatum
      (S.reflexField D.hodgeCover.adjointDatum) D.basePrime D.coverModel :=
  ⟨D.coverGenericIso, D.coverModel_isSmoothIntegralModel⟩

/-- The derived subgroup of the actual adjoint base group is its whole
represented group.  It is constructed internally rather than selected by a
caller. -/
noncomputable abbrev baseDerived
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.hodgeCover.adjointGroup.ClosedSubgroup :=
  AffineGroupHopf.ClosedSubgroup.whole D.hodgeCover.adjointGroup

/-- The target derived group is the scheme-theoretic image of the actual
cover-derived closed immersion. -/
noncomputable def targetDerived (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.targetGroup.ClosedSubgroup :=
  DerivedImageData.image D.coverDerivedEmbedding
    D.coverDerivedEmbedding_isClosedImmersion

/-- The target-to-base restriction lands in the internally constructed whole
adjoint derived subgroup. -/
theorem targetToBase_mapsDerived
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    ∀ a ∈ D.baseDerived.ideal.toIdeal,
      (AffineGroupHopf.Hom.comp D.targetToBase D.targetDerived.inclusion) a = 0 := by
  intro a ha
  change a = 0 at ha
  rw [ha, map_zero]

/-- The actual composite from the cover derived group through the target to
the adjoint group, factored through the internally fixed whole adjoint derived
subgroup.  This precedes the scheme-theoretic-image presentation of the target
derived group. -/
noncomputable def coverDerivedToBase
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    AffineGroupHopf.Hom D.hodgeCover.coverDerived.toAffineGroup
      D.baseDerived.toAffineGroup :=
  D.baseDerived.factorMap
    (AffineGroupHopf.Hom.comp D.targetToBase D.coverDerivedEmbedding)
    (by
      intro a ha
      change a = 0 at ha
      rw [ha, map_zero])

/-- The derived-group morphism is the canonical factorization of the actual
restriction of `targetToBase` through the actual base derived subgroup. -/
noncomputable def derivedIsogeny
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    AffineGroupHopf.Hom D.targetDerived.toAffineGroup
      D.baseDerived.toAffineGroup :=
  D.baseDerived.factorMap
    (AffineGroupHopf.Hom.comp D.targetToBase D.targetDerived.inclusion)
    D.targetToBase_mapsDerived

/-- The internally constructed derived morphism is induced by
`targetToBase`; its square with the two subgroup inclusions commutes. -/
theorem derivedIsogeny_commutes
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    AffineGroupHopf.Hom.comp D.targetToBase D.targetDerived.inclusion =
      AffineGroupHopf.Hom.comp D.baseDerived.inclusion D.derivedIsogeny := by
  exact (D.baseDerived.inclusion_comp_factorMap
    (AffineGroupHopf.Hom.comp D.targetToBase D.targetDerived.inclusion)
    D.targetToBase_mapsDerived).symm

/-- The Hopf first-isomorphism identification of the cover derived group with
the internally constructed target derived image. -/
noncomputable def coverDerivedIdentification
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    AffineGroupHopf.Hom D.hodgeCover.coverDerived.toAffineGroup
      D.targetDerived.toAffineGroup :=
  DerivedImageData.identification D.coverDerivedEmbedding
    D.coverDerivedEmbedding_isClosedImmersion

theorem coverDerivedIdentification_isIso
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.coverDerivedIdentification.IsIsomorphism :=
  DerivedImageData.identification_isIso D.coverDerivedEmbedding
    D.coverDerivedEmbedding_isClosedImmersion

theorem coverDerivedIdentification_commutes
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    AffineGroupHopf.Hom.comp D.targetDerived.inclusion
        D.coverDerivedIdentification =
      D.coverDerivedEmbedding :=
  DerivedImageData.identification_commutes D.coverDerivedEmbedding
    D.coverDerivedEmbedding_isClosedImmersion

/-- Restricting `targetToBase` to the constructed target-derived image and
then pulling back along the canonical cover-derived identification recovers
the semantically prior actual composite. -/
theorem derivedIsogeny_comp_coverDerivedIdentification
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    AffineGroupHopf.Hom.comp D.derivedIsogeny
        D.coverDerivedIdentification =
      D.coverDerivedToBase := by
  apply AffineGroupHopf.Hom.ext
  intro a
  obtain ⟨a, rfl⟩ := D.baseDerived.ideal.mkAlgHom_surjective a
  rfl

/-- The central-isogeny theorem on the later scheme-theoretic image is
derived from the actual cover-derived composite by transport across the Hopf
first-isomorphism.  It is no longer a field of the public carrier. -/
theorem derivedIsogeny_isCentralIsogeny
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.derivedIsogeny.IsCentralIsogeny := by
  apply AffineGroupHopf.Hom.IsCentralIsogeny.of_comp_isomorphism
    D.coverDerivedIdentification_isIso
  rw [D.derivedIsogeny_comp_coverDerivedIdentification]
  exact D.coverDerivedToBase_isCentralIsogeny

/-- The inverse of the internally constructed derived-group identification
is automatically a central isogeny: every represented-group isomorphism has
trivial finite flat central kernel and is fppf surjective. -/
theorem targetToCover_derived_isCentralIsogeny
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    AffineGroupHopf.Hom.IsCentralIsogeny
      D.coverDerivedIdentification_isIso.inv :=
  D.coverDerivedIdentification_isIso.inv_isIsomorphism.isCentralIsogeny

/-- On derived groups the finite comparison is exactly the inverse of the
internally constructed identification `G₁^der ≅ G₂^der`.  This is a theorem,
not caller data: compose the actual closed-immersion square with the canonical
inverse supplied by the Hopf first isomorphism theorem. -/
theorem targetToCover_derived_commutes
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    AffineGroupHopf.Hom.comp D.targetToCover D.targetDerived.inclusion =
      AffineGroupHopf.Hom.comp D.hodgeCover.coverDerived.inclusion
        D.coverDerivedIdentification_isIso.inv := by
  let e := D.coverDerivedIdentification
  let he := D.coverDerivedIdentification_isIso
  have hsquare : AffineGroupHopf.Hom.comp
      (AffineGroupHopf.Hom.comp D.targetToCover D.targetDerived.inclusion) e =
      D.hodgeCover.coverDerived.inclusion := by
    rw [AffineGroupHopf.Hom.comp_assoc]
    have heq : AffineGroupHopf.Hom.comp D.targetDerived.inclusion e =
        D.coverDerivedEmbedding := by
      simpa [e] using D.coverDerivedIdentification_commutes
    rw [heq, D.targetToCover_coverDerivedEmbedding_commutes]
  have hcancel := congrArg (fun f => AffineGroupHopf.Hom.comp f he.inv) hsquare
  dsimp only [e, he] at hcancel
  simpa only [AffineGroupHopf.Hom.comp_assoc,
    D.coverDerivedIdentification_isIso.inv_comp,
    AffineGroupHopf.Hom.id_comp] using hcancel

/-- **`p ≥ 5`**, inherited from the Job B carrier (Vasiu §6.4.2; GST §8.2.4
concludes for characteristic at least `5`). -/
theorem five_le_p (D : CorrectedPreabelianTransferData p hp S Lb B) : 5 ≤ p :=
  D.hodgeCover.five_le_p

/-- **The target reflex prime `v₂` is constructed internally.**  It is the
prime supplied by lying-over for the actual finite integral extension of rings
of integers induced by `E(G,X) ⊆ E(G₂,X₂)`. -/
noncomputable def targetPrime
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    ReflexPrimeDatum (S.reflexField D.targetDatum) :=
  D.basePrime.lift D.baseReflexField_le

/-- The internally constructed target prime lies over the carried base prime. -/
theorem targetPrime_liesOver
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.basePrime.LiesOver D.baseReflexField_le D.targetPrime :=
  D.basePrime.lift_liesOver D.baseReflexField_le

/-- **`E(G₁,X₁) = E(G,X)` is derived.**  Vasiu 6.5.1.1(c) identifies
the cover reflex field with the compositum of the adjoint and toric reflex
fields; the transfer input now supplies only that the toric factor lies in the
adjoint field. -/
theorem coverReflexField_eq (D : CorrectedPreabelianTransferData p hp S Lb B) :
    S.reflexField D.hodgeCover.coverDatum =
      S.reflexField D.hodgeCover.adjointDatum := by
  exact coverReflexField_eq_of_toric_le D.hodgeCover D.toricReflexField_le_adjoint

/-- **`E(G₂,X₂) ⊇ E(G₁,X₁)`**, *proved* from the actual equality
`E(G₁,X₁) = E(G,X)` and the actual inclusion `E(G,X) ≤ E(G₂,X₂)`.  This is the
exact chain `E(G₂,X₂) ⊇ E(G₁,X₁) = E(G,X)` that GST §8.2.4 invokes; in the old
carrier it was two unrelated bare `Prop`s. -/
theorem coverReflexField_le_target (D : CorrectedPreabelianTransferData p hp S Lb B) :
    (S.reflexField D.hodgeCover.coverDatum).field ≤ (S.reflexField D.targetDatum).field := by
  rw [D.coverReflexField_eq]
  exact D.baseReflexField_le

/-- The prime of the auxiliary cover quadruple, transported across the actual
source equality `E(G₁,X₁) = E(G,X)`. -/
noncomputable def coverPrime (D : CorrectedPreabelianTransferData p hp S Lb B) :
    ReflexPrimeDatum (S.reflexField D.hodgeCover.coverDatum) :=
  D.coverReflexField_eq.symm ▸ D.basePrime

/-- The represented group, finite-adelic level, datum, and transported prime
for the cover, assembled at their exact dependent indices.  This is the
canonical-model index consumed by the Gate 3D boundary migration. -/
noncomputable def coverCanonicalModelIndex
    (D : CorrectedPreabelianTransferData p hp S Lb B) : CanonicalModelIndex S where
  group := D.hodgeCover.coverGroup
  level := D.hodgeCover.coverFiniteAdelicLevel
  datum := D.hodgeCover.coverDatum
  reflexPrime := D.coverPrime

/-- The transported cover prime lies below `v₂` for the actual inclusion
`E(G₁,X₁) ⊆ E(G₂,X₂)`. -/
theorem coverPrime_liesOver_targetPrime
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.coverPrime.LiesOver D.coverReflexField_le_target D.targetPrime := by
  exact ReflexPrimeDatum.liesOver_transport_source D.coverReflexField_eq
    D.baseReflexField_le D.basePrime D.targetPrime D.targetPrime_liesOver

/-- **The actual finite comparison map used by Va3 Lemma 6.2.3.**

This bundles the whole-group morphism, datum map, compatible finite-adelic
levels, inverse derived-group identification, reflex-field inclusion, and
prime lying-over relation into Va3 §2.4's finite quadruple.  It contains no
generic component, descent datum, open component, EP transfer, or ICM
conclusion. -/
noncomputable def targetToCoverFiniteMap
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    FiniteShimuraQuadrupleMap S
      D.targetGroup D.hodgeCover.coverGroup
      D.targetDatum D.hodgeCover.coverDatum
      D.targetFiniteAdelicLevel
      D.hodgeCover.coverFiniteAdelicLevel
      D.targetPrime D.coverPrime where
  tripleMap :=
    { sourceIsShimuraPair := D.targetIsShimuraPair
      targetIsShimuraPair := D.hodgeCover.coverIsShimuraPair
      pairMap :=
        { hom := D.targetToCover
          mapsDatum := D.targetToCover_mapsDatum }
      sourceDerived := D.targetDerived
      targetDerived := D.hodgeCover.coverDerived
      derivedMap := D.coverDerivedIdentification_isIso.inv
      derivedMap_commutes := D.targetToCover_derived_commutes
      derivedMap_isCentralIsogeny := D.targetToCover_derived_isCentralIsogeny
      levelCompatibility := D.targetToCoverFiniteAdelicLevelCompatibility }
  targetReflexField_le_source := D.coverReflexField_le_target
  sourcePrime_liesOver_target := D.coverPrime_liesOver_targetPrime

/-- **GST §8.2.4's map `(G₂,X₂,H₂p,v₂) → (G,X,H_p,v)` bundled as an
actual finite map of Shimura quadruples.**  Finiteness is not an extra field:
it is exactly the carried isogeny on the actual derived groups, now related to
the underlying group morphism by the commutative derived square. -/
noncomputable def targetToBaseFiniteMap
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    FiniteShimuraQuadrupleMap S
      D.targetGroup D.hodgeCover.adjointGroup
      D.targetDatum D.hodgeCover.adjointDatum
      D.targetFiniteAdelicLevel
      D.hodgeCover.adjointFiniteAdelicLevel
      D.targetPrime D.basePrime where
  tripleMap :=
    { sourceIsShimuraPair := D.targetIsShimuraPair
      targetIsShimuraPair := D.hodgeCover.adjointIsShimuraPair
      pairMap :=
        { hom := D.targetToBase
          mapsDatum := D.targetToBase_mapsDatum }
      sourceDerived := D.targetDerived
      targetDerived := D.baseDerived
      derivedMap := D.derivedIsogeny
      derivedMap_commutes := D.derivedIsogeny_commutes
      derivedMap_isCentralIsogeny := D.derivedIsogeny_isCentralIsogeny
      levelCompatibility := D.targetToBaseFiniteAdelicLevelCompatibility }
  targetReflexField_le_source := D.baseReflexField_le
  sourcePrime_liesOver_target := D.targetPrime_liesOver

/-- **The actual local homomorphism `O_(v) → O_(v₂)`** attached to the actual
divisibility `v₂ ∣ v`. -/
noncomputable def localizationHom (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.basePrime.localRing →+* D.targetPrime.localRing :=
  ReflexPrimeDatum.localizationHom D.targetPrime_liesOver

/-- The arithmetic base extension `O_(v) → O_(v₂)` in GST §8.2.4 is
injective.  It is obtained by localizing the injective inclusion of the two
rings of integers at primes lying above one another. -/
theorem localizationHom_injective
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Function.Injective D.localizationHom :=
  ReflexPrimeDatum.localizationHom_injective D.targetPrime_liesOver

/-- The algebra structure on `O_(v₂)` induced by the actual localized reflex
field inclusion `O_(v) → O_(v₂)`. -/
noncomputable def localizationAlgebra
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Algebra D.basePrime.localRing D.targetPrime.localRing :=
  D.localizationHom.toAlgebra

/-- **The reflex-prime local extension is flat.**  The localized map is
injective, hence `O_(v₂)` is torsion-free over the DVR `O_(v)`.  A localization
of a ring of integers at a prime is a Dedekind domain, and torsion-free modules
over a Dedekind domain are flat. -/
theorem localizationAlgebra_flat
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    letI := D.localizationAlgebra
    Module.Flat D.basePrime.localRing D.targetPrime.localRing := by
  letI := D.localizationAlgebra
  letI : Module.IsTorsionFree D.basePrime.localRing D.targetPrime.localRing :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (by
      simpa [localizationAlgebra] using D.localizationHom_injective)
  apply (IsDedekindDomain.flat_iff_torsion_eq_bot).2
  rw [← Submodule.isTorsionFree_iff_torsion_eq_bot]
  infer_instance

/-- The map of local rings induced by a prime lying over another prime is a
local homomorphism. -/
theorem localizationHom_isLocalHom
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    IsLocalHom D.localizationHom := by
  unfold localizationHom ReflexPrimeDatum.localizationHom
  infer_instance

/-- **The reflex-prime extension is faithfully flat.**  Flatness was proved
from torsion-freeness over the source DVR; faithfulness follows because the
actual map is local between local rings. -/
theorem localizationHom_faithfullyFlat
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.localizationHom.FaithfullyFlat := by
  letI := D.localizationAlgebra
  letI : Module.Flat D.basePrime.localRing D.targetPrime.localRing :=
    D.localizationAlgebra_flat
  letI : IsLocalHom (algebraMap D.basePrime.localRing
      D.targetPrime.localRing) := by
    simpa [localizationAlgebra] using D.localizationHom_isLocalHom
  simpa [RingHom.FaithfullyFlat, localizationAlgebra] using
    (Module.FaithfullyFlat.of_flat_of_isLocalHom
      (A := D.basePrime.localRing) (B := D.targetPrime.localRing))

/-- The induced map between the actual fraction fields used as the generic
bases of the source and target local rings. -/
noncomputable def genericLocalizationHom
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    FractionRing D.basePrime.localRing →+* FractionRing D.targetPrime.localRing :=
  ReflexPrimeDatum.fractionRingHom D.targetPrime_liesOver

/-- The actual morphism of generic arithmetic bases
`Spec Frac(O_(v₂)) → Spec Frac(O_(v))`. -/
noncomputable def genericBaseMap
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    ICMGeometry.genericBase D.targetPrime.localRing ⟶
      ICMGeometry.genericBase D.basePrime.localRing :=
  Spec.map (CommRingCat.ofHom D.genericLocalizationHom)

/-- The base map carried by the source-shaped finite quadruple map is exactly
the reflex-prime generic base map already constructed arithmetically. -/
theorem targetToBaseFiniteMap_genericBaseMap
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.targetToBaseFiniteMap.genericBaseMap = D.genericBaseMap := rfl

/-- The integral and generic arithmetic maps form the actual commutative
square of bases required to compare generic fibres after passage from `v` to
`v₂`. -/
theorem genericBaseMap_compat
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    ICMGeometry.genericInclusion D.targetPrime.localRing ≫
        Spec.map (CommRingCat.ofHom D.localizationHom) =
      D.genericBaseMap ≫ ICMGeometry.genericInclusion D.basePrime.localRing := by
  rw [ICMGeometry.genericInclusion, ICMGeometry.genericInclusion,
    genericBaseMap, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext x
  simpa [CommRingCat.hom_comp, CommRingCat.hom_ofHom,
    instAlgebraAtPrimeFractionRing] using
    (ReflexPrimeDatum.fractionRingHom_algebraMap
      D.targetPrime_liesOver x).symm

/-- The reflex-prime extension as the existing base-change package: both its
integral and generic scheme morphisms are constructed from the actual field
inclusion and prime lying-over relation, and their square commutes. -/
noncomputable def arithmeticBaseMap
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    ICMBaseChange.ArithmeticBaseMap D.basePrime.localRing
      D.targetPrime.localRing where
  baseMap := Spec.map (CommRingCat.ofHom D.localizationHom)
  genericMap := D.genericBaseMap
  compat := D.genericBaseMap_compat

/-- **The arithmetic generic-fibre square is cartesian.**  Thus
`Frac(O_(v₂))` is the base change of `Frac(O_(v))` along
`O_(v) → O_(v₂)`, which is the precise base hypothesis required by the
extension-property transfer theorem. -/
theorem arithmeticBaseMap_cartesian
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    ICMBaseChange.IsCartesian D.arithmeticBaseMap := by
  unfold ICMBaseChange.IsCartesian arithmeticBaseMap genericBaseMap
    ICMGeometry.genericInclusion
  exact (AlgebraicGeometry.isPullback_SpecMap_of_isPushout _ _ _ _
    (ReflexPrimeDatum.fractionRing_isPushout
      D.targetPrime_liesOver))

/-- On spectra, the actual arithmetic base morphism
`Spec O_(v₂) → Spec O_(v)` is flat. -/
theorem arithmeticBaseMap_flat
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Flat D.arithmeticBaseMap.baseMap := by
  letI := D.localizationAlgebra
  letI : Module.Flat D.basePrime.localRing D.targetPrime.localRing :=
    D.localizationAlgebra_flat
  change Flat (Spec.map (CommRingCat.ofHom D.localizationHom))
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  exact D.localizationAlgebra_flat

/-- The arithmetic base morphism is surjective as well as flat: it is the
scheme morphism associated with the faithfully flat local extension
`O_(v) → O_(v₂)`. -/
theorem arithmeticBaseMap_surjective
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Surjective D.arithmeticBaseMap.baseMap := by
  change Surjective (Spec.map (CommRingCat.ofHom D.localizationHom))
  exact (flat_and_surjective_SpecMap_iff
    (CommRingCat.ofHom D.localizationHom)).mpr
      D.localizationHom_faithfullyFlat |>.2

/-- The actual reflex-prime base morphism is affine.  Together with the
flatness and surjectivity proved above, this makes it the affine fpqc cover
used in the component-descent part of Va3 Lemma 6.2.3. -/
theorem arithmeticBaseMap_isAffineHom
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    IsAffineHom D.arithmeticBaseMap.baseMap := by
  change IsAffineHom (Spec.map (CommRingCat.ofHom D.localizationHom))
  infer_instance

/-- The reflex-prime base morphism is quasi-compact, hence is an fpqc cover in
the usual flat-surjective-quasi-compact sense. -/
theorem arithmeticBaseMap_quasiCompact
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    QuasiCompact D.arithmeticBaseMap.baseMap := by
  letI : IsAffineHom D.arithmeticBaseMap.baseMap :=
    D.arithmeticBaseMap_isAffineHom
  infer_instance

/-- **Effective fpqc descent of morphisms along the actual reflex-prime
extension.**  For every target scheme, a morphism over `O_(v₂)` with the
usual equality on the double overlap descends uniquely to `O_(v)`.  This is
the general-target descent theorem instantiated on the exact arithmetic map
used by the Target-M production model. -/
theorem arithmeticBaseMap_descendsMorphisms
    (D : CorrectedPreabelianTransferData p hp S Lb B) (Z : Scheme.{0}) :
    FpqcDescent.DescendsMorphismsAlong D.arithmeticBaseMap.baseMap Z := by
  letI : IsAffineHom D.arithmeticBaseMap.baseMap :=
    D.arithmeticBaseMap_isAffineHom
  letI : Flat D.arithmeticBaseMap.baseMap := D.arithmeticBaseMap_flat
  letI : Surjective D.arithmeticBaseMap.baseMap :=
    D.arithmeticBaseMap_surjective
  exact FpqcDescent.descendsMorphismsAlong_of_isAffineHom_of_general_target
    D.arithmeticBaseMap.baseMap

/-- **`M_{O_(v₂)}`**: the actual base change of the actual model `M` along the
actual local homomorphism, as an actual fibre product of schemes. -/
noncomputable def baseModelOverTargetPrime
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    IntegralModelScheme D.targetPrime.localRing :=
  D.baseModel.baseChange D.localizationHom

/-- **`M₁,O_(v₂)`**, the actual base change of the Hodge-cover normalization
model along `O_(v) → O_(v₂)`. -/
noncomputable def coverModelOverTargetPrime
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    IntegralModelScheme D.targetPrime.localRing :=
  D.coverModel.baseChange D.localizationHom

/-- The actual base change of `M₁ → M` to the target reflex prime.  Both its
source and target are the fibre products constructed above. -/
noncomputable def coverNormalizationOverTargetPrime
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.coverModelOverTargetPrime.carrier ⟶ D.baseModelOverTargetPrime.carrier :=
  Limits.pullback.lift
    (Limits.pullback.fst D.coverModel.structureMorphism
      (Spec.map (CommRingCat.ofHom D.localizationHom)) ≫ D.coverNormalization)
    (Limits.pullback.snd D.coverModel.structureMorphism
      (Spec.map (CommRingCat.ofHom D.localizationHom)))
    (by rw [Category.assoc, D.coverNormalization_over, Limits.pullback.condition])

/-- The selected target generic Shimura variety over `Frac(O_(v₂))`. -/
noncomputable abbrev targetGenericShimuraVariety
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    GenericShimuraVariety (S.reflexField D.targetDatum) D.targetPrime :=
  B.genericShimuraVariety D.targetGroup D.targetFiniteAdelicLevel
    D.targetDatum (S.reflexField D.targetDatum) D.targetPrime

/-- The selected Hodge-cover generic Shimura variety whose integral canonical
model is `D.coverModel`.  Naming it keeps the two base-change legs in the
strict-henselian comparison visibly attached to their actual Shimura
objects. -/
noncomputable abbrev coverGenericShimuraVariety
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    GenericShimuraVariety
      (S.reflexField D.hodgeCover.adjointDatum) D.basePrime :=
  B.genericShimuraVariety D.hodgeCover.coverGroup
    D.hodgeCover.coverFiniteAdelicLevel
    D.hodgeCover.coverDatum
    (S.reflexField D.hodgeCover.adjointDatum) D.basePrime

/-- The same auxiliary Hodge-cover Shimura variety indexed by its own reflex
field and transported prime.  This is the codomain used by the actual Va3
finite comparison `G₂ → G₁`; the equality with the base reflex field is
kept visible rather than erased from the finite quadruple. -/
noncomputable abbrev coverGenericShimuraVarietyAtCoverPrime
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    GenericShimuraVariety
      (S.reflexField D.hodgeCover.coverDatum) D.coverPrime :=
  B.genericShimuraVariety D.hodgeCover.coverGroup
    D.hodgeCover.coverFiniteAdelicLevel
    D.hodgeCover.coverDatum
    (S.reflexField D.hodgeCover.coverDatum) D.coverPrime

/-- The selected base generic Shimura variety whose integral canonical model
is `D.baseModel`. -/
noncomputable abbrev baseGenericShimuraVariety
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    GenericShimuraVariety
      (S.reflexField D.hodgeCover.adjointDatum) D.basePrime :=
  B.genericShimuraVariety D.hodgeCover.adjointGroup
    D.hodgeCover.adjointFiniteAdelicLevel
    D.hodgeCover.adjointDatum
    (S.reflexField D.hodgeCover.adjointDatum) D.basePrime

/-- The source functoriality statement for `(G₂,X₂) → (G,X)`, expressed over
the already constructed reflex-prime generic-base map. -/
abbrev TargetGenericFunctoriality
    (D : CorrectedPreabelianTransferData p hp S Lb B) :=
  GenericShimuraBaseChangeMap D.baseGenericShimuraVariety
    D.targetGenericShimuraVariety D.genericBaseMap

/-- **The actual GST generic Shimura morphism, constructed from the finite
quadruple map.**  The only deliberately external theorem used is the
actual-object-indexed canonical Shimura functoriality/pro-finiteness theorem
in `ModelGeometryBoundary`, cited there to [De2, Cor. 5.4] and Va3 §2.4.
Integrality is part of that precise pro-finite consequence; QC and QS are
derived above. -/
noncomputable def targetGenericFunctoriality
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.TargetGenericFunctoriality := by
  change GenericShimuraBaseChangeMap
    (B.genericShimuraVariety D.hodgeCover.adjointGroup
      D.hodgeCover.adjointFiniteAdelicLevel
      D.hodgeCover.adjointDatum
      (S.reflexField D.hodgeCover.adjointDatum) D.basePrime)
    (B.genericShimuraVariety D.targetGroup
      D.targetFiniteAdelicLevel D.targetDatum
      (S.reflexField D.targetDatum) D.targetPrime)
    D.genericBaseMap
  rw [← D.targetToBaseFiniteMap_genericBaseMap]
  exact B.finiteMapFunctoriality D.targetToBaseFiniteMap

/-- The generic functoriality statement for the actual finite comparison
`(G₂,X₂,H₂,v₂) → (G₁,X₁,H₁,v₁)` used in Va3 Lemma 6.2.3. -/
abbrev TargetToCoverGenericFunctoriality
    (D : CorrectedPreabelianTransferData p hp S Lb B) :=
  GenericShimuraBaseChangeMap D.coverGenericShimuraVarietyAtCoverPrime
    D.targetGenericShimuraVariety D.targetToCoverFiniteMap.genericBaseMap

/-- **The actual generic Shimura morphism used for Va3's component
comparison.**  It is constructed from `targetToCoverFiniteMap` by the same
narrow [De2, Cor. 5.4] / Va3 §2.4 functoriality boundary. -/
noncomputable def targetToCoverGenericFunctoriality
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.TargetToCoverGenericFunctoriality :=
  B.finiteMapFunctoriality D.targetToCoverFiniteMap

/-- The actual target generic morphism into `M_{O_(v₂)}` constructed from
generic Shimura functoriality and the generic-fibre clause of the base
integral canonical model.  The intermediate isomorphism is the canonical
base change of the already-proved identification `M_K ≅ Sh(G,X)`. -/
noncomputable def targetGenericToBaseChange
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (F : D.TargetGenericFunctoriality) :
    GenericToModelMap D.targetGenericShimuraVariety.carrier
      D.baseModelOverTargetPrime.carrier := by
  let e := D.baseGenericIso
  let he := D.baseModel_isSmoothIntegralModel
  let e₂ := ICMBaseChange.baseChangeGenericIso D.arithmeticBaseMap e
    he.genericIso_over
  letI : QuasiCompact (ICMGeometry.genericInclusion D.targetPrime.localRing) :=
    genericInclusion_quasiCompact D.targetPrime.localRing
  letI : QuasiSeparated (ICMGeometry.genericInclusion D.targetPrime.localRing) :=
    genericInclusion_quasiSeparated D.targetPrime.localRing
  letI : QuasiCompact
      (ICMGeometry.genericFibreProj D.baseModelOverTargetPrime.structureMorphism) := by
    change QuasiCompact (Limits.pullback.fst _
      (ICMGeometry.genericInclusion D.targetPrime.localRing))
    infer_instance
  letI : QuasiSeparated
      (ICMGeometry.genericFibreProj D.baseModelOverTargetPrime.structureMorphism) := by
    change QuasiSeparated (Limits.pullback.fst _
      (ICMGeometry.genericInclusion D.targetPrime.localRing))
    infer_instance
  letI : QuasiCompact (F.hom ≫ e₂.inv) := by infer_instance
  letI : QuasiSeparated (F.hom ≫ e₂.inv) := by infer_instance
  exact
    { hom := F.hom ≫ e₂.inv ≫
        ICMGeometry.genericFibreProj D.baseModelOverTargetPrime.structureMorphism
      quasiCompact := by infer_instance
      quasiSeparated := by infer_instance }

/-- The constructed generic-to-model morphism lies over the ordinary generic
inclusion `Spec Frac(O_(v₂)) → Spec O_(v₂)`.  Thus it is the actual morphism in
which GST normalizes `M_{O_(v₂)}`, rather than merely an unrelated QC/QS map
between the underlying schemes. -/
theorem targetGenericToBaseChange_over
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (F : D.TargetGenericFunctoriality) :
    (D.targetGenericToBaseChange F).hom ≫
        D.baseModelOverTargetPrime.structureMorphism =
      D.targetGenericShimuraVariety.structureMorphism ≫
        ICMGeometry.genericInclusion D.targetPrime.localRing := by
  let e := D.baseGenericIso
  let he := D.baseModel_isSmoothIntegralModel
  let e₂ := ICMBaseChange.baseChangeGenericIso D.arithmeticBaseMap e
    he.genericIso_over
  have he₂inv : e₂.inv ≫
      ICMGeometry.genericFibreStruct D.baseModelOverTargetPrime.structureMorphism =
      Limits.pullback.snd D.baseGenericShimuraVariety.structureMorphism
        D.genericBaseMap := by
    change e₂.inv ≫ ICMGeometry.genericFibreStruct
        (ICMBaseChange.baseChangeStruct D.arithmeticBaseMap
          D.baseModel.structureMorphism) =
      Limits.pullback.snd D.baseGenericShimuraVariety.structureMorphism
        D.arithmeticBaseMap.genericMap
    rw [← ICMBaseChange.baseChangeGenericIso_over D.arithmeticBaseMap e
      he.genericIso_over]
    simp [e₂]
  change (F.hom ≫ e₂.inv ≫
      ICMGeometry.genericFibreProj D.baseModelOverTargetPrime.structureMorphism) ≫ _ = _
  calc
    _ = (F.hom ≫ e₂.inv) ≫
        (ICMGeometry.genericFibreProj
            D.baseModelOverTargetPrime.structureMorphism ≫
          D.baseModelOverTargetPrime.structureMorphism) := by simp
    _ = (F.hom ≫ e₂.inv) ≫
        (ICMGeometry.genericFibreStruct
            D.baseModelOverTargetPrime.structureMorphism ≫
          ICMGeometry.genericInclusion D.targetPrime.localRing) := by
      rw [ICMGeometry.genericFibre_condition]
    _ = F.hom ≫ (e₂.inv ≫
        ICMGeometry.genericFibreStruct
          D.baseModelOverTargetPrime.structureMorphism) ≫
        ICMGeometry.genericInclusion D.targetPrime.localRing := by simp
    _ = _ := by rw [he₂inv, ← Category.assoc, F.commutes]

/-- **`M` is actually smooth over `Spec O_(v)`**, *derived* from the fact that
it is an integral canonical model.  In the old carrier `IsSourceSmooth` was an
independent caller-chosen predicate. -/
theorem baseModel_smooth (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Smooth D.baseModel.structureMorphism :=
  D.baseModel_isFiniteLevelOfICM.1.smooth

/-- **`M₁` is actually smooth over `Spec O_(v)`**, derived the same way. -/
theorem coverModel_smooth (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Smooth D.coverModel.structureMorphism :=
  D.coverModel_isFiniteLevelModel.smooth

/-- The Hodge-cover model is surjective over `Spec O_(v)`, as part of its
actual integral-canonical-model property. -/
theorem coverModel_surjective (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Surjective D.coverModel.structureMorphism :=
  D.coverModel_isFiniteLevelModel.surjective

/-- The base model is actually faithfully supported over `O_(v)`: its
structure morphism is surjective, as part of the concrete ICM definition. -/
theorem baseModel_surjective (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Surjective D.baseModel.structureMorphism :=
  D.baseModel_isFiniteLevelOfICM.1.surjective

/-- **The target-prime ambient model is smooth.**  GST's
`M_{O_(v₂)}` is the actual base change of the source integral canonical model
`M/O_(v)`.  Smoothness therefore follows from the source ICM and stability of
smooth morphisms under arbitrary base change; no ramification hypothesis on
`O_(v) → O_(v₂)` is needed for this conclusion. -/
theorem baseModelOverTargetPrime_smooth
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Smooth D.baseModelOverTargetPrime.structureMorphism := by
  letI : Smooth D.baseModel.structureMorphism := D.baseModel_smooth
  change Smooth (Limits.pullback.snd D.baseModel.structureMorphism
    (Spec.map (CommRingCat.ofHom D.localizationHom)))
  infer_instance

/-- The same target-prime base change remains surjective over
`Spec O_(v₂)`, because surjectivity is stable under arbitrary base change. -/
theorem baseModelOverTargetPrime_surjective
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Surjective D.baseModelOverTargetPrime.structureMorphism := by
  letI : Surjective D.baseModel.structureMorphism := D.baseModel_surjective
  change Surjective (Limits.pullback.snd D.baseModel.structureMorphism
    (Spec.map (CommRingCat.ofHom D.localizationHom)))
  infer_instance

/-- In particular the target-prime ambient model is flat over its local base,
the flatness used in the open-and-closed component analysis of Va3 6.2.3. -/
theorem baseModelOverTargetPrime_flat
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Flat D.baseModelOverTargetPrime.structureMorphism := by
  letI : Smooth D.baseModelOverTargetPrime.structureMorphism :=
    D.baseModelOverTargetPrime_smooth
  infer_instance

/-- The base-changed Hodge-cover model is likewise smooth over the target
local ring. -/
theorem coverModelOverTargetPrime_smooth
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Smooth D.coverModelOverTargetPrime.structureMorphism := by
  letI : Smooth D.coverModel.structureMorphism := D.coverModel_smooth
  change Smooth (Limits.pullback.snd D.coverModel.structureMorphism
    (Spec.map (CommRingCat.ofHom D.localizationHom)))
  infer_instance

/-- The base-changed Hodge-cover model remains surjective over the target
local base. -/
theorem coverModelOverTargetPrime_surjective
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Surjective D.coverModelOverTargetPrime.structureMorphism := by
  letI : Surjective D.coverModel.structureMorphism := D.coverModel_surjective
  change Surjective (Limits.pullback.snd D.coverModel.structureMorphism
    (Spec.map (CommRingCat.ofHom D.localizationHom)))
  infer_instance

/-- **The old single-object extension property of `M` at its finite level** (audit item 2a).
It is no longer part of the transfer data (iteration 4); the theorems that still use it take it
as an explicit hypothesis, so each remaining use is visible.  It fails for real non-compact
data. -/
def BaseFiniteLevelEP (D : CorrectedPreabelianTransferData p hp S Lb B) : Prop :=
  ICMGeometry.HasExtensionProperty
    (B.genericShimuraVariety D.hodgeCover.adjointGroup
      D.hodgeCover.adjointFiniteAdelicLevel D.hodgeCover.adjointDatum
      (S.reflexField D.hodgeCover.adjointDatum) D.basePrime).testClass
    D.baseModel.structureMorphism

/-- The old single-object extension property of `M₁` at its finite level (audit item 2b);
explicit hypothesis, as `BaseFiniteLevelEP`. -/
def CoverFiniteLevelEP (D : CorrectedPreabelianTransferData p hp S Lb B) : Prop :=
  ICMGeometry.HasExtensionProperty
    (B.genericShimuraVariety D.hodgeCover.coverGroup
      D.hodgeCover.coverFiniteAdelicLevel D.hodgeCover.coverDatum
      (S.reflexField D.hodgeCover.adjointDatum) D.basePrime).testClass
    D.coverModel.structureMorphism

/-- The base model has the old finite-level extension property, *given* `BaseFiniteLevelEP`. -/
theorem baseModel_extensionProperty (D : CorrectedPreabelianTransferData p hp S Lb B)
    (hEP : D.BaseFiniteLevelEP) :
    ICMGeometry.HasExtensionProperty
      (B.genericShimuraVariety D.hodgeCover.adjointGroup
        D.hodgeCover.adjointFiniteAdelicLevel D.hodgeCover.adjointDatum
        (S.reflexField D.hodgeCover.adjointDatum) D.basePrime).testClass
      D.baseModel.structureMorphism :=
  hEP

/-- The old single-object ICM property of `M`, from the corrected field and
`BaseFiniteLevelEP`. -/
theorem baseModel_isICM_of (D : CorrectedPreabelianTransferData p hp S Lb B)
    (hEP : D.BaseFiniteLevelEP) :
    B.IsIntegralCanonicalModel D.hodgeCover.adjointGroup
      D.hodgeCover.adjointFiniteAdelicLevel D.hodgeCover.adjointDatum
      (S.reflexField D.hodgeCover.adjointDatum) D.basePrime D.baseModel :=
  D.baseModel_isFiniteLevelOfICM.1.toIsIntegralCanonicalModel hEP

/-- The old single-object ICM property of `M₁`, from the corrected field and
`CoverFiniteLevelEP`. -/
theorem coverModel_isICM_of (D : CorrectedPreabelianTransferData p hp S Lb B)
    (hEP : D.CoverFiniteLevelEP) :
    B.IsIntegralCanonicalModel D.hodgeCover.coverGroup
      D.hodgeCover.coverFiniteAdelicLevel D.hodgeCover.coverDatum
      (S.reflexField D.hodgeCover.adjointDatum) D.basePrime D.coverModel :=
  D.coverModel_isFiniteLevelModel.toIsIntegralCanonicalModel hEP

/-- The target-prime ambient model has the extension property for the target
Shimura test class as soon as the single source clause actually used in the
ascent argument is supplied: a healthy-regular target test scheme remains
healthy-regular after restriction along `Spec O_(v₂) → Spec O_(v)`.

Cartesianness of the generic square and the source extension property are now
proved internally; neither ascent nor double-ascent stability is needed for
this direction. -/
theorem baseModelOverTargetPrime_extensionProperty
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (hrestrict : ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme D.targetPrime.localRing),
      D.targetGenericShimuraVariety.testClass.IsHealthyRegular fY →
        D.baseGenericShimuraVariety.testClass.IsHealthyRegular
          (fY ≫ D.arithmeticBaseMap.baseMap))
    (hEP : D.BaseFiniteLevelEP) :
    ICMGeometry.HasExtensionProperty
      D.targetGenericShimuraVariety.testClass
      D.baseModelOverTargetPrime.structureMorphism := by
  change ICMGeometry.HasExtensionProperty
    D.targetGenericShimuraVariety.testClass
    (ICMBaseChange.baseChangeStruct D.arithmeticBaseMap
      D.baseModel.structureMorphism)
  exact ICMBaseChange.hasExtensionProperty_baseChange_of_restrict
    D.arithmeticBaseMap D.arithmeticBaseMap_cartesian hrestrict
    (D.baseModel_extensionProperty hEP)

/-- The Hodge-cover model has the old finite-level extension property, *given*
`CoverFiniteLevelEP`. -/
theorem coverModel_extensionProperty (D : CorrectedPreabelianTransferData p hp S Lb B)
    (hEP : D.CoverFiniteLevelEP) :
    ICMGeometry.HasExtensionProperty
      (B.genericShimuraVariety D.hodgeCover.coverGroup
        D.hodgeCover.coverFiniteAdelicLevel D.hodgeCover.coverDatum
        (S.reflexField D.hodgeCover.adjointDatum) D.basePrime).testClass
      D.coverModel.structureMorphism :=
  hEP

/-- The source normalization morphism is actually integral, because it is
identified with the constructed relative normalization. -/
theorem coverNormalization_isIntegralHom
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    IsIntegralHom D.coverNormalization :=
  D.coverNormalization_isNormalization.isIntegralHom

/-- The source normalization is actually a cover of the base model: its
concrete pro-étale realization supplies surjectivity. -/
theorem coverNormalization_surjective
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Surjective D.coverNormalization :=
  D.coverModel_proEtale.surjective

/-- The displayed target-prime normalization morphism is genuinely the
pullback of `M₁ → M` along the projection
`M_{O_(v₂)} → M`.  This records the source's base-change square on the actual
schemes rather than as a compatibility proposition. -/
theorem coverNormalizationOverTargetPrime_isPullback
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    IsPullback
      (Limits.pullback.fst D.coverModel.structureMorphism
        (Spec.map (CommRingCat.ofHom D.localizationHom)))
      D.coverNormalizationOverTargetPrime
      D.coverNormalization
      (Limits.pullback.fst D.baseModel.structureMorphism
        (Spec.map (CommRingCat.ofHom D.localizationHom))) := by
  let g := Spec.map (CommRingCat.ofHom D.localizationHom)
  refine IsPullback.of_bot ?_
    (by simp only [coverNormalizationOverTargetPrime, Limits.pullback.lift_fst])
    (IsPullback.of_hasPullback D.baseModel.structureMorphism g)
  rw [D.coverNormalization_over]
  convert IsPullback.of_hasPullback D.coverModel.structureMorphism g using 1
  change D.coverNormalizationOverTargetPrime ≫
      Limits.pullback.snd D.baseModel.structureMorphism
        (Spec.map (CommRingCat.ofHom D.localizationHom)) =
    Limits.pullback.snd D.coverModel.structureMorphism
      (Spec.map (CommRingCat.ofHom D.localizationHom))
  simp only [coverNormalizationOverTargetPrime, Limits.pullback.lift_snd]

/-- **The Hodge-cover normalization remains pro-étale after passage to the
target reflex prime.**  This is the actual base-change theorem applied to the
actual square above, and supplies the pro-étale cover present before Va3
selects the target open-and-closed component. -/
theorem coverNormalizationOverTargetPrime_proEtale
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    ProEtale.IsVasiuProEtaleCover D.coverNormalizationOverTargetPrime :=
  ProEtale.IsVasiuProEtaleCover.of_isPullback
    D.coverNormalizationOverTargetPrime_isPullback D.coverModel_proEtale

/-- **The base-changed Hodge-cover normalization is still integral.**
The source morphism `M₁ → M` is an actual relative normalization, hence is
integral.  The displayed morphism over `O_(v₂)` is its actual pullback, so
integrality follows from stability under arbitrary base change.  This is the
scheme-theoretic integral input available before Va3 selects the target
open-and-closed component. -/
theorem coverNormalizationOverTargetPrime_integral
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    IsIntegralHom D.coverNormalizationOverTargetPrime := by
  exact MorphismProperty.of_isPullback
    (P := @IsIntegralHom) D.coverNormalizationOverTargetPrime_isPullback
      D.coverNormalization_isIntegralHom

/-! ### The all-level Hodge-cover object over the target reflex prime (iteration 4, T2b)

Va3 6.2.3 selects its component in the all-level object `𝓜₁`, not in the finite level `M₁`.
The source chain below is therefore stated for `𝓜₁` with its map `𝓜₁ ⟶ M₁ ⟶ M`. -/

/-- `𝓜₁` as an integral model over `O_(v)`. -/
noncomputable def coverAllLevelModel
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    IntegralModelScheme D.basePrime.localRing where
  carrier := D.coverAllLevel.carrier
  structureMorphism := D.coverAllLevel.structureMorphism

/-- The composite `𝓜₁ ⟶ M₁ ⟶ M`. -/
noncomputable def coverAllLevelToBase
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.coverAllLevel.carrier ⟶ D.baseModel.carrier :=
  D.coverAllLevel.proj ≫ D.coverNormalization

@[reassoc (attr := simp)]
theorem coverAllLevelToBase_over
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.coverAllLevelToBase ≫ D.baseModel.structureMorphism =
      D.coverAllLevel.structureMorphism := by
  simp only [coverAllLevelToBase, Category.assoc, D.coverNormalization_over]
  rfl

/-- `𝓜₁ ⟶ M` is integral. -/
theorem coverAllLevelToBase_isIntegralHom
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    IsIntegralHom D.coverAllLevelToBase := by
  letI := D.coverAllLevel_integral
  letI := D.coverNormalization_isIntegralHom
  change IsIntegralHom (D.coverAllLevel.proj ≫ D.coverNormalization)
  infer_instance

/-- **`𝓜₁,O_(v₂)`**, the base change of the all-level cover to the target reflex prime. -/
noncomputable def coverAllLevelOverTargetPrime
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    IntegralModelScheme D.targetPrime.localRing :=
  D.coverAllLevelModel.baseChange D.localizationHom

/-- The base change of `𝓜₁ ⟶ M` to the target reflex prime. -/
noncomputable def coverAllLevelToBaseOverTargetPrime
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    D.coverAllLevelOverTargetPrime.carrier ⟶ D.baseModelOverTargetPrime.carrier :=
  Limits.pullback.lift
    (Limits.pullback.fst D.coverAllLevel.structureMorphism
      (Spec.map (CommRingCat.ofHom D.localizationHom)) ≫ D.coverAllLevelToBase)
    (Limits.pullback.snd D.coverAllLevel.structureMorphism
      (Spec.map (CommRingCat.ofHom D.localizationHom)))
    (by rw [Category.assoc, D.coverAllLevelToBase_over, Limits.pullback.condition])

theorem coverAllLevelToBaseOverTargetPrime_isPullback
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    IsPullback
      (Limits.pullback.fst D.coverAllLevel.structureMorphism
        (Spec.map (CommRingCat.ofHom D.localizationHom)))
      D.coverAllLevelToBaseOverTargetPrime
      D.coverAllLevelToBase
      (Limits.pullback.fst D.baseModel.structureMorphism
        (Spec.map (CommRingCat.ofHom D.localizationHom))) := by
  let g := Spec.map (CommRingCat.ofHom D.localizationHom)
  refine IsPullback.of_bot ?_
    (by simp only [coverAllLevelToBaseOverTargetPrime, Limits.pullback.lift_fst])
    (IsPullback.of_hasPullback D.baseModel.structureMorphism g)
  rw [D.coverAllLevelToBase_over]
  convert IsPullback.of_hasPullback D.coverAllLevel.structureMorphism g using 1
  change D.coverAllLevelToBaseOverTargetPrime ≫
      Limits.pullback.snd D.baseModel.structureMorphism
        (Spec.map (CommRingCat.ofHom D.localizationHom)) =
    Limits.pullback.snd D.coverAllLevel.structureMorphism
      (Spec.map (CommRingCat.ofHom D.localizationHom))
  simp only [coverAllLevelToBaseOverTargetPrime, Limits.pullback.lift_snd]

theorem coverAllLevelToBaseOverTargetPrime_integral
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    IsIntegralHom D.coverAllLevelToBaseOverTargetPrime := by
  exact MorphismProperty.of_isPullback
    (P := @IsIntegralHom) D.coverAllLevelToBaseOverTargetPrime_isPullback
      D.coverAllLevelToBase_isIntegralHom

/-- **The base-changed Hodge-cover normalization is still a cover.**
This is the surjectivity half of the concrete pro-étale realization over the
target reflex prime.  Together with
`coverNormalizationOverTargetPrime_integral`, it identifies the actual
integral surjective morphism on which the derived-isogeny transfer acts. -/
theorem coverNormalizationOverTargetPrime_surjective
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Surjective D.coverNormalizationOverTargetPrime :=
  D.coverNormalizationOverTargetPrime_proEtale.surjective

/-- **The kernel of the isogeny `G₂^der → G^der` is an actual central closed
subgroup** of the actual represented group `G₂^der`. -/
theorem derivedIsogeny_kernel_isCentral
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    (AffineGroupHopf.Hom.kernel D.derivedIsogeny).IsCentral :=
  D.derivedIsogeny_isCentralIsogeny.central

/-- **`G₁^der ≅ G₂^der` on actual points**: the identification of derived groups
required by Vasiu Rm. 3.2.7 10) is an actual isomorphism of actual point groups
for every commutative `ℚ`-algebra. -/
noncomputable def coverDerivedPointsEquiv
    (D : CorrectedPreabelianTransferData p hp S Lb B) (A : Type) [CommRing A] [Algebra ℚ A] :
    D.hodgeCover.coverDerived.toAffineGroup.Points A ≃* D.targetDerived.toAffineGroup.Points A :=
  D.coverDerivedIdentification_isIso.pointsMulEquiv A

/-- Pointwise compatibility of the actual local levels in `Q_p`-points. -/
theorem pointsMap_mem_base_pAdicLevel
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    {g : D.targetGroup.Points (RationalPadicField p hp)}
    (hg : g ∈ D.targetPAdicLevel.subgroup) :
    AffineGroupHopf.Hom.pointsMap
        (A := RationalPadicField p hp) D.targetToBase g ∈
      D.hodgeCover.adjointPAdicLevel.subgroup :=
  D.targetToBasePAdicLevelCompatibility ⟨g, hg, rfl⟩

/-- The étale transitions of the actual finite-level tower are concrete Vasiu
pro-étale covers whenever they are surjective. -/
theorem tower_transition_proEtale (D : CorrectedPreabelianTransferData p hp S Lb B)
    {i j : D.baseTower.Level} (hij : i ≤ j)
    (hsurj : Surjective (D.baseTower.transition hij)) :
    ProEtale.IsVasiuProEtaleCover (D.baseTower.transition hij) :=
  ProEtale.isVasiuProEtaleCover_of_etale_surjective _
    (D.baseTower.transition_etale hij) hsurj

end CorrectedPreabelianTransferData

/-! ## 7. The remaining transfer theorem of the source

GST §8.2.4 deduces its claim from "the proof of either [Va3, Lem. 6.2.3] or
[Va6, Prop. 2.4.3]".  That theorem is not proved in this repository.  It is
isolated here as one implication whose hypotheses are exactly the actual objects
GST lists.  The target generic morphism and target relative normalization are
already constructed above; its conclusion supplies the descended component,
pro-étale factorization, and target ICM assertion.  No target
integral canonical model is supplied as data. -/

/-- The scheme-normalization datum attached to an actual target generic
Shimura morphism.  Its normalization is constructed by Mathlib; it is not an
output or hypothesis of the Va3 transfer boundary. -/
noncomputable def CorrectedPreabelianTransferData.targetNormalizationData
    {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (g : GenericToModelMap D.targetGenericShimuraVariety.carrier
      D.baseModelOverTargetPrime.carrier) :
    SchemeNormalization.SchemeNormalizationData
      (ICMGeometry.baseScheme D.targetPrime.localRing) where
  model := D.baseModelOverTargetPrime.carrier
  modelToBase := D.baseModelOverTargetPrime.structureMorphism
  generic := D.targetGenericShimuraVariety.carrier
  genericToModel := g.hom

/-- The actual target model obtained by normalizing the target-prime ambient
model in the selected target Shimura variety. -/
noncomputable def CorrectedPreabelianTransferData.targetNormalizationModel
    {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (g : GenericToModelMap D.targetGenericShimuraVariety.carrier
      D.baseModelOverTargetPrime.carrier) :
    IntegralModelScheme D.targetPrime.localRing where
  carrier := (D.targetNormalizationData g).normalization
  structureMorphism := (D.targetNormalizationData g).structureMorphism

/-- The constructed target normalization morphism to the target-prime ambient
model. -/
noncomputable def CorrectedPreabelianTransferData.targetNormalizationMorphism
    {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (g : GenericToModelMap D.targetGenericShimuraVariety.carrier
      D.baseModelOverTargetPrime.carrier) :
    (D.targetNormalizationModel g).carrier ⟶ D.baseModelOverTargetPrime.carrier :=
  (D.targetNormalizationData g).nu

/-- The constructed target morphism is definitionally the relative
normalization in the supplied generic Shimura morphism. -/
theorem CorrectedPreabelianTransferData.targetNormalization_isNormalization
    {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (g : GenericToModelMap D.targetGenericShimuraVariety.carrier
      D.baseModelOverTargetPrime.carrier) :
    SchemeNormalization.IsNormalizationOfIn g.hom
      (D.targetNormalizationMorphism g) :=
  SchemeNormalization.isNormalizationOfIn_self g.hom

/-- The constructed target normalization morphism is integral before any use
of Va3 Lemma 6.2.3.  This is the hypothesis-free algebraic half of
normalization; the residual source theorem only has to identify the relevant
open-and-closed component and prove its pro-etale and extension properties. -/
theorem CorrectedPreabelianTransferData.targetNormalizationMorphism_integral
    {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (g : GenericToModelMap D.targetGenericShimuraVariety.carrier
      D.baseModelOverTargetPrime.carrier) :
    IsIntegralHom (D.targetNormalizationMorphism g) := by
  change IsIntegralHom (D.targetNormalizationData g).nu
  infer_instance

/-! ### Strict-henselian connected components in Va3 Lemma 6.2.3

Va3, Lemma 6.2.3 first uses `[Mi3, 4.7]` to know that the local reflex-ring
extensions at `p` are etale.  It then works over the common strict
henselization
`O_(v₂)^sh = O_(v₁)^sh` and compares connected components there.  Pinned
Mathlib has neither strict henselizations nor representability of connected
components of schemes.  The following layer therefore supplies exactly the
missing actual carriers, without supplying the component comparison or any
descent/ICM conclusion.

The deliberately external facts are:

* etaleness of the actual reflex-prime map, cited exactly to `[Mi3, 4.7]` as
  in Va3, Lemma 6.2.3 (J. S. Milne, *Shimura Varieties and Motives*, Proc.
  Symp. Pure Math. 55 (1994), Part 2, Section 4.7);
* existence and healthy-test-class base-change properties of the common
  strict henselization (EGA IV, Section 18.8, together with Va3 3.2.2(4) and
  3.2.3.3 for the healthy-regular test class).

Everything after those facts below is an actual construction of schemes,
components, and isomorphisms over an actual common base. -/

/-- **The common strict henselization used in Va3, Lemma 6.2.3.**

The single `carrier` expresses the source equality
`O_(v₂)^sh = O_(v₁)^sh`.  The target leg is an actual arithmetic base map;
the source leg is defined below as its composite with the already constructed
map `O_(v₁) -> O_(v₂)`.  Strict henselianity is represented by henselianity
and a separably closed residue field.  The two cartesian and healthy-base-
change fields are the precise standard properties needed to base change the
two actual integral models.  No connected component, comparison isomorphism,
descent datum, open component, or target ICM is present. -/
structure Va3CommonStrictHenselization {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B) where
  /-- `[Mi3, 4.7]`: the actual map of local reflex bases is etale. -/
  reflexPrimeMap_etale : Etale D.arithmeticBaseMap.baseMap
  /-- The common ring `O_(v₂)^sh = O_(v₁)^sh`. -/
  carrier : Type
  [commRing : CommRing carrier]
  [localRing : IsLocalRing carrier]
  /-- A strict henselization of the Noetherian reflex DVR remains
  Noetherian (Stacks Project, Tag `07QL`, Lemma 15.46.3). -/
  [noetherian : IsNoetherianRing carrier]
  [henselian : HenselianLocalRing carrier]
  [residueSepClosed : IsSepClosed (IsLocalRing.ResidueField carrier)]
  /-- Healthy regular test schemes over the common strict henselization. -/
  testClass : ICMGeometry.HealthyRegularTestClass carrier
  /-- The actual target leg `Spec O_(v₂)^sh -> Spec O_(v₂)`. -/
  targetBase : ICMBaseChange.ArithmeticBaseMap D.targetPrime.localRing carrier
  /-- A strict henselization of the local reflex ring is faithfully flat over
  that ring (EGA IV, Section 18.8). -/
  [targetBase_flat : Flat targetBase.baseMap]
  /-- The faithfully flat strict-henselization map is surjective on spectra. -/
  [targetBase_surjective : Surjective targetBase.baseMap]
  /-- Its generic-point square is cartesian. -/
  targetCartesian : ICMBaseChange.IsCartesian targetBase
  /-- Healthy regular tests base change along the target leg. -/
  targetHealthyBaseChange : ICMBaseChange.HealthyRegularBaseChangeTheorem
    D.targetGenericShimuraVariety.testClass testClass targetBase
  /-- The composite source leg also has a cartesian generic-point square. -/
  sourceCartesian : ICMBaseChange.IsCartesian
    (ICMBaseChange.ArithmeticBaseMap.comp D.arithmeticBaseMap targetBase)
  /-- Healthy regular tests base change along the composite source leg. -/
  sourceHealthyBaseChange : ICMBaseChange.HealthyRegularBaseChangeTheorem
    D.coverGenericShimuraVariety.testClass testClass
      (ICMBaseChange.ArithmeticBaseMap.comp D.arithmeticBaseMap targetBase)

attribute [instance] Va3CommonStrictHenselization.commRing
  Va3CommonStrictHenselization.localRing
  Va3CommonStrictHenselization.noetherian
  Va3CommonStrictHenselization.henselian
  Va3CommonStrictHenselization.residueSepClosed
  Va3CommonStrictHenselization.targetBase_flat
  Va3CommonStrictHenselization.targetBase_surjective

namespace Va3CommonStrictHenselization

variable {B : ModelGeometryBoundary.{v} S}
  {D : CorrectedPreabelianTransferData p hp S Lb B}

/-- The actual source leg `Spec O^sh -> Spec O_(v₁)`, obtained by composing
the target strict-henselization leg with `Spec O_(v₂) -> Spec O_(v₁)`. -/
noncomputable def sourceBase (H : Va3CommonStrictHenselization D) :
    ICMBaseChange.ArithmeticBaseMap D.basePrime.localRing H.carrier :=
  ICMBaseChange.ArithmeticBaseMap.comp D.arithmeticBaseMap H.targetBase

/-- On integral bases the common source leg is literally the displayed
composite from Va3, Lemma 6.2.3. -/
theorem sourceBase_baseMap (H : Va3CommonStrictHenselization D) :
    H.sourceBase.baseMap = H.targetBase.baseMap ≫ D.arithmeticBaseMap.baseMap :=
  rfl

/-- The same literal compatibility holds on generic bases. -/
theorem sourceBase_genericMap (H : Va3CommonStrictHenselization D) :
    H.sourceBase.genericMap =
      H.targetBase.genericMap ≫ D.arithmeticBaseMap.genericMap :=
  rfl

/-- The package really gives a strictly henselian local ring: henselianity
and separable closedness of the residue field are usable typeclass facts. -/
theorem isStrictHenselian (H : Va3CommonStrictHenselization D) :
    HenselianLocalRing H.carrier ∧
      IsSepClosed (IsLocalRing.ResidueField H.carrier) :=
  ⟨inferInstance, inferInstance⟩

/-- The actual base change of the existing Hodge-cover model to the common
strict henselization. -/
noncomputable def sourceModel (H : Va3CommonStrictHenselization D) :
    IntegralModelScheme H.carrier where
  carrier := ICMBaseChange.baseChangeModel H.sourceBase
    D.coverAllLevel.structureMorphism
  structureMorphism := ICMBaseChange.baseChangeStruct H.sourceBase
    D.coverAllLevel.structureMorphism

/-- The actual base change of the constructed target normalization to the
same common strict henselization. -/
noncomputable def targetModel (H : Va3CommonStrictHenselization D)
    (g : GenericToModelMap D.targetGenericShimuraVariety.carrier
      D.baseModelOverTargetPrime.carrier) : IntegralModelScheme H.carrier where
  carrier := ICMBaseChange.baseChangeModel H.targetBase
    (D.targetNormalizationModel g).structureMorphism
  structureMorphism := ICMBaseChange.baseChangeStruct H.targetBase
    (D.targetNormalizationModel g).structureMorphism

end Va3CommonStrictHenselization

/-- **An actual represented connected component of an actual scheme.**

The range equation prevents an arbitrary open-and-closed subscheme from
being called a component: its underlying range must be the genuine
topological connected component of the image of an actual point.  The two
immersion fields say that this component is represented by an actual
open-and-closed subscheme, exactly as used in Va3, Lemma 6.2.3. -/
structure SchemeConnectedComponent (X : Scheme.{0}) where
  /-- The actual component scheme. -/
  carrier : Scheme.{0}
  /-- Its actual inclusion in the ambient scheme. -/
  inclusion : carrier ⟶ X
  /-- A connected component of these smooth models is open. -/
  [isOpenImmersion : IsOpenImmersion inclusion]
  /-- It is also closed. -/
  [isClosedImmersion : IsClosedImmersion inclusion]
  /-- An actual point selecting the nonempty component. -/
  point : carrier
  /-- The represented range is exactly the genuine connected component. -/
  range_eq_connectedComponent :
    Set.range inclusion.base = connectedComponent (inclusion.base point)

attribute [instance] SchemeConnectedComponent.isOpenImmersion
  SchemeConnectedComponent.isClosedImmersion

namespace SchemeConnectedComponent

variable {X : Scheme.{0}}

/-- The represented component has a genuinely connected underlying range. -/
theorem range_isConnected (C : SchemeConnectedComponent X) :
    _root_.IsConnected (Set.range C.inclusion.base) := by
  rw [C.range_eq_connectedComponent]
  exact isConnected_connectedComponent

/-- The represented component has a genuinely clopen underlying range. -/
theorem range_isClopen (C : SchemeConnectedComponent X) :
    IsClopen (Set.range C.inclusion.base) :=
  ⟨C.inclusion.isClosedMap.isClosed_range,
    C.inclusion.isOpenMap.isOpen_range⟩

/-- A represented connected component has connected carrier.  The carrier is
homeomorphic to the represented range because its inclusion is an open
immersion, while that range is the genuine connected component selected in
the definition. -/
theorem connectedSpace (C : SchemeConnectedComponent X) :
    ConnectedSpace C.carrier := by
  rw [connectedSpace_iff_univ]
  refine ⟨⟨C.point, Set.mem_univ C.point⟩, ?_⟩
  rw [← C.inclusion.isOpenEmbedding.isInducing.isPreconnected_image,
    Set.image_univ]
  exact C.range_isConnected.2

end SchemeConnectedComponent

/-- An actual restriction of a scheme morphism which identifies one genuine
connected component with another.  The commuting equation prevents the
component isomorphism from being unrelated to the displayed ambient map. -/
structure SchemeConnectedComponentIsoAlong {X Y : Scheme.{0}}
    (f : X ⟶ Y) (C : SchemeConnectedComponent X)
    (C' : SchemeConnectedComponent Y) where
  /-- The actual isomorphism of the two component schemes. -/
  iso : C.carrier ≅ C'.carrier
  /-- It is exactly the restriction of the ambient morphism `f`. -/
  commutes : iso.hom ≫ C'.inclusion = C.inclusion ≫ f

/-- An actual isomorphism between two represented components over their
common arithmetic base.  The equation is the literal `O^sh`-linearity of the
comparison used in the last sentence of Va3, Lemma 6.2.3. -/
structure SchemeConnectedComponentIsoOver {O : Type} [CommRing O]
    (M N : IntegralModelScheme O)
    (C : SchemeConnectedComponent M.carrier)
    (C' : SchemeConnectedComponent N.carrier) where
  /-- The actual isomorphism of component schemes. -/
  iso : C.carrier ≅ C'.carrier
  /-- It is an isomorphism over `Spec O`. -/
  commutes : (iso.hom ≫ C'.inclusion) ≫ N.structureMorphism =
    C.inclusion ≫ M.structureMorphism

namespace SchemeConnectedComponentIsoOver

/-- Component comparison over a common base is symmetric. -/
noncomputable def symm {O : Type} [CommRing O]
    {M N : IntegralModelScheme O}
    {C : SchemeConnectedComponent M.carrier}
    {C' : SchemeConnectedComponent N.carrier}
    (e : SchemeConnectedComponentIsoOver M N C C') :
    SchemeConnectedComponentIsoOver N M C' C where
  iso := e.iso.symm
  commutes := by
    change (e.iso.inv ≫ C.inclusion) ≫ M.structureMorphism =
      C'.inclusion ≫ N.structureMorphism
    rw [Category.assoc, ← e.commutes]
    simp

end SchemeConnectedComponentIsoOver

/-! ### The finite Galois descent datum in Va3, Lemma 6.2.3

In the reverse implication of Va3, Lemma 6.2.3 (line 4712), Vasiu takes the
finite Galois extension of the target reflex base generated by the source
reflex base.  The source component after extension to that Galois base carries
a natural semilinear action, obtained from the extension property.  The group
law is exactly the cocycle condition.

The actual effectivity result used there is Mumford, *Abelian Varieties*,
Chapter III, Section 12, Theorem 1, pp. 111--112 (`[Mu1, p. 112]` in Va3): a
finite group action has a scheme quotient when every orbit is contained in an
affine open.  In the Galois-semilinear situation the quotient is the descended
scheme, and its pullback to the Galois base is the original component.

The following carriers expose all of those actual inputs and only the
descended scheme/base-change comparison as the cited output.  They contain no
open component of the target model, no pro-etale factorization, no extension-
property transfer, and no integral-canonical-model conclusion. -/

/-- **The actual finite Galois base cover in Va3, Lemma 6.2.3.**

`base` is the actual morphism from the Galois extension to the target reflex
base.  It is finite etale and surjective.  The finite group acts faithfully by
actual automorphisms over the target base, and the target base is its actual
categorical quotient.  Thus this is an actual Galois cover of schemes, not a
bare assertion that some field extension is Galois. -/
structure Va3FiniteGaloisBase (O : Type) [CommRing O] where
  /-- The ring of the finite Galois base extension. -/
  extensionRing : Type
  [extensionCommRing : CommRing extensionRing]
  /-- The normalization is taken in an actual finite Galois field extension,
  so its arithmetic ring is a domain. -/
  [extensionDomain : IsDomain extensionRing]
  /-- The actual Galois group. -/
  group : Type
  [groupStructure : Group group]
  [finiteGroup : Finite group]
  /-- The actual arithmetic base map, including its generic-point map. -/
  base : ICMBaseChange.ArithmeticBaseMap O extensionRing
  [finiteBaseMap : IsFinite base.baseMap]
  [etaleBaseMap : Etale base.baseMap]
  [surjectiveBaseMap : Surjective base.baseMap]
  /-- The actual action of the Galois group on the extension base over
  `Spec O`. -/
  action : FiniteLevel.HeckeAction group base.baseMap
  /-- The induced action on the fraction-field cover over the target
  fraction field.  This is the action used on the generic connected
  components in the Galois-descent argument. -/
  genericAction : FiniteLevel.HeckeAction group base.genericMap
  /-- The integral and generic Galois actions commute with the actual generic
  inclusion. -/
  genericAction_compatible : ∀ σ : group,
    (genericAction σ).toHom ≫ ICMGeometry.genericInclusion extensionRing =
      ICMGeometry.genericInclusion extensionRing ≫ (action σ).toHom
  /-- The displayed group is the actual automorphism group acting on the
  cover, rather than a group with a collapsed action. -/
  action_faithful : Function.Injective action
  /-- `Spec O` is the actual categorical quotient of the Galois base by the
  displayed action. -/
  base_isQuotient : FiniteLevel.IsFiniteLevelQuotient action ⊤ base.baseMap

attribute [instance] Va3FiniteGaloisBase.extensionCommRing
  Va3FiniteGaloisBase.extensionDomain
  Va3FiniteGaloisBase.groupStructure Va3FiniteGaloisBase.finiteGroup
  Va3FiniteGaloisBase.finiteBaseMap Va3FiniteGaloisBase.etaleBaseMap
  Va3FiniteGaloisBase.surjectiveBaseMap

namespace Va3FiniteGaloisBase

variable {B : ModelGeometryBoundary.{v} S}
  {D : CorrectedPreabelianTransferData p hp S Lb B}

/-! The canonical semilinear action on a scalar extension.  If `X` is over
the target fraction field, then `X ×_K L` carries the action induced by the
actual Galois action on `Spec L`.  The action is over `Spec K` and is
semilinear over `Spec L`. -/

/-- The automorphism of a generic scalar extension induced by one element of
the actual Galois group. -/
noncomputable def genericBaseChangeAut
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    {X : Scheme.{0}}
    (xK : X ⟶ ICMGeometry.genericBase D.targetPrime.localRing)
    (σ : E.group) :
    FiniteLevel.AutOver
      (Limits.pullback.snd xK E.base.genericMap ≫ E.base.genericMap) := by
  let a := E.genericAction σ
  let aInv := E.genericAction σ⁻¹
  let e : Limits.pullback xK E.base.genericMap ≅
      Limits.pullback xK E.base.genericMap :=
    { hom := Limits.pullback.lift (Limits.pullback.fst xK E.base.genericMap)
        (Limits.pullback.snd xK E.base.genericMap ≫ a.toHom) (by
          rw [Category.assoc, FiniteLevel.AutOver.toHom_over]
          exact Limits.pullback.condition)
      inv := Limits.pullback.lift (Limits.pullback.fst xK E.base.genericMap)
        (Limits.pullback.snd xK E.base.genericMap ≫ aInv.toHom) (by
          rw [Category.assoc, FiniteLevel.AutOver.toHom_over]
          exact Limits.pullback.condition)
      hom_inv_id := by
        apply Limits.pullback.hom_ext
        · simp
        · simp [a, aInv]
      inv_hom_id := by
        apply Limits.pullback.hom_ext
        · simp
        · simp [a, aInv] }
  exact Over.isoMk e (by simp [e, a])

@[simp]
theorem genericBaseChangeAut_toHom
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    {X : Scheme.{0}}
    (xK : X ⟶ ICMGeometry.genericBase D.targetPrime.localRing)
    (σ : E.group) :
    (E.genericBaseChangeAut xK σ).toHom =
      Limits.pullback.lift (Limits.pullback.fst xK E.base.genericMap)
        (Limits.pullback.snd xK E.base.genericMap ≫
          (E.genericAction σ).toHom) (by
            rw [Category.assoc, FiniteLevel.AutOver.toHom_over]
            exact Limits.pullback.condition) := by
  rfl

/-- The canonical Galois action on the scalar extension of an actual scheme
over the target fraction field. -/
noncomputable def genericBaseChangeAction
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    {X : Scheme.{0}}
    (xK : X ⟶ ICMGeometry.genericBase D.targetPrime.localRing) :
    FiniteLevel.HeckeAction E.group
      (Limits.pullback.snd xK E.base.genericMap ≫ E.base.genericMap) where
  toFun := E.genericBaseChangeAut xK
  map_one' := by
    apply FiniteLevel.AutOver.toHom_injective
    apply Limits.pullback.hom_ext
    · simp
    · simp
  map_mul' σ τ := by
    apply FiniteLevel.AutOver.toHom_injective
    apply Limits.pullback.hom_ext
    · simp
    · simp

@[reassoc (attr := simp)]
theorem genericBaseChangeAction_toHom_fst
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    {X : Scheme.{0}}
    (xK : X ⟶ ICMGeometry.genericBase D.targetPrime.localRing)
    (σ : E.group) :
    (E.genericBaseChangeAction xK σ).toHom ≫
        Limits.pullback.fst xK E.base.genericMap =
      Limits.pullback.fst xK E.base.genericMap := by
  simp [genericBaseChangeAction]

@[reassoc (attr := simp)]
theorem genericBaseChangeAction_toHom_snd
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    {X : Scheme.{0}}
    (xK : X ⟶ ICMGeometry.genericBase D.targetPrime.localRing)
    (σ : E.group) :
    (E.genericBaseChangeAction xK σ).toHom ≫
        Limits.pullback.snd xK E.base.genericMap =
      Limits.pullback.snd xK E.base.genericMap ≫
        (E.genericAction σ).toHom := by
  simp [genericBaseChangeAction]

/-- The map from the source reflex base to the Galois base, obtained through
the target reflex base exactly as in Va3, Lemma 6.2.3. -/
noncomputable def sourceBase
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) :
    ICMBaseChange.ArithmeticBaseMap D.basePrime.localRing E.extensionRing :=
  ICMBaseChange.ArithmeticBaseMap.comp D.arithmeticBaseMap E.base

/-- The Galois action over the target reflex base also fixes the composite
map to the auxiliary source reflex base. -/
@[reassoc (attr := simp)]
theorem action_toHom_sourceBase
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) (sigma : E.group) :
    (E.action sigma).toHom ≫ E.sourceBase.baseMap =
      E.sourceBase.baseMap := by
  change (E.action sigma).toHom ≫
      (E.base.baseMap ≫ D.arithmeticBaseMap.baseMap) =
    E.base.baseMap ≫ D.arithmeticBaseMap.baseMap
  rw [← Category.assoc, FiniteLevel.AutOver.toHom_over]

/-- **The exact healthy-base-change input used before Galois descent in
Va3, Lemma 6.2.3.**

The finite Galois cover itself is independent of Vasiu's healthy-regular test
class, so this is deliberately a separate package.  Its two mathematical
clauses are precisely the ones used to carry the EP of the auxiliary source
model to the Galois extension: the generic-point square is cartesian, and
healthy regular tests behave under the actual composite source-base map.

For Vasiu's test class these are the base-change facts invoked in Va3
3.2.2(4) and 3.2.3.3.  Pinned Mathlib has no abelian schemes and therefore
cannot define that test class internally; the boundary is nevertheless
indexed by the actual finite Galois base, actual composite arithmetic map,
and actual source test class.  It contains no component, action, descent, or
target-model conclusion. -/
structure SourceExtensionData
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) where
  /-- Healthy regular test schemes over the finite Galois extension ring. -/
  testClass : ICMGeometry.HealthyRegularTestClass E.extensionRing
  /-- The generic square of the actual composite source extension is
  cartesian. -/
  sourceCartesian : ICMBaseChange.IsCartesian E.sourceBase
  /-- Healthy regular tests ascend and restrict along that actual source
  extension. -/
  sourceHealthyBaseChange : ICMBaseChange.HealthyRegularBaseChangeTheorem
    D.coverGenericShimuraVariety.testClass testClass E.sourceBase
  /-- The generic-point square for the finite Galois extension of the target
  reflex ring is cartesian. -/
  targetCartesian : ICMBaseChange.IsCartesian E.base
  /-- Healthy regular tests ascend and restrict along the finite etale target
  extension, as in Va3 3.2.2(4) and 3.2.3.3. -/
  targetHealthyBaseChange : ICMBaseChange.HealthyRegularBaseChangeTheorem
    D.targetGenericShimuraVariety.testClass testClass E.base
  /-- A healthy regular test scheme is flat over the DVR, so its generic
  fibre is dense.  The abstract test-class carrier deliberately forgets
  flatness; this clause records the exact topological consequence used when
  restricting an EP extension to an open-and-closed component. -/
  genericFibre_dense :
    ∀ {Y : Scheme.{0}}
      (fY : Y ⟶ ICMGeometry.baseScheme E.extensionRing),
      testClass.IsHealthyRegular fY →
        DenseRange (ICMGeometry.genericFibreProj fY).base
  /-- The generic Galois cover remains an actual fpqc torsor after every
  scalar extension.  This is the scheme-theoretic form of the finite Galois
  field extension used in Va3 6.2.3: its graph maps cover the double overlap,
  so invariant component morphisms satisfy the fpqc Cech relation. -/
  genericScalarExtensionTorsor :
    ∀ (X : Scheme.{0})
      (xK : X ⟶ ICMGeometry.genericBase D.targetPrime.localRing),
      FiniteGroupQuotient.IsGlobalFpqcTorsor
        (E.genericBaseChangeAction xK) ⊤
        (Limits.pullback.fst xK E.base.genericMap)

/-- **The base-changed source model has the extension property** (iteration 4, T2b): the
source model is the base change of the all-level cover `𝓜₁`, whose extension property is
legitimate, and the extension property survives the base change ([Va3, 3.2.3.3]). -/
theorem SourceExtensionData.sourceEP (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (A : E.SourceExtensionData) :
    ICMGeometry.HasExtensionProperty A.testClass
      (ICMBaseChange.baseChangeStruct E.sourceBase D.coverAllLevel.structureMorphism) :=
  ICMBaseChange.hasExtensionProperty_baseChange E.sourceBase A.sourceCartesian
    A.sourceHealthyBaseChange D.coverAllLevel.extensionProperty

/-- Every scalar extension along Va3's generic Galois cover is therefore the
actual categorical quotient by the displayed Galois action.  This is the
precise universal property used below to descend the component comparison. -/
theorem SourceExtensionData.genericScalarExtension_isQuotient
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (A : E.SourceExtensionData) (X : Scheme.{0})
    (xK : X ⟶ ICMGeometry.genericBase D.targetPrime.localRing) :
    FiniteLevel.IsFiniteLevelQuotient
      (E.genericBaseChangeAction xK) ⊤
      (Limits.pullback.fst xK E.base.genericMap) :=
  FiniteGroupQuotient.isFiniteLevelQuotient_of_isGlobalFpqcTorsor
    (A.genericScalarExtensionTorsor X xK)

/-- The actual source integral model after extension to the finite Galois
base. -/
noncomputable def sourceModel
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) :
    IntegralModelScheme E.extensionRing where
  carrier := ICMBaseChange.baseChangeModel E.sourceBase
    D.coverAllLevel.structureMorphism
  structureMorphism := ICMBaseChange.baseChangeStruct E.sourceBase
    D.coverAllLevel.structureMorphism

/-- **The chosen finite Galois factor inside the common strict
henselization.**

In Va3, Lemma 6.2.3 the finite etale Galois reflex extension used for
effective descent is viewed inside the common strict henselization
`O_(v₂)^sh = O_(v₁)^sh`.  Strict henselianity gives such a factor only
after choosing the relevant local factor.  This structure records that
smallest missing actual object: an actual arithmetic-base map from the
finite Galois ring to the common strict henselization and the two literal
triangle equations.  It contains no connected component, comparison
isomorphism, open locus, normalization, EP, or ICM conclusion. -/
structure StrictHenselizationFactorization
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (Sh : Va3CommonStrictHenselization D) where
  toStrict : ICMBaseChange.ArithmeticBaseMap E.extensionRing Sh.carrier
  base_triangle : toStrict.baseMap ≫ E.base.baseMap = Sh.targetBase.baseMap
  generic_triangle :
    toStrict.genericMap ≫ E.base.genericMap = Sh.targetBase.genericMap

namespace StrictHenselizationFactorization

/-- The chosen factorization also identifies the two composite source-base
maps from the common strict henselization to `O_(v₁)`. -/
theorem sourceBase_baseMap
    {E : Va3FiniteGaloisBase D.targetPrime.localRing}
    {Sh : Va3CommonStrictHenselization D}
    (F : E.StrictHenselizationFactorization Sh) :
    F.toStrict.baseMap ≫ E.sourceBase.baseMap = Sh.sourceBase.baseMap := by
  change F.toStrict.baseMap ≫
      (E.base.baseMap ≫ D.arithmeticBaseMap.baseMap) =
    Sh.targetBase.baseMap ≫ D.arithmeticBaseMap.baseMap
  rw [← Category.assoc, F.base_triangle]

/-- The analogous equality holds on the fraction-field bases. -/
theorem sourceBase_genericMap
    {E : Va3FiniteGaloisBase D.targetPrime.localRing}
    {Sh : Va3CommonStrictHenselization D}
    (F : E.StrictHenselizationFactorization Sh) :
    F.toStrict.genericMap ≫ E.sourceBase.genericMap =
      Sh.sourceBase.genericMap := by
  change F.toStrict.genericMap ≫
      (E.base.genericMap ≫ D.arithmeticBaseMap.genericMap) =
    Sh.targetBase.genericMap ≫ D.arithmeticBaseMap.genericMap
  rw [← Category.assoc, F.generic_triangle]

/-- The finite-Galois source model after the chosen further scalar extension
to the common strict henselization. -/
noncomputable def sourceModelOverStrict
    {E : Va3FiniteGaloisBase D.targetPrime.localRing}
    {Sh : Va3CommonStrictHenselization D}
    (F : E.StrictHenselizationFactorization Sh) :
    IntegralModelScheme Sh.carrier where
  carrier := ICMBaseChange.baseChangeModel F.toStrict
    E.sourceModel.structureMorphism
  structureMorphism := ICMBaseChange.baseChangeStruct F.toStrict
    E.sourceModel.structureMorphism

/-- Iterated base change through the chosen finite Galois factor is
canonically the direct base change to the common strict henselization.  This
is a pullback-pasting theorem about the actual source model, not a component
comparison input. -/
noncomputable def sourceModelIso
    {E : Va3FiniteGaloisBase D.targetPrime.localRing}
    {Sh : Va3CommonStrictHenselization D}
    (F : E.StrictHenselizationFactorization Sh) :
    F.sourceModelOverStrict.carrier ≅ Sh.sourceModel.carrier := by
  have hIter : IsPullback
      (ICMBaseChange.baseChangeProj F.toStrict
          E.sourceModel.structureMorphism ≫
        ICMBaseChange.baseChangeProj E.sourceBase
          D.coverAllLevel.structureMorphism)
      (F.sourceModelOverStrict.structureMorphism)
      D.coverAllLevel.structureMorphism Sh.sourceBase.baseMap := by
    rw [← F.sourceBase_baseMap]
    exact (IsPullback.of_hasPullback
      E.sourceModel.structureMorphism F.toStrict.baseMap).paste_horiz
        (IsPullback.of_hasPullback
          D.coverAllLevel.structureMorphism E.sourceBase.baseMap)
  exact hIter.isoIsPullback _ _
    (IsPullback.of_hasPullback
      D.coverAllLevel.structureMorphism Sh.sourceBase.baseMap)

@[reassoc (attr := simp)]
theorem sourceModelIso_hom_proj
    {E : Va3FiniteGaloisBase D.targetPrime.localRing}
    {Sh : Va3CommonStrictHenselization D}
    (F : E.StrictHenselizationFactorization Sh) :
    F.sourceModelIso.hom ≫
        ICMBaseChange.baseChangeProj Sh.sourceBase
          D.coverAllLevel.structureMorphism =
      ICMBaseChange.baseChangeProj F.toStrict
          E.sourceModel.structureMorphism ≫
        ICMBaseChange.baseChangeProj E.sourceBase
          D.coverAllLevel.structureMorphism := by
  exact IsPullback.isoIsPullback_hom_fst _ _ _ _

@[reassoc (attr := simp)]
theorem sourceModelIso_hom_struct
    {E : Va3FiniteGaloisBase D.targetPrime.localRing}
    {Sh : Va3CommonStrictHenselization D}
    (F : E.StrictHenselizationFactorization Sh) :
    F.sourceModelIso.hom ≫ Sh.sourceModel.structureMorphism =
      F.sourceModelOverStrict.structureMorphism := by
  exact IsPullback.isoIsPullback_hom_snd _ _ _ _

end StrictHenselizationFactorization

/-- The full scalar extension of the Hodge-cover model maps to its intermediate
base change over the target reflex prime.  This is the morphism in the left
square of the pullback-pasting diagram for the tower
`O_(v) → O_(v₂) → O_E`. -/
noncomputable def sourceModelToCoverModelOverTargetPrime
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) :
    E.sourceModel.carrier ⟶ D.coverAllLevelOverTargetPrime.carrier :=
  Limits.pullback.lift
    (ICMBaseChange.baseChangeProj E.sourceBase
      D.coverAllLevel.structureMorphism)
    (E.sourceModel.structureMorphism ≫ E.base.baseMap)
    (by
      erw [ICMBaseChange.baseChange_condition]
      rfl)

@[reassoc (attr := simp)]
theorem sourceModelToCoverModelOverTargetPrime_proj
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) :
    E.sourceModelToCoverModelOverTargetPrime ≫
        Limits.pullback.fst D.coverAllLevel.structureMorphism
          D.arithmeticBaseMap.baseMap =
      ICMBaseChange.baseChangeProj E.sourceBase
        D.coverAllLevel.structureMorphism := by
  exact Limits.pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem sourceModelToCoverModelOverTargetPrime_struct
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) :
    E.sourceModelToCoverModelOverTargetPrime ≫
        D.coverAllLevelOverTargetPrime.structureMorphism =
      E.sourceModel.structureMorphism ≫ E.base.baseMap := by
  exact Limits.pullback.lift_snd _ _ _

/-- The full source-model map is the pullback of the finite Galois arithmetic
map `Spec O_E → Spec O_(v₂)`.  This is the left-hand pullback square obtained
by cancelling the target-prime square from the outer composite square. -/
theorem sourceModelToCoverModelOverTargetPrime_isPullback
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) :
    IsPullback E.sourceModelToCoverModelOverTargetPrime
      E.sourceModel.structureMorphism
      D.coverAllLevelOverTargetPrime.structureMorphism E.base.baseMap := by
  have houter : IsPullback
      (E.sourceModelToCoverModelOverTargetPrime ≫
        Limits.pullback.fst D.coverAllLevel.structureMorphism
          D.arithmeticBaseMap.baseMap)
      E.sourceModel.structureMorphism D.coverAllLevel.structureMorphism
      (E.base.baseMap ≫ D.arithmeticBaseMap.baseMap) := by
    rw [E.sourceModelToCoverModelOverTargetPrime_proj]
    change IsPullback
      (Limits.pullback.fst D.coverAllLevel.structureMorphism E.sourceBase.baseMap)
      (Limits.pullback.snd D.coverAllLevel.structureMorphism E.sourceBase.baseMap)
      D.coverAllLevel.structureMorphism E.sourceBase.baseMap
    exact IsPullback.of_hasPullback D.coverAllLevel.structureMorphism
      E.sourceBase.baseMap
  have hright : IsPullback
      (Limits.pullback.fst D.coverAllLevel.structureMorphism
        D.arithmeticBaseMap.baseMap)
      D.coverAllLevelOverTargetPrime.structureMorphism
      D.coverAllLevel.structureMorphism D.arithmeticBaseMap.baseMap := by
    change IsPullback
      (Limits.pullback.fst D.coverAllLevel.structureMorphism
        D.arithmeticBaseMap.baseMap)
      (Limits.pullback.snd D.coverAllLevel.structureMorphism
        D.arithmeticBaseMap.baseMap)
      D.coverAllLevel.structureMorphism D.arithmeticBaseMap.baseMap
    exact IsPullback.of_hasPullback D.coverAllLevel.structureMorphism
      D.arithmeticBaseMap.baseMap
  exact IsPullback.of_right houter
    E.sourceModelToCoverModelOverTargetPrime_struct hright

/-- The full scalar-extension map is integral: it is the base change of the
finite Galois base morphism. -/
theorem sourceModelToCoverModelOverTargetPrime_integral
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) :
    IsIntegralHom E.sourceModelToCoverModelOverTargetPrime := by
  exact MorphismProperty.of_isPullback (P := @IsIntegralHom)
    E.sourceModelToCoverModelOverTargetPrime_isPullback.flip
      (inferInstance : IsIntegralHom E.base.baseMap)

/-- The canonical automorphism of the scalar-extended source model induced
by one element of Va3's finite Galois group.  It fixes the projection to the
unextended source model and acts on the extension-base coordinate. -/
noncomputable def sourceModelBaseChangeAut
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) (sigma : E.group) :
    FiniteLevel.AutOver
      (E.sourceModel.structureMorphism ≫ E.sourceBase.baseMap) := by
  let a := E.action sigma
  let aInv := E.action sigma⁻¹
  let e : E.sourceModel.carrier ≅ E.sourceModel.carrier :=
    { hom := Limits.pullback.lift
        (Limits.pullback.fst D.coverAllLevel.structureMorphism
          E.sourceBase.baseMap)
        (Limits.pullback.snd D.coverAllLevel.structureMorphism
          E.sourceBase.baseMap ≫ a.toHom) (by
          rw [Category.assoc, E.action_toHom_sourceBase]
          exact Limits.pullback.condition)
      inv := Limits.pullback.lift
        (Limits.pullback.fst D.coverAllLevel.structureMorphism
          E.sourceBase.baseMap)
        (Limits.pullback.snd D.coverAllLevel.structureMorphism
          E.sourceBase.baseMap ≫ aInv.toHom) (by
          rw [Category.assoc, E.action_toHom_sourceBase]
          exact Limits.pullback.condition)
      hom_inv_id := by
        apply Limits.pullback.hom_ext
        · simp
        · simp [a, aInv]
      inv_hom_id := by
        apply Limits.pullback.hom_ext
        · simp
        · simp [a, aInv] }
  exact Over.isoMk e (by
    change e.hom ≫
        Limits.pullback.snd D.coverAllLevel.structureMorphism
          E.sourceBase.baseMap ≫ E.sourceBase.baseMap =
      Limits.pullback.snd D.coverAllLevel.structureMorphism
        E.sourceBase.baseMap ≫ E.sourceBase.baseMap
    simp [e, a, sourceBase, ICMBaseChange.ArithmeticBaseMap.comp,
      Category.assoc])

@[simp]
theorem sourceModelBaseChangeAut_toHom
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) (sigma : E.group) :
    (E.sourceModelBaseChangeAut sigma).toHom =
      Limits.pullback.lift
        (Limits.pullback.fst D.coverAllLevel.structureMorphism
          E.sourceBase.baseMap)
        (Limits.pullback.snd D.coverAllLevel.structureMorphism
          E.sourceBase.baseMap ≫ (E.action sigma).toHom) (by
          rw [Category.assoc, E.action_toHom_sourceBase]
          exact Limits.pullback.condition) := by
  rfl

/-- The canonical scalar-extension automorphisms form an actual Galois
action.  Its group law is inherited from the already carried action on the
finite Galois arithmetic base. -/
noncomputable def sourceModelBaseChangeAction
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) :
    FiniteLevel.HeckeAction E.group
      (E.sourceModel.structureMorphism ≫ E.sourceBase.baseMap) where
  toFun := E.sourceModelBaseChangeAut
  map_one' := by
    apply FiniteLevel.AutOver.toHom_injective
    apply Limits.pullback.hom_ext
    · change (E.sourceModelBaseChangeAut 1).toHom ≫
          Limits.pullback.fst D.coverAllLevel.structureMorphism
            E.sourceBase.baseMap =
        (1 : FiniteLevel.AutOver
          (E.sourceModel.structureMorphism ≫ E.sourceBase.baseMap)).toHom ≫
          Limits.pullback.fst D.coverAllLevel.structureMorphism
            E.sourceBase.baseMap
      simp [sourceModelBaseChangeAut_toHom]
      exact Category.id_comp
        (Limits.pullback.fst D.coverAllLevel.structureMorphism
          E.sourceBase.baseMap)
    · change (E.sourceModelBaseChangeAut 1).toHom ≫
          Limits.pullback.snd D.coverAllLevel.structureMorphism
            E.sourceBase.baseMap =
        (1 : FiniteLevel.AutOver
          (E.sourceModel.structureMorphism ≫ E.sourceBase.baseMap)).toHom ≫
          Limits.pullback.snd D.coverAllLevel.structureMorphism
            E.sourceBase.baseMap
      simp [sourceModelBaseChangeAut_toHom]
      exact Category.id_comp
        (Limits.pullback.snd D.coverAllLevel.structureMorphism
          E.sourceBase.baseMap)
  map_mul' sigma tau := by
    apply FiniteLevel.AutOver.toHom_injective
    apply Limits.pullback.hom_ext
    · change _ ≫ Limits.pullback.fst _ _ = _
      simp
    · change _ ≫ Limits.pullback.snd _ _ = _
      simp

/-- The canonical Galois action fixes the actual projection from the scalar
extension back to the original source model. -/
@[reassoc (attr := simp)]
theorem sourceModelBaseChangeAction_toHom_proj
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) (sigma : E.group) :
    (E.sourceModelBaseChangeAction sigma).toHom ≫
        ICMBaseChange.baseChangeProj E.sourceBase
          D.coverAllLevel.structureMorphism =
      ICMBaseChange.baseChangeProj E.sourceBase
        D.coverAllLevel.structureMorphism := by
  change _ ≫ Limits.pullback.fst _ _ = Limits.pullback.fst _ _
  simp [sourceModelBaseChangeAction]

/-- On the extension-base coordinate, the canonical action is exactly the
displayed Galois action. -/
@[reassoc (attr := simp)]
theorem sourceModelBaseChangeAction_toHom_struct
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) (sigma : E.group) :
    (E.sourceModelBaseChangeAction sigma).toHom ≫
        E.sourceModel.structureMorphism =
      E.sourceModel.structureMorphism ≫ (E.action sigma).toHom := by
  change _ ≫ Limits.pullback.snd _ _ =
    Limits.pullback.snd _ _ ≫ (E.action sigma).toHom
  simp [sourceModelBaseChangeAction]

/-- The actual constructed target normalization after extension to the same
finite Galois base.  This object will be used by the subsequent generic-
component comparison, but is not part of the effectivity theorem below. -/
noncomputable def targetModel
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (g : GenericToModelMap D.targetGenericShimuraVariety.carrier
      D.baseModelOverTargetPrime.carrier) : IntegralModelScheme E.extensionRing where
  carrier := ICMBaseChange.baseChangeModel E.base
    (D.targetNormalizationModel g).structureMorphism
  structureMorphism := ICMBaseChange.baseChangeStruct E.base
    (D.targetNormalizationModel g).structureMorphism

/-- **The source model is a healthy regular test scheme** over the finite Galois base: the
base change of the healthy regular all-level cover `𝓜₁` (iteration 4, T2b; formerly smoothness
of the base change of the finite level `M₁`). -/
theorem sourceModel_healthy
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) (A : E.SourceExtensionData) :
    A.testClass.IsHealthyRegular E.sourceModel.structureMorphism :=
  A.sourceHealthyBaseChange.ascend _ D.coverAllLevel_healthy

/-- The auxiliary integral model retains its actual extension property after
passage to Va3's finite Galois base.  This is the deduction made immediately
before the words "we have a natural Galois-descent datum" in the proof of
Va3, Lemma 6.2.3.  Since iteration 4 it is the explicit component-step input
`SourceExtensionData.sourceEP` (the old derivation from `M₁`'s finite-level EP is
`sourceEP_of_coverEP`). -/
theorem sourceModel_extensionProperty
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (A : E.SourceExtensionData) :
    ICMGeometry.HasExtensionProperty A.testClass
      E.sourceModel.structureMorphism := by
  change ICMGeometry.HasExtensionProperty A.testClass
    (ICMBaseChange.baseChangeStruct E.sourceBase
      D.coverAllLevel.structureMorphism)
  exact A.sourceEP

/-- The structure morphism of a selected source component over Va3's finite
Galois extension ring. -/
noncomputable abbrev sourceComponentStructure
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : SchemeConnectedComponent E.sourceModel.carrier) :
    C.carrier ⟶ ICMGeometry.baseScheme E.extensionRing :=
  C.inclusion ≫ E.sourceModel.structureMorphism

/-- The same component with its extension-base structure twisted by a Galois
element.  A semilinear automorphism with multiplier `σ` is exactly an
ordinary morphism from this twisted source to the untwisted source model. -/
noncomputable def twistedSourceComponentStructure
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : SchemeConnectedComponent E.sourceModel.carrier) (σ : E.group) :
    C.carrier ⟶ ICMGeometry.baseScheme E.extensionRing :=
  E.sourceComponentStructure C ≫ (E.action σ).toHom

/-- Twisting the selected component by a Galois base automorphism preserves
smoothness, hence gives a permitted healthy-regular test scheme. -/
theorem twistedSourceComponent_smooth
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : SchemeConnectedComponent E.sourceModel.carrier) (σ : E.group)
    (hC : Smooth (E.sourceComponentStructure C)) :
    Smooth (E.twistedSourceComponentStructure C σ) := by
  letI : Smooth (E.sourceComponentStructure C) := hC
  letI : IsIso (E.action σ).toHom := by
    change IsIso (FiniteLevel.AutOver.toIso (E.action σ)).hom
    infer_instance
  change Smooth (E.sourceComponentStructure C ≫ (E.action σ).toHom)
  infer_instance

/-- A nonempty smooth connected component over the integral Galois base meets
its generic fibre, also after a Galois twist.  Indeed, its image in the
irreducible base is a nonempty open, hence contains the generic point. -/
theorem twistedSourceComponent_genericFibre_nonempty
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : SchemeConnectedComponent E.sourceModel.carrier) (σ : E.group)
    (hC : Smooth (E.sourceComponentStructure C)) :
    Nonempty (ICMGeometry.genericFibre
      (E.twistedSourceComponentStructure C σ)) := by
  let f := E.twistedSourceComponentStructure C σ
  letI : Smooth f := E.twistedSourceComponent_smooth C σ hC
  letI : UniversallyOpen f := inferInstance
  letI : IrreducibleSpace (ICMGeometry.baseScheme E.extensionRing) := by
    change IrreducibleSpace (PrimeSpectrum E.extensionRing)
    infer_instance
  have hopen : IsOpen (Set.range f.base) := f.isOpenMap.isOpen_range
  have hgeneric : genericPoint (ICMGeometry.baseScheme E.extensionRing) ∈
      Set.range f.base :=
    (genericPoint_specializes (f.base C.point)).mem_open hopen ⟨C.point, rfl⟩
  obtain ⟨x, hx⟩ := hgeneric
  let y : ICMGeometry.genericBase E.extensionRing :=
    (⊥ : PrimeSpectrum (FractionRing E.extensionRing))
  have hgp : genericPoint (ICMGeometry.baseScheme E.extensionRing) =
      (⊥ : PrimeSpectrum E.extensionRing) := by
    change genericPoint (Spec (CommRingCat.of E.extensionRing)) = _
    exact AlgebraicGeometry.genericPoint_eq_bot_of_affine _
  have hxy : f x = ICMGeometry.genericInclusion E.extensionRing y := by
    rw [genericInclusion_apply_eq_genericPoint]
    exact hx.trans hgp
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback x y hxy
  exact ⟨z⟩

/-- The generic fibre of a Galois-twisted component is canonically the
ordinary generic fibre with its fraction-field coordinate untwisted.  This is
an actual pullback isomorphism, built from the compatibility of the integral
and generic Galois actions. -/
noncomputable def twistedGenericFibreIso
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : SchemeConnectedComponent E.sourceModel.carrier) (σ : E.group) :
    ICMGeometry.genericFibre (E.twistedSourceComponentStructure C σ) ≅
      ICMGeometry.genericFibre (E.sourceComponentStructure C) where
  hom := Limits.pullback.lift
    (ICMGeometry.genericFibreProj (E.twistedSourceComponentStructure C σ))
    (ICMGeometry.genericFibreStruct
        (E.twistedSourceComponentStructure C σ) ≫
      (E.genericAction σ⁻¹).toHom)
    (by
      rw [Category.assoc, E.genericAction_compatible]
      simp only [← Category.assoc]
      rw [← ICMGeometry.genericFibre_condition
        (E.twistedSourceComponentStructure C σ)]
      simp [twistedSourceComponentStructure])
  inv := Limits.pullback.lift
    (ICMGeometry.genericFibreProj (E.sourceComponentStructure C))
    (ICMGeometry.genericFibreStruct (E.sourceComponentStructure C) ≫
      (E.genericAction σ).toHom)
    (by
      rw [Category.assoc, E.genericAction_compatible]
      rw [← Category.assoc,
        ← ICMGeometry.genericFibre_condition (E.sourceComponentStructure C)]
      rfl)
  hom_inv_id := by
    apply ICMGeometry.genericFibre_hom_ext
    · simp [ICMGeometry.genericFibreProj]
    · simp [ICMGeometry.genericFibreStruct]
  inv_hom_id := by
    apply ICMGeometry.genericFibre_hom_ext
    · simp [ICMGeometry.genericFibreProj]
    · simp [ICMGeometry.genericFibreStruct]

@[reassoc (attr := simp)]
theorem twistedGenericFibreIso_hom_struct
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : SchemeConnectedComponent E.sourceModel.carrier) (σ : E.group) :
    (E.twistedGenericFibreIso C σ).hom ≫
        ICMGeometry.genericFibreStruct (E.sourceComponentStructure C) =
      ICMGeometry.genericFibreStruct
          (E.twistedSourceComponentStructure C σ) ≫
        (E.genericAction σ⁻¹).toHom := by
  simp [twistedGenericFibreIso, ICMGeometry.genericFibreStruct]

@[reassoc (attr := simp)]
theorem twistedGenericFibreIso_hom_proj
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : SchemeConnectedComponent E.sourceModel.carrier) (σ : E.group) :
    (E.twistedGenericFibreIso C σ).hom ≫
        ICMGeometry.genericFibreProj (E.sourceComponentStructure C) =
      ICMGeometry.genericFibreProj
        (E.twistedSourceComponentStructure C σ) := by
  simp [twistedGenericFibreIso, ICMGeometry.genericFibreProj]

@[reassoc (attr := simp)]
theorem twistedGenericFibreIso_inv_struct
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : SchemeConnectedComponent E.sourceModel.carrier) (σ : E.group) :
    (E.twistedGenericFibreIso C σ).inv ≫
        ICMGeometry.genericFibreStruct
          (E.twistedSourceComponentStructure C σ) =
      ICMGeometry.genericFibreStruct (E.sourceComponentStructure C) ≫
        (E.genericAction σ).toHom := by
  simp [twistedGenericFibreIso, ICMGeometry.genericFibreStruct]

@[reassoc (attr := simp)]
theorem twistedGenericFibreIso_inv_proj
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : SchemeConnectedComponent E.sourceModel.carrier) (σ : E.group) :
    (E.twistedGenericFibreIso C σ).inv ≫
        ICMGeometry.genericFibreProj
          (E.twistedSourceComponentStructure C σ) =
      ICMGeometry.genericFibreProj (E.sourceComponentStructure C) := by
  simp [twistedGenericFibreIso, ICMGeometry.genericFibreProj]

/-- **EP extends each generic semilinear Galois map, uniquely.**

For a selected component and `σ` in the actual Galois group, any actual
generic-fibre morphism from the `σ`-twist into the auxiliary source model,
over the extension fraction field, extends uniquely to an actual morphism of
integral schemes.  Its displayed base equation is precisely semilinearity.

This is the Lean proof of the extension-property deduction in Va3, Lemma
6.2.3.  It does not assume or conclude the group law, preservation of the
selected component, Mumford's affine-orbit hypothesis, or effective descent;
those are the next source steps. -/
theorem extendGenericSemilinearMap
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (A : E.SourceExtensionData)
    (C : SchemeConnectedComponent E.sourceModel.carrier) (σ : E.group)
    (hC : Smooth (E.sourceComponentStructure C))
    (u : ICMGeometry.genericFibre
          (E.twistedSourceComponentStructure C σ) ⟶
        ICMGeometry.genericFibre E.sourceModel.structureMorphism)
    (hu : u ≫ ICMGeometry.genericFibreStruct
          E.sourceModel.structureMorphism =
        ICMGeometry.genericFibreStruct
          (E.twistedSourceComponentStructure C σ)) :
    ∃! f : {f : C.carrier ⟶ E.sourceModel.carrier //
        f ≫ E.sourceModel.structureMorphism =
          E.twistedSourceComponentStructure C σ},
      ICMGeometry.genericFibreMap f.1 f.2 = u := by
  exact E.sourceModel_extensionProperty A
    (E.twistedSourceComponentStructure C σ)
    (A.testClass.healthy_of_smooth _
      (E.twistedSourceComponent_smooth C σ hC)) u hu

/-- The target generic Shimura variety after extension to the fraction field
of Va3's finite Galois base. -/
noncomputable def targetGenericOverExtension
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) : Scheme.{0} :=
  Limits.pullback D.targetGenericShimuraVariety.structureMorphism
    E.base.genericMap

/-- The scalar extension of the auxiliary cover generic Shimura variety to
the target reflex field, and then to Va3's finite Galois field. -/
noncomputable def coverGenericOverExtension
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) : Scheme.{0} :=
  Limits.pullback
    (Limits.pullback.snd
      D.coverGenericShimuraVarietyAtCoverPrime.structureMorphism
      D.targetToCoverFiniteMap.genericBaseMap)
    E.base.genericMap

/-- The actual base change to the finite Galois field of the generic Shimura
morphism induced by Va3's finite target-to-cover map. -/
noncomputable def genericComparisonOverExtension
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) :
    E.targetGenericOverExtension ⟶ E.coverGenericOverExtension :=
  Limits.pullback.lift
    (Limits.pullback.fst D.targetGenericShimuraVariety.structureMorphism
        E.base.genericMap ≫
      D.targetToCoverGenericFunctoriality.hom)
    (Limits.pullback.snd D.targetGenericShimuraVariety.structureMorphism
      E.base.genericMap)
    (by
      rw [Category.assoc, D.targetToCoverGenericFunctoriality.commutes]
      exact Limits.pullback.condition)

/-- The structure morphism of the base-changed target generic Shimura
variety over the finite Galois fraction field. -/
noncomputable abbrev targetGenericOverExtensionStruct
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) :
    E.targetGenericOverExtension ⟶ ICMGeometry.genericBase E.extensionRing :=
  Limits.pullback.snd D.targetGenericShimuraVariety.structureMorphism
    E.base.genericMap

/-- The structure morphism of the twice-base-changed auxiliary cover generic
Shimura variety over the same finite Galois fraction field. -/
noncomputable abbrev coverGenericOverExtensionStruct
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) :
    E.coverGenericOverExtension ⟶ ICMGeometry.genericBase E.extensionRing :=
  Limits.pullback.snd
    (Limits.pullback.snd
      D.coverGenericShimuraVarietyAtCoverPrime.structureMorphism
      D.targetToCoverFiniteMap.genericBaseMap)
    E.base.genericMap

/-- The scalar extension of a genuine target generic connected component to
Va3's finite Galois field. -/
noncomputable def targetComponentOverExtension
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : SchemeConnectedComponent D.targetGenericShimuraVariety.carrier) :
    Scheme.{0} :=
  Limits.pullback
    (C.inclusion ≫ D.targetGenericShimuraVariety.structureMorphism)
    E.base.genericMap

/-- The scalar-extended component maps canonically into the scalar-extended
target Shimura variety. -/
noncomputable def targetComponentOverExtensionMap
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : SchemeConnectedComponent D.targetGenericShimuraVariety.carrier) :
    E.targetComponentOverExtension C ⟶ E.targetGenericOverExtension :=
  Limits.pullback.lift
    (Limits.pullback.fst
        (C.inclusion ≫ D.targetGenericShimuraVariety.structureMorphism)
        E.base.genericMap ≫ C.inclusion)
    (Limits.pullback.snd
      (C.inclusion ≫ D.targetGenericShimuraVariety.structureMorphism)
      E.base.genericMap)
    (by
      simpa only [Category.assoc] using
        (Limits.pullback.condition :
          Limits.pullback.fst
              (C.inclusion ≫ D.targetGenericShimuraVariety.structureMorphism)
              E.base.genericMap ≫
                (C.inclusion ≫
                  D.targetGenericShimuraVariety.structureMorphism) =
            Limits.pullback.snd
              (C.inclusion ≫ D.targetGenericShimuraVariety.structureMorphism)
              E.base.genericMap ≫ E.base.genericMap))

@[reassoc (attr := simp)]
theorem targetComponentOverExtensionMap_fst
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : SchemeConnectedComponent D.targetGenericShimuraVariety.carrier) :
    E.targetComponentOverExtensionMap C ≫
        Limits.pullback.fst
          D.targetGenericShimuraVariety.structureMorphism E.base.genericMap =
      Limits.pullback.fst
          (C.inclusion ≫ D.targetGenericShimuraVariety.structureMorphism)
          E.base.genericMap ≫ C.inclusion := by
  simp [targetComponentOverExtensionMap]

@[reassoc (attr := simp)]
theorem targetComponentOverExtensionMap_snd
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : SchemeConnectedComponent D.targetGenericShimuraVariety.carrier) :
    E.targetComponentOverExtensionMap C ≫ E.targetGenericOverExtensionStruct =
      Limits.pullback.snd
        (C.inclusion ≫ D.targetGenericShimuraVariety.structureMorphism)
        E.base.genericMap := by
  simp [targetComponentOverExtensionMap]

/-- The actual finite Shimura comparison remains a morphism over the finite
Galois fraction field. -/
theorem genericComparisonOverExtension_commutes
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) :
    E.genericComparisonOverExtension ≫ E.coverGenericOverExtensionStruct =
      E.targetGenericOverExtensionStruct := by
  simp [genericComparisonOverExtension]

end Va3FiniteGaloisBase

/-! ### Va3's `K₀` geometric comparison base, and why it is not `E_(p)`

The proof of Va3, Lemma 6.2.3 (`Va3_src/Va3_2003.tex`, line 4712) uses **two
different bases**, and they must not be identified.

1. `Spec(E_(p))`: "the Galois extension of `Spec(E(G₂,X₂)_(p))` generated by
   `Spec(E(G₁,X₁)_(p))`", with Galois group `C`.  This is the base carrying
   the Galois-descent datum on `C''_p`, and it is exactly what
   `Va3FiniteGaloisBase` records.  It is generated by the *source reflex
   field* over the *target reflex field* and by nothing else.
2. `K₀`: the fraction field of `V₀ = W(𝔽)`, `𝔽` algebraically closed of
   characteristic `p` (Va3, line 664).  This is the base at which Vasiu
   compares connected components and at which he invokes geometric
   connectedness:

   > The extension of `m`, viewed as an `E(G₂,X₂)`-morphism, to `K₀`
   > identifies each connected component of
   > `Sh_{H₁}(G₁,X₁) ×_{E(G₂,X₂)} K₀` with a connected component of
   > `Sh_{H₂}(G₂,X₂)_{K₀}`, … and the fact that each connected component of
   > `Sh_{H₁}(G₁,X₁)_{E(G₂,X₂)} K₀` is geometrically connected over `K₀`.

The two bases have different mathematical content.  The reflex-generated
Galois extension is determined by reflex fields alone, whereas `K₀` is a
strictly henselian-type geometric base which in particular contains every
root of unity of order prime to `p`, hence the component fields of the
Shimura variety.  In the literal modular specialization of this development
the source, target and adjoint reflex fields are all `ℚ` and the
reflex-prime localization map is an isomorphism, so `E_(p)` is the target
reflex base itself; but the fine level-three curve only splits into
geometrically connected pieces after `ζ₃` is adjoined.  Demanding geometric
connectedness over `Frac(E_(p))` is therefore a *strictly stronger,
differently based* clause than the source supplies, and it cannot be filled
at the modular indices.  Consequently the clause is carried here at the `K₀`
base, exactly as in the source, and the component-splitting field is *not*
silently substituted for the reflex-generated Galois extension. -/
structure Va3GeometricComparisonBase (O : Type) [CommRing O] where
  /-- Va3's comparison field `K₀`. -/
  K0 : Type
  [K0Field : Field K0]
  /-- The actual morphism `Spec K₀ ⟶ Spec Frac(O)` of Va3 line 4712. -/
  toGenericBase : Spec (CommRingCat.of K0) ⟶ ICMGeometry.genericBase O

attribute [instance] Va3GeometricComparisonBase.K0Field

namespace Va3GeometricComparisonBase

variable {O : Type} [CommRing O]

/-- The actual scheme `Spec K₀`. -/
noncomputable abbrev scheme (K : Va3GeometricComparisonBase O) : Scheme.{0} :=
  Spec (CommRingCat.of K.K0)

/-- The actual base change to `K₀` of a scheme over `Spec Frac(O)`. -/
noncomputable abbrev pullbackAlong (K : Va3GeometricComparisonBase O)
    {X : Scheme.{0}} (f : X ⟶ ICMGeometry.genericBase O) : Scheme.{0} :=
  Limits.pullback f K.toGenericBase

/-- The actual structure morphism to `Spec K₀` of that base change. -/
noncomputable abbrev structMap (K : Va3GeometricComparisonBase O)
    {X : Scheme.{0}} (f : X ⟶ ICMGeometry.genericBase O) :
    K.pullbackAlong f ⟶ K.scheme :=
  Limits.pullback.snd f K.toGenericBase

end Va3GeometricComparisonBase

/-- **The generic connected-component comparison in Va3 Lemma 6.2.3.**

The actual finite Shimura morphism is extended to the selected finite Galois
field.  A genuine connected component on the target side is identified with a
genuine connected component on the auxiliary Hodge-cover side by an
isomorphism whose restriction equation is the actual ambient Shimura map.

The geometric-connectedness fact invoked at Va3 line 4712 from existence of
the source ICM is carried at Va3's `K₀`, *not* at the fraction field of the
reflex-generated Galois base `E`; see the discussion above.  The
identification of components is still recorded at the Galois base, because
that is the identification the Galois-descent datum on `C''_p` is transported
along in this development; it implies Va3's own `K₀`-level identification by
base change, which is the content of `comparisonOverK0` below. -/
structure Va3GenericComponentComparison
    {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) where
  /-- The component `C` of the image chosen over the target reflex field in
  the proof of Va3 6.2.3. -/
  targetComponentOverBase :
    SchemeConnectedComponent D.targetGenericShimuraVariety.carrier
  targetComponent : SchemeConnectedComponent E.targetGenericOverExtension
  coverComponent : SchemeConnectedComponent E.coverGenericOverExtension
  /-- The selected target component over the Galois field is the actual
  scalar extension of `C`. -/
  targetComponentBaseChangeIso :
    E.targetComponentOverExtension targetComponentOverBase ≅
      targetComponent.carrier
  /-- The preceding isomorphism is the restriction of the canonical map into
  the scalar-extended ambient target Shimura variety. -/
  targetComponentBaseChangeIso_commutes :
    targetComponentBaseChangeIso.hom ≫ targetComponent.inclusion =
      E.targetComponentOverExtensionMap targetComponentOverBase
  comparison : SchemeConnectedComponentIsoAlong
    E.genericComparisonOverExtension targetComponent coverComponent
  /-- Va3's geometric comparison base `K₀` of line 4712.  This is the base at
  which components are compared and geometric connectedness is invoked; it is
  *not* the reflex-generated finite Galois extension `E` carrying the descent
  datum. -/
  comparisonBase : Va3GeometricComparisonBase E.extensionRing
  /-- **Va3 6.2.3's geometric-connectedness clause, at `K₀`.**  Each connected
  component of the `K₀`-base change of the selected cover component is
  geometrically connected over `K₀`.  This is the literal source statement
  "each connected component of `Sh_{H₁}(G₁,X₁)_{E(G₂,X₂)} K₀` is
  geometrically connected over `K₀`", restricted to the selected component. -/
  coverComponentOverK0_geometricallyConnected :
    ∀ Z : SchemeConnectedComponent (comparisonBase.pullbackAlong
        (coverComponent.inclusion ≫ E.coverGenericOverExtensionStruct)),
      geometrically (fun X : Scheme.{0} => ConnectedSpace X)
        (Z.inclusion ≫ comparisonBase.structMap
          (coverComponent.inclusion ≫ E.coverGenericOverExtensionStruct))

/-- **The prime-to-`p` stabilizer of Va3's selected target component.**

In the proof of Va3 Lemma 6.2.3, `𝒽` is the subgroup of
`G₂(𝔸_f^p)` preserving the connected component `C`.  Pinned Mathlib does
not construct finite adelic point groups or canonical Shimura Hecke actions,
so this narrow source carrier records that actual topological group, its
actual action on the actual selected generic component, and the compact open
subgroup used in the reduction to Va3 3.3.2.  It contains no integral action,
quotient scheme, pro-etale cover, normalization, or target ICM conclusion. -/
structure Va3TargetComponentStabilizerData
    {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : Va3GenericComponentComparison D E) where
  /-- The actual finite-adelic prime-to-`p` point group
  `G₂(𝔸_f^p)`. -/
  ambientGroup : Type v
  [ambientGroupStructure : Group ambientGroup]
  [ambientTopologicalSpace : TopologicalSpace ambientGroup]
  [ambientIsTopologicalGroup : IsTopologicalGroup ambientGroup]
  [ambientTotallyDisconnected : TotallyDisconnectedSpace ambientGroup]
  [ambientLocallyCompact : LocallyCompactSpace ambientGroup]
  /-- The natural action on the whole target generic Shimura variety. -/
  ambientGenericAction : FiniteLevel.HeckeAction ambientGroup
    D.targetGenericShimuraVariety.structureMorphism
  /-- The subgroup `𝒽` preserving the selected connected component. -/
  stabilizer : Subgroup ambientGroup
  /-- A component stabilizer is open in the totally disconnected group. -/
  stabilizer_isOpen : IsOpen (stabilizer : Set ambientGroup)
  /-- The natural prime-to-`p` Hecke action restricted to the component
  stabilizer. -/
  genericAction : FiniteLevel.HeckeAction stabilizer
    (C.targetComponentOverBase.inclusion ≫
      D.targetGenericShimuraVariety.structureMorphism)
  /-- The component action is the restriction of the ambient natural action. -/
  genericAction_ambient : ∀ gamma : stabilizer,
    (genericAction gamma).toHom ≫ C.targetComponentOverBase.inclusion =
      C.targetComponentOverBase.inclusion ≫
        (ambientGenericAction gamma.1).toHom
  /-- Va3 Lemma 3.3.2: the ambient finite-adelic action is transitive on the
  actual connected components of the target Shimura variety. -/
  component_transitive :
    ∀ C' : SchemeConnectedComponent D.targetGenericShimuraVariety.carrier,
      ∃ gamma : ambientGroup,
        Set.range
            (C.targetComponentOverBase.inclusion ≫
              (ambientGenericAction gamma).toHom).base =
          Set.range C'.inclusion.base
  /-- Every point of the target Shimura variety lies in an actually
  represented open-and-closed connected component. -/
  component_cover : ∀ x : D.targetGenericShimuraVariety.carrier,
    ∃ C' : SchemeConnectedComponent D.targetGenericShimuraVariety.carrier,
      x ∈ Set.range C'.inclusion.base
  /-- The compact open subgroup `𝒽₀` used to form the finite-type
  quotient in Va3 3.3.2. -/
  compactOpen : FiniteLevel.CompactOpenSubgroup stabilizer

attribute [instance]
  Va3TargetComponentStabilizerData.ambientGroupStructure
  Va3TargetComponentStabilizerData.ambientTopologicalSpace
  Va3TargetComponentStabilizerData.ambientIsTopologicalGroup
  Va3TargetComponentStabilizerData.ambientTotallyDisconnected
  Va3TargetComponentStabilizerData.ambientLocallyCompact

namespace Va3TargetComponentStabilizerData

variable {B : ModelGeometryBoundary.{v} S}
  {D : CorrectedPreabelianTransferData p hp S Lb B}
  {E : Va3FiniteGaloisBase D.targetPrime.localRing}
  {C : Va3GenericComponentComparison D E}

/-- **The selected target component has Hecke translates covering the whole
generic Shimura variety.**  This is the pointwise form of Va3 Lemma 3.3.2
consumed in the reconstruction from `C_p`. -/
theorem exists_translate_point
    (H : Va3TargetComponentStabilizerData D E C)
    (x : D.targetGenericShimuraVariety.carrier) :
    ∃ (gamma : H.ambientGroup) (y : C.targetComponentOverBase.carrier),
      (H.ambientGenericAction gamma).toHom.base
          (C.targetComponentOverBase.inclusion.base y) = x := by
  obtain ⟨C', hx⟩ := H.component_cover x
  obtain ⟨gamma, hgamma⟩ := H.component_transitive C'
  rw [← hgamma] at hx
  obtain ⟨y, hy⟩ := hx
  exact ⟨gamma, y, hy⟩

/-- The set of distinct represented connected-component ranges of the target
generic Shimura variety.  Indexing by ranges, rather than group cosets, avoids
any normality assumption on the component stabilizer. -/
def OrbitComponent (H : Va3TargetComponentStabilizerData D E C) : Type :=
  {U : Set D.targetGenericShimuraVariety.carrier //
    ∃ C' : SchemeConnectedComponent D.targetGenericShimuraVariety.carrier,
      Set.range C'.inclusion.base = U}

/-- A represented component realizing an orbit-component range. -/
noncomputable def representedComponent
    (H : Va3TargetComponentStabilizerData D E C)
    (U : H.OrbitComponent) :
    SchemeConnectedComponent D.targetGenericShimuraVariety.carrier :=
  Classical.choose U.property

theorem representedComponent_range
    (H : Va3TargetComponentStabilizerData D E C)
    (U : H.OrbitComponent) :
    Set.range
        (representedComponent (D := D) (E := E) (C := C) H U).inclusion.base =
      U.1 :=
  Classical.choose_spec U.property

/-- An ambient Hecke element taking the selected component to `U`. -/
noncomputable def translatingElement
    (H : Va3TargetComponentStabilizerData D E C)
    (U : H.OrbitComponent) : H.ambientGroup :=
  Classical.choose (H.component_transitive
    (representedComponent (D := D) (E := E) (C := C) H U))

theorem translatingElement_range
    (H : Va3TargetComponentStabilizerData D E C)
    (U : H.OrbitComponent) :
    Set.range
        (C.targetComponentOverBase.inclusion ≫
          (H.ambientGenericAction
            (translatingElement (D := D) (E := E) (C := C) H U)).toHom).base =
      U.1 := by
  unfold translatingElement
  rw [Classical.choose_spec
    (H.component_transitive
      (representedComponent (D := D) (E := E) (C := C) H U))]
  exact representedComponent_range (D := D) (E := E) (C := C) H U

/-- The selected component included into the ambient Shimura variety after
translation to the component range `U`. -/
noncomputable def orbitMap
    (H : Va3TargetComponentStabilizerData D E C)
    (U : H.OrbitComponent) :
    C.targetComponentOverBase.carrier ⟶
      D.targetGenericShimuraVariety.carrier :=
  C.targetComponentOverBase.inclusion ≫
    (H.ambientGenericAction
      (translatingElement (D := D) (E := E) (C := C) H U)).toHom

theorem orbitMap_range
    (H : Va3TargetComponentStabilizerData D E C)
    (U : H.OrbitComponent) :
    Set.range (orbitMap (D := D) (E := E) (C := C) H U).base = U.1 :=
  translatingElement_range (D := D) (E := E) (C := C) H U

/-- Every translated component remains over the target reflex field because
the ambient Hecke action is an automorphism over that field. -/
@[reassoc (attr := simp)]
theorem orbitMap_over
    (H : Va3TargetComponentStabilizerData D E C)
    (U : H.OrbitComponent) :
    orbitMap (D := D) (E := E) (C := C) H U ≫
        D.targetGenericShimuraVariety.structureMorphism =
      C.targetComponentOverBase.inclusion ≫
        D.targetGenericShimuraVariety.structureMorphism := by
  simp [orbitMap]

instance orbitMap_isOpenImmersion
    (H : Va3TargetComponentStabilizerData D E C)
    (U : H.OrbitComponent) :
    IsOpenImmersion (orbitMap (D := D) (E := E) (C := C) H U) := by
  change IsOpenImmersion
    (C.targetComponentOverBase.inclusion ≫
      (FiniteLevel.AutOver.toIso
        (H.ambientGenericAction
          (translatingElement (D := D) (E := E) (C := C) H U))).hom)
  infer_instance

/-- Distinct component ranges give disjoint Hecke translates. -/
theorem orbitMap_ranges_pairwise
    (H : Va3TargetComponentStabilizerData D E C) :
    Pairwise fun U V : H.OrbitComponent =>
      Disjoint
        (Set.range (orbitMap (D := D) (E := E) (C := C) H U).base)
        (Set.range (orbitMap (D := D) (E := E) (C := C) H V).base) := by
  intro U V hUV
  rw [orbitMap_range (D := D) (E := E) (C := C) H U,
    orbitMap_range (D := D) (E := E) (C := C) H V]
  rw [← representedComponent_range (D := D) (E := E) (C := C) H U,
    ← representedComponent_range (D := D) (E := E) (C := C) H V]
  rw [(representedComponent
        (D := D) (E := E) (C := C) H U).range_eq_connectedComponent,
    (representedComponent
        (D := D) (E := E) (C := C) H V).range_eq_connectedComponent]
  apply connectedComponent_disjoint
  intro hcomponents
  apply hUV
  apply Subtype.ext
  rw [← representedComponent_range (D := D) (E := E) (C := C) H U,
    ← representedComponent_range (D := D) (E := E) (C := C) H V,
    (representedComponent
        (D := D) (E := E) (C := C) H U).range_eq_connectedComponent,
    (representedComponent
        (D := D) (E := E) (C := C) H V).range_eq_connectedComponent,
    hcomponents]

/-- The translated selected components cover the target generic Shimura
variety. -/
theorem iUnion_orbitMap_range
    (H : Va3TargetComponentStabilizerData D E C) :
    (⋃ U : H.OrbitComponent,
      Set.range (orbitMap (D := D) (E := E) (C := C) H U).base) =
        Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro x
  obtain ⟨C', hx⟩ := H.component_cover x
  let U : H.OrbitComponent :=
    ⟨Set.range C'.inclusion.base, C', rfl⟩
  apply Set.mem_iUnion.2
  refine ⟨U, ?_⟩
  rwa [orbitMap_range (D := D) (E := E) (C := C) H U]

/-- The coproduct of all distinct Hecke translates of the selected generic
component, mapped to the ambient target Shimura variety. -/
noncomputable def componentInductionMap
    (H : Va3TargetComponentStabilizerData D E C) :
    (∐ fun _ : H.OrbitComponent => C.targetComponentOverBase.carrier) ⟶
      D.targetGenericShimuraVariety.carrier :=
  Limits.Sigma.desc (orbitMap (D := D) (E := E) (C := C) H)

/-- The component-induction map is a morphism over the target reflex field. -/
@[reassoc (attr := simp)]
theorem componentInductionMap_over
    (H : Va3TargetComponentStabilizerData D E C) :
    componentInductionMap (D := D) (E := E) (C := C) H ≫
        D.targetGenericShimuraVariety.structureMorphism =
      Limits.Sigma.desc (fun _ : H.OrbitComponent =>
        C.targetComponentOverBase.inclusion ≫
          D.targetGenericShimuraVariety.structureMorphism) := by
  apply Limits.Sigma.hom_ext _ _ fun U => ?_
  simp [componentInductionMap]

instance componentInductionMap_isOpenImmersion
    (H : Va3TargetComponentStabilizerData D E C) :
    IsOpenImmersion
      (componentInductionMap (D := D) (E := E) (C := C) H) := by
  apply isOpenImmersion_sigmaDesc
  exact orbitMap_ranges_pairwise (D := D) (E := E) (C := C) H

instance componentInductionMap_surjective
    (H : Va3TargetComponentStabilizerData D E C) :
    Surjective (componentInductionMap (D := D) (E := E) (C := C) H) :=
  Surjective.sigmaDesc_of_union_range_eq_univ
    (iUnion_orbitMap_range (D := D) (E := E) (C := C) H)

/-- **Va3 Lemma 3.3.2 at scheme level.**  The full target generic Shimura
variety is the disjoint union of the ambient Hecke translates of one selected
connected component. -/
instance componentInductionMap_isIso
    (H : Va3TargetComponentStabilizerData D E C) :
    IsIso (componentInductionMap (D := D) (E := E) (C := C) H) :=
  (isIso_iff_isOpenImmersion_and_surjective
    (componentInductionMap (D := D) (E := E) (C := C) H)).2
      ⟨inferInstance, inferInstance⟩

end Va3TargetComponentStabilizerData

namespace ICMGeometry

/-! Base change of the component-induction coproduct.  The proof uses the
pulled-back canonical disjoint open cover, rather than identifying fibre
product points with pairs of points (which is false for schemes). -/

variable {ι : Type} {S₀ T₀ : Scheme.{0}}
  (X₀ : ι → Scheme.{0}) (f₀ : ∀ i, X₀ i ⟶ S₀) (g₀ : T₀ ⟶ S₀)

noncomputable def sigmaPullbackCover :
    (Limits.pullback (Limits.Sigma.desc f₀) g₀).OpenCover :=
  Scheme.Pullback.openCoverOfLeft (sigmaOpenCover X₀)
    (Limits.Sigma.desc f₀) g₀

noncomputable def sigmaPullbackCoverDesc :
    (∐ fun i => (sigmaPullbackCover X₀ f₀ g₀).X i) ⟶
      Limits.pullback (Limits.Sigma.desc f₀) g₀ :=
  Limits.Sigma.desc fun i => (sigmaPullbackCover X₀ f₀ g₀).f i

@[reassoc (attr := simp)]
theorem sigma_ι_sigmaPullbackCoverDesc (i : ι) :
    Limits.Sigma.ι (fun i => (sigmaPullbackCover X₀ f₀ g₀).X i) i ≫
        sigmaPullbackCoverDesc X₀ f₀ g₀ =
      (sigmaPullbackCover X₀ f₀ g₀).f i := by
  exact Limits.Sigma.ι_desc _ _

theorem sigmaPullbackCoverMap_ranges_pairwise :
    Pairwise fun i j : ι =>
      Disjoint (Set.range ((sigmaPullbackCover X₀ f₀ g₀).f i).base)
        (Set.range ((sigmaPullbackCover X₀ f₀ g₀).f j).base) := by
  intro i j hij
  refine Set.disjoint_left.2 ?_
  rintro z ⟨x, rfl⟩ ⟨y, hy⟩
  have hfst := congrArg
    (Limits.pullback.fst (Limits.Sigma.desc f₀) g₀).base hy
  have hsigma :
      Limits.Sigma.ι X₀ i
          (Limits.pullback.fst
            (Limits.Sigma.ι X₀ i ≫ Limits.Sigma.desc f₀) g₀ x) =
        Limits.Sigma.ι X₀ j
          (Limits.pullback.fst
            (Limits.Sigma.ι X₀ j ≫ Limits.Sigma.desc f₀) g₀ y) := by
    simpa only [sigmaPullbackCover, Scheme.Pullback.openCoverOfLeft_f,
      ← Scheme.Hom.comp_apply, Limits.pullback.lift_fst] using hfst.symm
  have hmk := (sigmaι_eq_iff X₀ i j _ _).mp hsigma
  exact hij (congrArg Sigma.fst hmk)

instance sigmaPullbackCoverDesc_isOpenImmersion :
    IsOpenImmersion (sigmaPullbackCoverDesc X₀ f₀ g₀) := by
  apply isOpenImmersion_sigmaDesc
  exact sigmaPullbackCoverMap_ranges_pairwise X₀ f₀ g₀

instance sigmaPullbackCoverDesc_surjective :
    Surjective (sigmaPullbackCoverDesc X₀ f₀ g₀) :=
  Surjective.sigmaDesc_of_union_range_eq_univ
    (sigmaPullbackCover X₀ f₀ g₀).iUnion_range

instance sigmaPullbackCoverDesc_isIso :
    IsIso (sigmaPullbackCoverDesc X₀ f₀ g₀) :=
  (isIso_iff_isOpenImmersion_and_surjective
    (sigmaPullbackCoverDesc X₀ f₀ g₀)).2 ⟨inferInstance, inferInstance⟩

noncomputable def sigmaPullbackComponentIso (i : ι) :
    Limits.pullback (f₀ i) g₀ ≅ (sigmaPullbackCover X₀ f₀ g₀).X i where
  hom := Limits.pullback.map (f₀ i) g₀
    (Limits.Sigma.ι X₀ i ≫ Limits.Sigma.desc f₀) g₀
    (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp)
  inv := Limits.pullback.map
    (Limits.Sigma.ι X₀ i ≫ Limits.Sigma.desc f₀) g₀
    (f₀ i) g₀ (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp)
  hom_inv_id := by
    apply Limits.pullback.hom_ext <;> simp
  inv_hom_id := by
    apply Limits.pullback.hom_ext <;> simp

@[reassoc (attr := simp)]
theorem sigmaPullbackComponentIso_hom_snd (i : ι) :
    (sigmaPullbackComponentIso X₀ f₀ g₀ i).hom ≫
        Limits.pullback.snd
          (Limits.Sigma.ι X₀ i ≫ Limits.Sigma.desc f₀) g₀ =
      Limits.pullback.snd (f₀ i) g₀ := by
  simp [sigmaPullbackComponentIso]

@[reassoc (attr := simp)]
theorem sigmaPullbackCoverMap_snd (i : ι) :
    (sigmaPullbackCover X₀ f₀ g₀).f i ≫
        Limits.pullback.snd (Limits.Sigma.desc f₀) g₀ =
      Limits.pullback.snd
        (Limits.Sigma.ι X₀ i ≫ Limits.Sigma.desc f₀) g₀ := by
  simp [sigmaPullbackCover]

/-- Base change distributes over the arbitrary coproduct indexing the Hecke
translates. -/
noncomputable def sigmaPullbackIso :
    (∐ fun i => Limits.pullback (f₀ i) g₀) ≅
      Limits.pullback (Limits.Sigma.desc f₀) g₀ :=
  Limits.Sigma.mapIso (sigmaPullbackComponentIso X₀ f₀ g₀) ≪≫
    asIso (sigmaPullbackCoverDesc X₀ f₀ g₀)

/-- The coproduct/base-change isomorphism respects the projection to the new
base. -/
@[reassoc (attr := simp)]
theorem sigmaPullbackIso_hom_snd :
    (sigmaPullbackIso X₀ f₀ g₀).hom ≫
        Limits.pullback.snd (Limits.Sigma.desc f₀) g₀ =
      Limits.Sigma.desc (fun i => Limits.pullback.snd (f₀ i) g₀) := by
  apply Limits.Sigma.hom_ext _ _ fun i => ?_
  simp [sigmaPullbackIso, sigmaPullbackCoverDesc, sigmaPullbackCover]
  change (sigmaPullbackComponentIso X₀ f₀ g₀ i).hom ≫
      Limits.Sigma.ι (fun i => (sigmaPullbackCover X₀ f₀ g₀).X i) i ≫
        sigmaPullbackCoverDesc X₀ f₀ g₀ ≫
          Limits.pullback.snd (Limits.Sigma.desc f₀) g₀ =
    Limits.pullback.snd (f₀ i) g₀
  rw [sigma_ι_sigmaPullbackCoverDesc_assoc,
    sigmaPullbackCoverMap_snd,
    sigmaPullbackComponentIso_hom_snd]

/-! The following construction is the EP argument implicit in Va3 3.2.3(1):
an action on the generic fibre of a smooth model with EP extends uniquely to
the integral model, and EP uniqueness supplies the group laws. -/

variable {O : Type u} [CommRing O]
  (T : HealthyRegularTestClass O) {M : Scheme.{u}}
  (f : M ⟶ baseScheme O) (hsm : Smooth f)
  (hep : HasExtensionProperty T f)
  {Gamma : Type v} [Group Gamma]
  (rho : FiniteLevel.HeckeAction Gamma (genericFibreStruct f))

/-- The unique EP extension of one generic Hecke automorphism. -/
noncomputable def extendedActionMap (gamma : Gamma) :
    {a : M ⟶ M // a ≫ f = f} :=
  Classical.choose (hep f (T.healthy_of_smooth f hsm)
    (rho gamma).toHom (FiniteLevel.AutOver.toHom_over (rho gamma)))

/-- The EP extension has the prescribed generic restriction. -/
theorem extendedActionMap_generic (gamma : Gamma) :
    genericFibreMap (extendedActionMap T f hsm hep rho gamma).1
        (extendedActionMap T f hsm hep rho gamma).2 =
      (rho gamma).toHom :=
  (Classical.choose_spec (hep f (T.healthy_of_smooth f hsm)
    (rho gamma).toHom (FiniteLevel.AutOver.toHom_over (rho gamma)))).1

/-- EP uniqueness promotes the generic neutral law to the integral model. -/
theorem extendedActionMap_one :
    (extendedActionMap T f hsm hep rho 1).1 = 𝟙 M := by
  apply hep.hom_ext (T.healthy_of_smooth f hsm)
    (extendedActionMap T f hsm hep rho 1).2 (Category.id_comp f)
  rw [extendedActionMap_generic, genericFibreMap_id]
  simp

/-- EP uniqueness promotes the generic multiplication law to the integral
model.  The displayed order is induced by multiplication in `AutOver`. -/
theorem extendedActionMap_mul (sigma tau : Gamma) :
    (extendedActionMap T f hsm hep rho (sigma * tau)).1 =
      (extendedActionMap T f hsm hep rho tau).1 ≫
        (extendedActionMap T f hsm hep rho sigma).1 := by
  let aSigma := extendedActionMap T f hsm hep rho sigma
  let aTau := extendedActionMap T f hsm hep rho tau
  have hcomp : (aTau.1 ≫ aSigma.1) ≫ f = f := by
    rw [Category.assoc, aSigma.2, aTau.2]
  apply hep.hom_ext (T.healthy_of_smooth f hsm)
    (extendedActionMap T f hsm hep rho (sigma * tau)).2 hcomp
  rw [extendedActionMap_generic,
    genericFibreMap_comp aTau.1 aTau.2 aSigma.1 aSigma.2,
    extendedActionMap_generic, extendedActionMap_generic]
  simp

/-- Each extended Hecke map is an actual automorphism, with inverse obtained
by extending the inverse generic element. -/
noncomputable def extendedActionAut (gamma : Gamma) :
    FiniteLevel.AutOver f := by
  let e : M ≅ M :=
    { hom := (extendedActionMap T f hsm hep rho gamma).1
      inv := (extendedActionMap T f hsm hep rho gamma⁻¹).1
      hom_inv_id := by
        simpa [extendedActionMap_one] using
          (extendedActionMap_mul T f hsm hep rho gamma⁻¹ gamma).symm
      inv_hom_id := by
        simpa [extendedActionMap_one] using
          (extendedActionMap_mul T f hsm hep rho gamma gamma⁻¹).symm }
  exact Over.isoMk e (extendedActionMap T f hsm hep rho gamma).2

@[simp]
theorem extendedActionAut_toHom (gamma : Gamma) :
    (extendedActionAut T f hsm hep rho gamma).toHom =
      (extendedActionMap T f hsm hep rho gamma).1 := rfl

/-- **A generic Hecke action extends uniquely to a smooth model with EP.** -/
noncomputable def extendGenericAction :
    FiniteLevel.HeckeAction Gamma f where
  toFun := extendedActionAut T f hsm hep rho
  map_one' := by
    apply FiniteLevel.AutOver.toHom_injective
    simp [extendedActionMap_one]
  map_mul' sigma tau := by
    apply FiniteLevel.AutOver.toHom_injective
    simp [extendedActionMap_mul]

/-- The extended integral action restricts to the original generic action. -/
theorem extendGenericAction_generic (gamma : Gamma) :
    genericFibreMap (extendGenericAction T f hsm hep rho gamma).toHom
        (FiniteLevel.AutOver.toHom_over
          (extendGenericAction T f hsm hep rho gamma)) =
      (rho gamma).toHom :=
  extendedActionMap_generic T f hsm hep rho gamma

end ICMGeometry

/-- **The actual integral source component `C''_p` in Va3 Lemma 6.2.3.**

The concrete ICM predicate identifies the generic fibre of the whole source
model, but its deliberately smaller carrier does not choose prime-to-`p`
connected components.  Vasiu explicitly chooses such an open-and-closed
component `C'_p` and extends it to the finite Galois base as `C''_p` at line
4712.  This structure adds precisely that missing mathematical object:

* a genuine represented connected component of the actual source model;
* an actual identification of the whole generic fibre with the actual
  scalar-extended auxiliary Shimura variety;
* an actual identification of the component generic fibre with the selected
  Shimura component;
* the equation saying that the latter is the restriction of the former.

It contains no Galois action, cocycle, affine-orbit hypothesis, effective
descent, open target component, EP transfer, or target-ICM conclusion. -/
structure Va3SourceIntegralComponent
    {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (C : Va3GenericComponentComparison D E) where
  /-- The actual component `C''_p` of the source model over the Galois base. -/
  sourceComponent : SchemeConnectedComponent E.sourceModel.carrier
  /-- The actual generic-fibre identification of the base-changed source ICM
  with the scalar-extended auxiliary Shimura variety. -/
  ambientGenericIso :
    ICMGeometry.genericFibre E.sourceModel.structureMorphism ≅
      E.coverGenericOverExtension
  /-- The ambient identification is over the actual Galois fraction field. -/
  ambientGenericIso_over :
    ambientGenericIso.hom ≫ E.coverGenericOverExtensionStruct =
      ICMGeometry.genericFibreStruct E.sourceModel.structureMorphism
  /-- The generic fibre of `C''_p` is the selected auxiliary Shimura
  connected component. -/
  genericIso :
    ICMGeometry.genericFibre
        (E.sourceComponentStructure sourceComponent) ≅
      C.coverComponent.carrier
  /-- The component identification is the restriction of the displayed
  ambient generic-fibre identification. -/
  genericIso_ambient :
    genericIso.hom ≫ C.coverComponent.inclusion =
      ICMGeometry.genericFibreMap sourceComponent.inclusion (by rfl) ≫
        ambientGenericIso.hom
  /-- **The selected component is smooth of finite type** over the Galois base (iteration 4,
  T2b: an explicit input).  The source model is now the all-level object, which is not of
  finite type; in Va3 6.2.3 finite type and smoothness belong to the compact quotient
  `𝒞_p/ℋ₀`, not to `𝒞_p`.  Moving these consumers to the compact quotient is the next step. -/
  sourceComponent_smooth : Smooth (E.sourceComponentStructure sourceComponent)

namespace Va3GenericComponentComparison

variable {B : ModelGeometryBoundary.{v} S}
  {D : CorrectedPreabelianTransferData p hp S Lb B}
  {E : Va3FiniteGaloisBase D.targetPrime.localRing}

/-- Transport an actual group action across an actual isomorphism over the
same base. -/
noncomputable def transportAction {T X Y : Scheme.{0}} {fX : X ⟶ T}
    {fY : Y ⟶ T} {G : Type w} [Group G]
    (e : X ≅ Y) (he : e.hom ≫ fY = fX)
    (ρ : FiniteLevel.HeckeAction G fX) :
    FiniteLevel.HeckeAction G fY :=
  ((Aut.autMulEquivOfIso (Over.isoMk e he)).toMonoidHom.comp ρ)

@[simp]
theorem transportAction_toHom {T X Y : Scheme.{0}} {fX : X ⟶ T}
    {fY : Y ⟶ T} {G : Type w} [Group G]
    (e : X ≅ Y) (he : e.hom ≫ fY = fX)
    (ρ : FiniteLevel.HeckeAction G fX) (σ : G) :
    (transportAction e he ρ σ).toHom =
      e.inv ≫ (ρ σ).toHom ≫ e.hom := by
  rfl

/-- Semilinearity is preserved when an action is transported through an
isomorphism over the extension field. -/
theorem transportAction_semilinear {T L X Y : Scheme.{0}}
    {sX : X ⟶ L} {sY : Y ⟶ L} {l : L ⟶ T}
    {G : Type w} [Group G]
    (e : X ≅ Y) (he : e.hom ≫ sY = sX)
    (heK : e.hom ≫ (sY ≫ l) = sX ≫ l)
    (ρ : FiniteLevel.HeckeAction G (sX ≫ l))
    (b : G → FiniteLevel.AutOver l)
    (hρ : ∀ σ : G, (ρ σ).toHom ≫ sX = sX ≫ (b σ).toHom)
    (σ : G) :
    (transportAction e heK ρ σ).toHom ≫ sY =
      sY ≫ (b σ).toHom := by
  have heInv : e.inv ≫ sX = sY := by
    rw [← he, Iso.inv_hom_id_assoc]
  rw [transportAction_toHom]
  simp only [Category.assoc, he]
  rw [hρ σ, ← Category.assoc, heInv]

/-- The scalar-extended target component carries the canonical Galois action
coming from the actual action on the extension field. -/
noncomputable def targetAction (C : Va3GenericComponentComparison D E) :
    FiniteLevel.HeckeAction E.group
      (C.targetComponent.inclusion ≫ E.targetGenericOverExtensionStruct ≫
        E.base.genericMap) := by
  let xK := C.targetComponentOverBase.inclusion ≫
    D.targetGenericShimuraVariety.structureMorphism
  have he : C.targetComponentBaseChangeIso.hom ≫
        (C.targetComponent.inclusion ≫
          E.targetGenericOverExtensionStruct ≫ E.base.genericMap) =
      Limits.pullback.snd xK E.base.genericMap ≫ E.base.genericMap := by
    simp only [← Category.assoc]
    rw [C.targetComponentBaseChangeIso_commutes]
    rw [E.targetComponentOverExtensionMap_snd]
  exact transportAction C.targetComponentBaseChangeIso he
    (E.genericBaseChangeAction xK)

/-- The constructed target-component action is semilinear over the actual
Galois action on the extension fraction field. -/
theorem targetAction_semilinear (C : Va3GenericComponentComparison D E)
    (σ : E.group) :
    (C.targetAction σ).toHom ≫ C.targetComponent.inclusion ≫
        E.targetGenericOverExtensionStruct =
      C.targetComponent.inclusion ≫ E.targetGenericOverExtensionStruct ≫
        (E.genericAction σ).toHom := by
  let xK := C.targetComponentOverBase.inclusion ≫
    D.targetGenericShimuraVariety.structureMorphism
  have he : C.targetComponentBaseChangeIso.hom ≫
        (C.targetComponent.inclusion ≫ E.targetGenericOverExtensionStruct) =
      Limits.pullback.snd xK E.base.genericMap := by
    simp only [← Category.assoc]
    rw [C.targetComponentBaseChangeIso_commutes,
      E.targetComponentOverExtensionMap_snd]
  have heK : C.targetComponentBaseChangeIso.hom ≫
        ((C.targetComponent.inclusion ≫ E.targetGenericOverExtensionStruct) ≫
          E.base.genericMap) =
      Limits.pullback.snd xK E.base.genericMap ≫ E.base.genericMap := by
    rw [← Category.assoc, he]
  simpa only [targetAction] using
    (transportAction_semilinear C.targetComponentBaseChangeIso he heK
      (E.genericBaseChangeAction xK) E.genericAction
      (fun τ => E.genericBaseChangeAction_toHom_snd xK τ) σ)

/-- Transporting once more through the actual finite Shimura comparison gives
the canonical generic Galois action on the auxiliary cover component.  This
constructs the generic action used before EP in Va3 6.2.3; it is not an
integral descent datum or an effectivity conclusion. -/
noncomputable def coverAction (C : Va3GenericComponentComparison D E) :
    FiniteLevel.HeckeAction E.group
      (C.coverComponent.inclusion ≫ E.coverGenericOverExtensionStruct ≫
        E.base.genericMap) := by
  have he : C.comparison.iso.hom ≫
        (C.coverComponent.inclusion ≫ E.coverGenericOverExtensionStruct ≫
          E.base.genericMap) =
      C.targetComponent.inclusion ≫ E.targetGenericOverExtensionStruct ≫
        E.base.genericMap := by
    simp only [← Category.assoc]
    rw [C.comparison.commutes]
    simp only [Category.assoc]
    rw [← Category.assoc E.genericComparisonOverExtension
      E.coverGenericOverExtensionStruct E.base.genericMap,
      E.genericComparisonOverExtension_commutes]
  exact transportAction C.comparison.iso he C.targetAction

/-- The generic cover-component action transported through the finite Shimura
comparison is semilinear.  Together with the fact that `coverAction` is a
group homomorphism, this supplies the identity and cocycle laws before any
integral EP extension or Mumford effectivity is invoked. -/
theorem coverAction_semilinear (C : Va3GenericComponentComparison D E)
    (σ : E.group) :
    (C.coverAction σ).toHom ≫ C.coverComponent.inclusion ≫
        E.coverGenericOverExtensionStruct =
      C.coverComponent.inclusion ≫ E.coverGenericOverExtensionStruct ≫
        (E.genericAction σ).toHom := by
  have he : C.comparison.iso.hom ≫
        (C.coverComponent.inclusion ≫ E.coverGenericOverExtensionStruct) =
      C.targetComponent.inclusion ≫ E.targetGenericOverExtensionStruct := by
    simp only [← Category.assoc]
    rw [C.comparison.commutes]
    simp only [Category.assoc]
    rw [E.genericComparisonOverExtension_commutes]
  have heK : C.comparison.iso.hom ≫
        ((C.coverComponent.inclusion ≫ E.coverGenericOverExtensionStruct) ≫
          E.base.genericMap) =
      (C.targetComponent.inclusion ≫ E.targetGenericOverExtensionStruct) ≫
        E.base.genericMap := by
    rw [← Category.assoc, he]
  simpa only [coverAction] using
    (transportAction_semilinear C.comparison.iso he heK C.targetAction
      E.genericAction C.targetAction_semilinear σ)

/-- The selected component comparison is a morphism over the fraction field
of the Galois base: composing with the cover structure morphism gives the
target structure morphism. -/
@[reassoc]
theorem comparison_iso_hom_struct (C : Va3GenericComponentComparison D E) :
    C.comparison.iso.hom ≫ C.coverComponent.inclusion ≫
        E.coverGenericOverExtensionStruct =
      C.targetComponent.inclusion ≫ E.targetGenericOverExtensionStruct := by
  rw [← Category.assoc, C.comparison.commutes, Category.assoc,
    E.genericComparisonOverExtension_commutes]

/-- The inverse comparison is likewise a morphism over that field. -/
@[reassoc]
theorem comparison_iso_inv_struct (C : Va3GenericComponentComparison D E) :
    C.comparison.iso.inv ≫ C.targetComponent.inclusion ≫
        E.targetGenericOverExtensionStruct =
      C.coverComponent.inclusion ≫ E.coverGenericOverExtensionStruct := by
  rw [← C.comparison_iso_hom_struct, ← Category.assoc, Iso.inv_hom_id,
    Category.id_comp]

/-- **Va3's `K₀`-level component identification.**

Va3, Lemma 6.2.3 identifies components after extension to `K₀`, not after
extension to the reflex-generated Galois field.  Since the identification
carried by `comparison` is defined over the fraction field of the Galois base
and `K₀` is a base over that field, it base-changes: the selected target and
cover components become isomorphic over `K₀`.  Hence the source's `K₀`-level
statement is a consequence of the carried datum, and the two bases stay
distinct: nothing here identifies `K₀` with the Galois extension. -/
noncomputable def comparisonOverK0 (C : Va3GenericComponentComparison D E) :
    C.comparisonBase.pullbackAlong
        (C.targetComponent.inclusion ≫ E.targetGenericOverExtensionStruct) ≅
      C.comparisonBase.pullbackAlong
        (C.coverComponent.inclusion ≫ E.coverGenericOverExtensionStruct) where
  hom := Limits.pullback.lift
    (Limits.pullback.fst
      (C.targetComponent.inclusion ≫ E.targetGenericOverExtensionStruct)
      C.comparisonBase.toGenericBase ≫ C.comparison.iso.hom)
    (Limits.pullback.snd
      (C.targetComponent.inclusion ≫ E.targetGenericOverExtensionStruct)
      C.comparisonBase.toGenericBase)
    (by
      rw [Category.assoc, C.comparison_iso_hom_struct]
      exact Limits.pullback.condition)
  inv := Limits.pullback.lift
    (Limits.pullback.fst
      (C.coverComponent.inclusion ≫ E.coverGenericOverExtensionStruct)
      C.comparisonBase.toGenericBase ≫ C.comparison.iso.inv)
    (Limits.pullback.snd
      (C.coverComponent.inclusion ≫ E.coverGenericOverExtensionStruct)
      C.comparisonBase.toGenericBase)
    (by
      rw [Category.assoc, C.comparison_iso_inv_struct]
      exact Limits.pullback.condition)
  hom_inv_id := by apply Limits.pullback.hom_ext <;> simp
  inv_hom_id := by apply Limits.pullback.hom_ext <;> simp

/-- The `K₀`-level identification is an identification over `Spec K₀`. -/
@[reassoc (attr := simp)]
theorem comparisonOverK0_hom_structMap
    (C : Va3GenericComponentComparison D E) :
    C.comparisonOverK0.hom ≫ C.comparisonBase.structMap
        (C.coverComponent.inclusion ≫ E.coverGenericOverExtensionStruct) =
      C.comparisonBase.structMap
        (C.targetComponent.inclusion ≫ E.targetGenericOverExtensionStruct) :=
  Limits.pullback.lift_snd _ _ _

/-- The `K₀`-level identification is the base change of the selected
component comparison. -/
@[reassoc (attr := simp)]
theorem comparisonOverK0_hom_fst (C : Va3GenericComponentComparison D E) :
    C.comparisonOverK0.hom ≫ Limits.pullback.fst
        (C.coverComponent.inclusion ≫ E.coverGenericOverExtensionStruct)
        C.comparisonBase.toGenericBase =
      Limits.pullback.fst
          (C.targetComponent.inclusion ≫ E.targetGenericOverExtensionStruct)
          C.comparisonBase.toGenericBase ≫
        C.comparison.iso.hom :=
  Limits.pullback.lift_fst _ _ _

end Va3GenericComponentComparison

namespace Va3SourceIntegralComponent

variable {B : ModelGeometryBoundary.{v} S}
  {D : CorrectedPreabelianTransferData p hp S Lb B}
  {E : Va3FiniteGaloisBase D.targetPrime.localRing}
  {C : Va3GenericComponentComparison D E}

/-- The component generic-fibre identification is automatically an
isomorphism over the actual Galois fraction field.  This is derived from the
ambient restriction equation; it is not another field of the source
component carrier. -/
theorem genericIso_over (I : Va3SourceIntegralComponent D E C) :
    I.genericIso.hom ≫ C.coverComponent.inclusion ≫
        E.coverGenericOverExtensionStruct =
      ICMGeometry.genericFibreStruct
        (E.sourceComponentStructure I.sourceComponent) := by
  rw [← Category.assoc, I.genericIso_ambient, Category.assoc,
    I.ambientGenericIso_over]
  exact ICMGeometry.genericFibreMap_struct I.sourceComponent.inclusion (by rfl)

/-- The inverse component identification is likewise over the actual Galois
fraction field. -/
theorem genericIso_inv_over (I : Va3SourceIntegralComponent D E C) :
    I.genericIso.inv ≫
        ICMGeometry.genericFibreStruct
          (E.sourceComponentStructure I.sourceComponent) =
      C.coverComponent.inclusion ≫ E.coverGenericOverExtensionStruct := by
  rw [← I.genericIso_over]
  simp

/-- **The selected source component inherits the extension property.**

Extend a generic morphism first to the ambient source ICM.  Its generic
restriction lands in `C''_p`; density of the generic fibre of a healthy test
scheme and closedness of the component then force the entire extension to
land there.  Uniqueness follows from ambient EP after composing with the
component inclusion.  This is the componentwise EP argument used in Va3,
Lemma 6.2.3 before Galois descent. -/
theorem sourceComponent_extensionProperty
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData) :
    ICMGeometry.HasExtensionProperty A.testClass
      (E.sourceComponentStructure I.sourceComponent) := by
  intro Y fY hY u hu
  let i := I.sourceComponent.inclusion
  let fC := E.sourceComponentStructure I.sourceComponent
  let fM := E.sourceModel.structureMorphism
  have hi : i ≫ fM = fC := rfl
  let uM := u ≫ ICMGeometry.genericFibreMap i hi
  have huM : uM ≫ ICMGeometry.genericFibreStruct fM =
      ICMGeometry.genericFibreStruct fY := by
    simp only [uM, Category.assoc, ICMGeometry.genericFibreMap_struct]
    exact hu
  obtain ⟨v, hv, hvu⟩ :=
    (E.sourceModel_extensionProperty A).exists_extension fY hY uM huM
  have hgeneric : ICMGeometry.genericFibreProj fY ≫ v =
      u ≫ ICMGeometry.genericFibreProj fC ≫ i := by
    calc
      ICMGeometry.genericFibreProj fY ≫ v =
          ICMGeometry.genericFibreMap v hv ≫
            ICMGeometry.genericFibreProj fM :=
        (ICMGeometry.genericFibreMap_proj v hv).symm
      _ = uM ≫ ICMGeometry.genericFibreProj fM := by rw [hvu]
      _ = u ≫ ICMGeometry.genericFibreProj fC ≫ i := by
        simp only [uM, Category.assoc,
          ICMGeometry.genericFibreMap_proj]
        rfl
  have hrange : Set.range v.base ⊆ Set.range i.base := by
    have hclosed : IsClosed (v.base ⁻¹' Set.range i.base) :=
      I.sourceComponent.range_isClopen.1.preimage v.continuous
    have hsub : Set.range (ICMGeometry.genericFibreProj fY).base ⊆
        v.base ⁻¹' Set.range i.base := by
      rintro _ ⟨z, rfl⟩
      refine ⟨ICMGeometry.genericFibreProj fC (u z), ?_⟩
      exact (congrArg (fun q => q.base z) hgeneric).symm
    have hclosure := closure_minimal hsub hclosed
    rintro _ ⟨y, rfl⟩
    exact hclosure (by
      rw [(A.genericFibre_dense fY hY).closure_range]
      trivial)
  let w : Y ⟶ I.sourceComponent.carrier :=
    IsOpenImmersion.lift i v hrange
  have hwi : w ≫ i = v := IsOpenImmersion.lift_fac i v hrange
  have hw : w ≫ fC = fY := by
    change (w ≫ i) ≫ fM = fY
    rw [hwi, hv]
  have hwu : ICMGeometry.genericFibreMap w hw = u := by
    apply ICMGeometry.genericFibre_hom_ext
    · apply (cancel_mono i).mp
      rw [ICMGeometry.genericFibreMap_proj, Category.assoc, hwi,
        hgeneric]
      simp only [Category.assoc]
    · rw [ICMGeometry.genericFibreMap_struct, hu]
  refine ⟨⟨w, hw⟩, hwu, ?_⟩
  rintro ⟨w', hw'⟩ hw'u
  apply Subtype.ext
  apply (cancel_mono i).mp
  have hw'M : (w' ≫ i) ≫ fM = fY := by
    rw [Category.assoc, hi, hw']
  have hwM : (w ≫ i) ≫ fM = fY := by
    rw [Category.assoc, hi, hw]
  apply (E.sourceModel_extensionProperty A).hom_ext hY hw'M hwM
  rw [ICMGeometry.genericFibreMap_comp w' hw' i hi,
    ICMGeometry.genericFibreMap_comp w hw i hi, hw'u, hwu]

/-- Transporting the already constructed canonical Shimura-component action
through the actual generic-fibre identification gives the Galois action on
the generic fibre of `C''_p`.  Its identity and cocycle laws are inherited
from an actual `HeckeAction`; no action law is supplied by the caller. -/
noncomputable def genericAction (I : Va3SourceIntegralComponent D E C) :
    FiniteLevel.HeckeAction E.group
      (ICMGeometry.genericFibreStruct
          (E.sourceComponentStructure I.sourceComponent) ≫
        E.base.genericMap) := by
  have he : I.genericIso.symm.hom ≫
        (ICMGeometry.genericFibreStruct
            (E.sourceComponentStructure I.sourceComponent) ≫
          E.base.genericMap) =
      (C.coverComponent.inclusion ≫ E.coverGenericOverExtensionStruct) ≫
        E.base.genericMap := by
    rw [Iso.symm_hom, ← Category.assoc, I.genericIso_inv_over]
  exact Va3GenericComponentComparison.transportAction I.genericIso.symm he
    C.coverAction

/-- The transported action is semilinear over the actual Galois action on
the extension fraction field.  This is the exact generic equation needed
before applying the source model's extension property. -/
theorem genericAction_semilinear (I : Va3SourceIntegralComponent D E C)
    (sigma : E.group) :
    (I.genericAction sigma).toHom ≫
        ICMGeometry.genericFibreStruct
          (E.sourceComponentStructure I.sourceComponent) =
      ICMGeometry.genericFibreStruct
          (E.sourceComponentStructure I.sourceComponent) ≫
        (E.genericAction sigma).toHom := by
  have he : I.genericIso.symm.hom ≫
        ICMGeometry.genericFibreStruct
          (E.sourceComponentStructure I.sourceComponent) =
      C.coverComponent.inclusion ≫ E.coverGenericOverExtensionStruct :=
    I.genericIso_inv_over
  have heK : I.genericIso.symm.hom ≫
        (ICMGeometry.genericFibreStruct
            (E.sourceComponentStructure I.sourceComponent) ≫
          E.base.genericMap) =
      (C.coverComponent.inclusion ≫ E.coverGenericOverExtensionStruct) ≫
        E.base.genericMap := by
    rw [← Category.assoc, he]
  simpa only [genericAction] using
    (Va3GenericComponentComparison.transportAction_semilinear
      I.genericIso.symm he heK C.coverAction E.genericAction
      C.coverAction_semilinear sigma)

/-- Reinterpret the semilinear automorphism of the ordinary generic fibre as
an honest morphism from the `sigma`-twisted generic fibre.  The preliminary
pullback isomorphism removes the inverse base action, so the composite is
linear over the extension fraction field. -/
noncomputable def genericSemilinearComponentMap
    (I : Va3SourceIntegralComponent D E C) (sigma : E.group) :
    ICMGeometry.genericFibre
        (E.twistedSourceComponentStructure I.sourceComponent sigma) ⟶
      ICMGeometry.genericFibre
        (E.sourceComponentStructure I.sourceComponent) :=
  (E.twistedGenericFibreIso I.sourceComponent sigma).hom ≫
    (I.genericAction sigma).toHom

/-- The reinterpreted generic action is an actual morphism over the extension
fraction field. -/
theorem genericSemilinearComponentMap_over
    (I : Va3SourceIntegralComponent D E C) (sigma : E.group) :
    I.genericSemilinearComponentMap sigma ≫
        ICMGeometry.genericFibreStruct
          (E.sourceComponentStructure I.sourceComponent) =
      ICMGeometry.genericFibreStruct
        (E.twistedSourceComponentStructure I.sourceComponent sigma) := by
  rw [genericSemilinearComponentMap, Category.assoc,
    I.genericAction_semilinear, ← Category.assoc,
    E.twistedGenericFibreIso_hom_struct]
  simp

/-- Compose the component action with the actual generic-fibre inclusion into
the whole source model.  This is the precise generic morphism to which Va3
applies the source model's extension property. -/
noncomputable def genericSemilinearMap
    (I : Va3SourceIntegralComponent D E C) (sigma : E.group) :
    ICMGeometry.genericFibre
        (E.twistedSourceComponentStructure I.sourceComponent sigma) ⟶
      ICMGeometry.genericFibre E.sourceModel.structureMorphism :=
  I.genericSemilinearComponentMap sigma ≫
    ICMGeometry.genericFibreMap I.sourceComponent.inclusion (by rfl)

/-- The generic morphism into the whole source model is over the extension
fraction field, exactly as required by `extendGenericSemilinearMap`. -/
theorem genericSemilinearMap_over
    (I : Va3SourceIntegralComponent D E C) (sigma : E.group) :
    I.genericSemilinearMap sigma ≫
        ICMGeometry.genericFibreStruct E.sourceModel.structureMorphism =
      ICMGeometry.genericFibreStruct
        (E.twistedSourceComponentStructure I.sourceComponent sigma) := by
  rw [genericSemilinearMap, Category.assoc,
    ICMGeometry.genericFibreMap_struct,
    I.genericSemilinearComponentMap_over]

/-- The actual projection of `C''_p` from the Galois scalar extension back to
the original auxiliary source model. -/
noncomputable def sourceProjection
    (I : Va3SourceIntegralComponent D E C) :
    I.sourceComponent.carrier ⟶ D.coverAllLevel.carrier :=
  I.sourceComponent.inclusion ≫
    ICMBaseChange.baseChangeProj E.sourceBase
      D.coverAllLevel.structureMorphism

/-- The projection back to the original source model is affine: the component
inclusion is closed, and the arithmetic base-change projection is affine. -/
theorem sourceProjection_isAffineHom
    (I : Va3SourceIntegralComponent D E C) :
    IsAffineHom I.sourceProjection := by
  letI : IsAffineHom I.sourceComponent.inclusion := by infer_instance
  letI : IsAffineHom
      (ICMBaseChange.baseChangeProj E.sourceBase
        D.coverAllLevel.structureMorphism) :=
    ICMBaseChange.isAffineHom_baseChangeProj E.sourceBase
      D.coverAllLevel.structureMorphism
  change IsAffineHom
    (I.sourceComponent.inclusion ≫
      ICMBaseChange.baseChangeProj E.sourceBase
        D.coverAllLevel.structureMorphism)
  infer_instance

/-- The selected component over the finite Galois base maps to the actual
target ambient model `M_{O_(v₂)}`.  Its first pullback coordinate is the
source normalization map `M₁ → M`; its second is the target-reflex base
coordinate. -/
noncomputable def toTargetAmbientOverExtension
    (I : Va3SourceIntegralComponent D E C) :
    I.sourceComponent.carrier ⟶ D.baseModelOverTargetPrime.carrier :=
  Limits.pullback.lift
    (I.sourceProjection ≫ D.coverAllLevelToBase)
    (I.sourceComponent.inclusion ≫ E.sourceModel.structureMorphism ≫
      E.base.baseMap)
    (by
      calc
        (I.sourceProjection ≫ D.coverAllLevelToBase) ≫
              D.baseModel.structureMorphism =
            I.sourceProjection ≫ D.coverAllLevel.structureMorphism := by
              rw [Category.assoc, D.coverAllLevelToBase_over]
        _ = (I.sourceComponent.inclusion ≫ E.sourceModel.structureMorphism) ≫
              E.sourceBase.baseMap := by
              simp only [sourceProjection, Category.assoc]
              rw [ICMBaseChange.baseChange_condition]
              rfl
        _ = (I.sourceComponent.inclusion ≫ E.sourceModel.structureMorphism ≫
              E.base.baseMap) ≫ D.arithmeticBaseMap.baseMap := rfl)

/-- Before mapping to the target ambient model, the selected source component
maps canonically to the target-prime base change of the Hodge-cover model. -/
noncomputable def toCoverModelOverTargetPrime
    (I : Va3SourceIntegralComponent D E C) :
    I.sourceComponent.carrier ⟶ D.coverAllLevelOverTargetPrime.carrier :=
  I.sourceComponent.inclusion ≫
    E.sourceModelToCoverModelOverTargetPrime

@[reassoc (attr := simp)]
theorem toCoverModelOverTargetPrime_fst
    (I : Va3SourceIntegralComponent D E C) :
    I.toCoverModelOverTargetPrime ≫
        Limits.pullback.fst D.coverAllLevel.structureMorphism
          D.arithmeticBaseMap.baseMap =
      I.sourceProjection := by
  rw [toCoverModelOverTargetPrime, Category.assoc,
    E.sourceModelToCoverModelOverTargetPrime_proj]
  rfl

@[reassoc (attr := simp)]
theorem toCoverModelOverTargetPrime_struct
    (I : Va3SourceIntegralComponent D E C) :
    I.toCoverModelOverTargetPrime ≫
        D.coverAllLevelOverTargetPrime.structureMorphism =
      I.sourceComponent.inclusion ≫ E.sourceModel.structureMorphism ≫
        E.base.baseMap := by
  rw [toCoverModelOverTargetPrime, Category.assoc,
    E.sourceModelToCoverModelOverTargetPrime_struct]

@[reassoc (attr := simp)]
theorem toTargetAmbientOverExtension_fst
    (I : Va3SourceIntegralComponent D E C) :
    I.toTargetAmbientOverExtension ≫
        Limits.pullback.fst D.baseModel.structureMorphism
          D.arithmeticBaseMap.baseMap =
      I.sourceProjection ≫ D.coverAllLevelToBase := by
  simp [toTargetAmbientOverExtension,
    CorrectedPreabelianTransferData.baseModelOverTargetPrime,
    IntegralModelScheme.baseChange,
    CorrectedPreabelianTransferData.arithmeticBaseMap]

@[reassoc (attr := simp)]
theorem toTargetAmbientOverExtension_struct
    (I : Va3SourceIntegralComponent D E C) :
    I.toTargetAmbientOverExtension ≫
        D.baseModelOverTargetPrime.structureMorphism =
      I.sourceComponent.inclusion ≫ E.sourceModel.structureMorphism ≫
        E.base.baseMap := by
  simp [toTargetAmbientOverExtension,
    CorrectedPreabelianTransferData.baseModelOverTargetPrime,
    IntegralModelScheme.baseChange]

/-- The component-to-ambient map is obtained by composing with the actual
base-changed Hodge-cover normalization. -/
theorem toCoverModelOverTargetPrime_comp_normalization
    (I : Va3SourceIntegralComponent D E C) :
    I.toCoverModelOverTargetPrime ≫
        D.coverAllLevelToBaseOverTargetPrime =
      I.toTargetAmbientOverExtension := by
  apply Limits.pullback.hom_ext
  · simp only [Category.assoc]
    rw [← D.coverAllLevelToBaseOverTargetPrime_isPullback.w]
    change (I.toCoverModelOverTargetPrime ≫
        Limits.pullback.fst D.coverAllLevel.structureMorphism
          D.arithmeticBaseMap.baseMap) ≫ D.coverAllLevelToBase =
      I.toTargetAmbientOverExtension ≫
        Limits.pullback.fst D.baseModel.structureMorphism
          D.arithmeticBaseMap.baseMap
    rw [I.toCoverModelOverTargetPrime_fst,
      I.toTargetAmbientOverExtension_fst]
  · simp only [Category.assoc,
      CorrectedPreabelianTransferData.coverAllLevelToBaseOverTargetPrime,
      Limits.pullback.lift_snd]
    change I.toCoverModelOverTargetPrime ≫
        D.coverAllLevelOverTargetPrime.structureMorphism =
      I.toTargetAmbientOverExtension ≫
        D.baseModelOverTargetPrime.structureMorphism
    rw [I.toCoverModelOverTargetPrime_struct,
      I.toTargetAmbientOverExtension_struct]

/-- The selected component maps integrally to the target-prime Hodge-cover
model: its inclusion in the scalar extension is closed, and the full
scalar-extension map is integral. -/
theorem toCoverModelOverTargetPrime_integral
    (I : Va3SourceIntegralComponent D E C) :
    IsIntegralHom I.toCoverModelOverTargetPrime := by
  letI : IsIntegralHom I.sourceComponent.inclusion := by infer_instance
  letI : IsIntegralHom E.sourceModelToCoverModelOverTargetPrime :=
    E.sourceModelToCoverModelOverTargetPrime_integral
  change IsIntegralHom
    (I.sourceComponent.inclusion ≫
      E.sourceModelToCoverModelOverTargetPrime)
  infer_instance

/-- The selected source component maps integrally to the target ambient model.
This is obtained from its integral map to the Hodge-cover base change and the
actual integral base-changed normalization morphism. -/
theorem toTargetAmbientOverExtension_integral
    (I : Va3SourceIntegralComponent D E C) :
    IsIntegralHom I.toTargetAmbientOverExtension := by
  rw [← I.toCoverModelOverTargetPrime_comp_normalization]
  letI : IsIntegralHom I.toCoverModelOverTargetPrime :=
    I.toCoverModelOverTargetPrime_integral
  letI : IsIntegralHom D.coverAllLevelToBaseOverTargetPrime :=
    D.coverAllLevelToBaseOverTargetPrime_integral
  infer_instance

/-- The source-component map lifts to the actual Galois scalar extension of
the target ambient model.  This is the map whose descent is the base change of
`descendedToAmbient`. -/
noncomputable def toTargetAmbientBaseChange
    (I : Va3SourceIntegralComponent D E C) :
    I.sourceComponent.carrier ⟶
      ICMBaseChange.baseChangeModel E.base
        D.baseModelOverTargetPrime.structureMorphism :=
  Limits.pullback.lift I.toTargetAmbientOverExtension
    (I.sourceComponent.inclusion ≫ E.sourceModel.structureMorphism)
    I.toTargetAmbientOverExtension_struct

@[reassoc (attr := simp)]
theorem toTargetAmbientBaseChange_proj
    (I : Va3SourceIntegralComponent D E C) :
    I.toTargetAmbientBaseChange ≫
        ICMBaseChange.baseChangeProj E.base
          D.baseModelOverTargetPrime.structureMorphism =
      I.toTargetAmbientOverExtension := by
  exact Limits.pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem toTargetAmbientBaseChange_struct
    (I : Va3SourceIntegralComponent D E C) :
    I.toTargetAmbientBaseChange ≫
        ICMBaseChange.baseChangeStruct E.base
          D.baseModelOverTargetPrime.structureMorphism =
      I.sourceComponent.inclusion ≫ E.sourceModel.structureMorphism := by
  exact Limits.pullback.lift_snd _ _ _

/-- The lifted component map is integral.  Its composite with the integral
finite-base projection is the already integral ambient map; separatedness of
that projection permits cancellation. -/
theorem toTargetAmbientBaseChange_integral
    (I : Va3SourceIntegralComponent D E C) :
    IsIntegralHom I.toTargetAmbientBaseChange := by
  letI : IsIntegralHom I.toTargetAmbientOverExtension :=
    I.toTargetAmbientOverExtension_integral
  letI : IsIntegralHom
      (ICMBaseChange.baseChangeProj E.base
        D.baseModelOverTargetPrime.structureMorphism) := by
    change IsIntegralHom
      (Limits.pullback.fst D.baseModelOverTargetPrime.structureMorphism
        E.base.baseMap)
    infer_instance
  letI : IsSeparated
      (ICMBaseChange.baseChangeProj E.base
        D.baseModelOverTargetPrime.structureMorphism) := by infer_instance
  letI : IsIntegralHom
      (I.toTargetAmbientBaseChange ≫
        ICMBaseChange.baseChangeProj E.base
          D.baseModelOverTargetPrime.structureMorphism) := by
    rw [I.toTargetAmbientBaseChange_proj]
    infer_instance
  exact IsIntegralHom.of_comp I.toTargetAmbientBaseChange
    (ICMBaseChange.baseChangeProj E.base
      D.baseModelOverTargetPrime.structureMorphism)

/-- The inclusion followed by the canonical scalar-extension action is a
semilinear map with the same source and target as the EP extension used by
Va3. -/
theorem inclusion_sourceModelBaseChangeAction_over
    (I : Va3SourceIntegralComponent D E C) (sigma : E.group) :
    (I.sourceComponent.inclusion ≫
        (E.sourceModelBaseChangeAction sigma).toHom) ≫
        E.sourceModel.structureMorphism =
      E.twistedSourceComponentStructure I.sourceComponent sigma := by
  rw [Category.assoc, E.sourceModelBaseChangeAction_toHom_struct]
  rfl

/-- **The canonical generic compatibility at Va3 line 4712.**

The component selected through Va3 3.2.14--3.2.15 is a component of the
actual scalar extension of the source Shimura model.  Consequently the
generic Shimura-component action constructed above is the restriction of the
canonical action on that scalar extension.  This structure records precisely
that commuting generic-fibre equation on the actual objects.  It has no
integral action law, affine-orbit assertion, quotient, or descent conclusion.

Canonical Shimura varieties and their component identifications are outside
pinned Mathlib, so this equation remains part of the same narrow
Va3 3.2.14--3.2.15 / Deligne `[De1, 1.15]` boundary as the selected generic
component itself. -/
structure BaseChangeCompatibility
    (I : Va3SourceIntegralComponent D E C) : Prop where
  genericSemilinearMap_eq : ∀ sigma : E.group,
    ICMGeometry.genericFibreMap
        (I.sourceComponent.inclusion ≫
          (E.sourceModelBaseChangeAction sigma).toHom)
        (I.inclusion_sourceModelBaseChangeAction_over sigma) =
      I.genericSemilinearMap sigma
  /-- The generic restriction of the actual integral morphism
  `C''_p → M_{O_(v₂)}` is the canonical finite-Shimura component map.
  This is the naturality relation used in Va3 Lemma 6.2.3 after the component
  comparison of 3.2.14--3.2.15; it is not a normalization, open-component,
  descent, EP, or ICM conclusion. -/
  targetAmbientMap_eq :
    ICMGeometry.genericFibreProj
          (E.sourceComponentStructure I.sourceComponent) ≫
        I.toTargetAmbientOverExtension =
      I.genericIso.hom ≫ C.comparison.iso.inv ≫
        C.targetComponent.inclusion ≫
        Limits.pullback.fst
          D.targetGenericShimuraVariety.structureMorphism E.base.genericMap ≫
        (D.targetGenericToBaseChange D.targetGenericFunctoriality).hom

/-- The unique integral semilinear extension supplied by the already proved
source EP.  It is presently a morphism into the whole source model; proving
that it factors through `C''_p` is the next Vasiu deduction. -/
noncomputable def extendedSemilinearMap
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (sigma : E.group) :
    {f : I.sourceComponent.carrier ⟶ E.sourceModel.carrier //
      f ≫ E.sourceModel.structureMorphism =
        E.twistedSourceComponentStructure I.sourceComponent sigma} :=
  Classical.choose
    (E.extendGenericSemilinearMap A I.sourceComponent sigma I.sourceComponent_smooth
      (I.genericSemilinearMap sigma)
      (I.genericSemilinearMap_over sigma)).exists

/-- The chosen integral extension restricts to the constructed generic
semilinear map; this is the defining EP equation, not an extra assumption. -/
theorem extendedSemilinearMap_generic
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (sigma : E.group) :
    ICMGeometry.genericFibreMap (I.extendedSemilinearMap A sigma).1
        (I.extendedSemilinearMap A sigma).2 =
      I.genericSemilinearMap sigma :=
  Classical.choose_spec
    (E.extendGenericSemilinearMap A I.sourceComponent sigma I.sourceComponent_smooth
      (I.genericSemilinearMap sigma)
      (I.genericSemilinearMap_over sigma)).exists

/-- EP uniqueness identifies the extension constructed from the generic
Shimura action with the restriction of the canonical scalar-extension action
on the whole source model. -/
theorem extendedSemilinearMap_eq_sourceModelBaseChangeAction
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility) (sigma : E.group) :
    (I.extendedSemilinearMap A sigma).1 =
      I.sourceComponent.inclusion ≫
        (E.sourceModelBaseChangeAction sigma).toHom := by
  let candidate : {f : I.sourceComponent.carrier ⟶ E.sourceModel.carrier //
      f ≫ E.sourceModel.structureMorphism =
        E.twistedSourceComponentStructure I.sourceComponent sigma} :=
    ⟨I.sourceComponent.inclusion ≫
        (E.sourceModelBaseChangeAction sigma).toHom,
      I.inclusion_sourceModelBaseChangeAction_over sigma⟩
  have hChosen : ICMGeometry.genericFibreMap
        (I.extendedSemilinearMap A sigma).1
        (I.extendedSemilinearMap A sigma).2 =
      I.genericSemilinearMap sigma :=
    I.extendedSemilinearMap_generic A sigma
  have hCandidate : ICMGeometry.genericFibreMap candidate.1 candidate.2 =
      I.genericSemilinearMap sigma := by
    exact K.genericSemilinearMap_eq sigma
  have hEq : I.extendedSemilinearMap A sigma = candidate :=
    (E.extendGenericSemilinearMap A I.sourceComponent sigma I.sourceComponent_smooth
      (I.genericSemilinearMap sigma)
      (I.genericSemilinearMap_over sigma)).unique hChosen hCandidate
  exact congrArg Subtype.val hEq

/-- The EP extension of the generic Galois map preserves the selected actual
component `C''_p`.  Its generic restriction already factors through that
component.  Since the component is clopen and the source component is
connected, one generic point in the intersection forces the entire image to
remain in the component. -/
theorem extendedSemilinearMap_range
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (sigma : E.group) :
    Set.range (I.extendedSemilinearMap A sigma).1.base ⊆
      Set.range I.sourceComponent.inclusion.base := by
  let f := (I.extendedSemilinearMap A sigma).1
  let hf := (I.extendedSemilinearMap A sigma).2
  have hgenericProj :
      ICMGeometry.genericFibreProj
            (E.twistedSourceComponentStructure I.sourceComponent sigma) ≫ f =
        I.genericSemilinearComponentMap sigma ≫
          ICMGeometry.genericFibreProj
            (E.sourceComponentStructure I.sourceComponent) ≫
          I.sourceComponent.inclusion := by
    rw [← ICMGeometry.genericFibreMap_proj f hf,
      I.extendedSemilinearMap_generic A sigma, genericSemilinearMap,
      Category.assoc, ICMGeometry.genericFibreMap_proj]
  have hinter :
      (Set.range f.base ∩ Set.range I.sourceComponent.inclusion.base).Nonempty := by
    let z := Classical.choice
      (E.twistedSourceComponent_genericFibre_nonempty I.sourceComponent sigma
        I.sourceComponent_smooth)
    refine ⟨f.base
      (ICMGeometry.genericFibreProj
        (E.twistedSourceComponentStructure I.sourceComponent sigma) z),
      ⟨_, rfl⟩, ?_⟩
    refine ⟨ICMGeometry.genericFibreProj
      (E.sourceComponentStructure I.sourceComponent)
      (I.genericSemilinearComponentMap sigma z), ?_⟩
    exact (congrArg (fun q => q.base z) hgenericProj).symm
  haveI : ConnectedSpace I.sourceComponent.carrier :=
    I.sourceComponent.connectedSpace
  have hconnected : _root_.IsConnected (Set.range f.base) := by
    rw [← Set.image_univ]
    exact isConnected_univ.image f.base f.continuous.continuousOn
  exact hconnected.isPreconnected.subset_isClopen
    I.sourceComponent.range_isClopen hinter

/-- The actual semilinear endomorphism of the selected integral component,
obtained by the proved range containment and the universal property of its
open immersion into the whole source model. -/
noncomputable def componentSemilinearMap
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (sigma : E.group) : I.sourceComponent.carrier ⟶ I.sourceComponent.carrier :=
  IsOpenImmersion.lift I.sourceComponent.inclusion
    (I.extendedSemilinearMap A sigma).1
    (I.extendedSemilinearMap_range A sigma)

/-- The component endomorphism is exactly the factorization of the EP
extension through `C''_p`. -/
@[reassoc (attr := simp)]
theorem componentSemilinearMap_inclusion
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (sigma : E.group) :
    I.componentSemilinearMap A sigma ≫ I.sourceComponent.inclusion =
      (I.extendedSemilinearMap A sigma).1 :=
  IsOpenImmersion.lift_fac _ _ _

/-- The factored component endomorphism covers the displayed Galois action on
the extension base. -/
theorem componentSemilinearMap_semilinear
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (sigma : E.group) :
    I.componentSemilinearMap A sigma ≫ I.sourceComponent.inclusion ≫
        E.sourceModel.structureMorphism =
      I.sourceComponent.inclusion ≫ E.sourceModel.structureMorphism ≫
        (E.action sigma).toHom := by
  rw [← Category.assoc, I.componentSemilinearMap_inclusion,
    (I.extendedSemilinearMap A sigma).2]
  rfl

/-- The same semilinearity equation in the compact structure-morphism form
used by generic-fibre functoriality. -/
theorem componentSemilinearMap_over
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (sigma : E.group) :
    I.componentSemilinearMap A sigma ≫
        E.sourceComponentStructure I.sourceComponent =
      E.twistedSourceComponentStructure I.sourceComponent sigma := by
  simpa [Va3FiniteGaloisBase.sourceComponentStructure,
    Va3FiniteGaloisBase.twistedSourceComponentStructure] using
      I.componentSemilinearMap_semilinear A sigma

/-- On the generic fibre, the factored integral map is the canonical
Shimura-component action with which the construction began. -/
theorem componentSemilinearMap_generic
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (sigma : E.group) :
    ICMGeometry.genericFibreMap (I.componentSemilinearMap A sigma)
        (I.componentSemilinearMap_over A sigma) =
      I.genericSemilinearComponentMap sigma := by
  let j : ICMGeometry.genericFibre
        (E.sourceComponentStructure I.sourceComponent) ⟶
      ICMGeometry.genericFibre E.sourceModel.structureMorphism :=
    ICMGeometry.genericFibreMap (O := E.extensionRing)
      (fM := E.sourceComponentStructure I.sourceComponent)
      (fN := E.sourceModel.structureMorphism)
      I.sourceComponent.inclusion (by rfl)
  letI : IsOpenImmersion j :=
    MorphismProperty.of_isPullback
      (ICMGeometry.isPullback_genericFibreMap (O := E.extensionRing)
        (fM := E.sourceComponentStructure I.sourceComponent)
        (fN := E.sourceModel.structureMorphism)
        I.sourceComponent.inclusion (by rfl)).flip inferInstance
  apply (cancel_mono j).mp
  dsimp only [j]
  rw [← ICMGeometry.genericFibreMap_comp]
  calc
    ICMGeometry.genericFibreMap
          (I.componentSemilinearMap A sigma ≫ I.sourceComponent.inclusion) _ =
        ICMGeometry.genericFibreMap
          (I.extendedSemilinearMap A sigma).1
          (I.extendedSemilinearMap A sigma).2 :=
      ICMGeometry.genericFibreMap_congr _ _
        (I.componentSemilinearMap_inclusion A sigma)
    _ = I.genericSemilinearMap sigma :=
      I.extendedSemilinearMap_generic A sigma
    _ = I.genericSemilinearComponentMap sigma ≫
        ICMGeometry.genericFibreMap I.sourceComponent.inclusion (by rfl) := rfl

/-- The `tau`-component map is also linear from the `(sigma * tau)`-twist to
the `sigma`-twist.  This is the integral form of the cocycle typing: the
underlying maps compose in the reverse order used by `AutOver`. -/
theorem componentSemilinearMap_twisted_over
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (sigma tau : E.group) :
    I.componentSemilinearMap A tau ≫
        E.twistedSourceComponentStructure I.sourceComponent sigma =
      E.twistedSourceComponentStructure I.sourceComponent (sigma * tau) := by
  change I.componentSemilinearMap A tau ≫
      (E.sourceComponentStructure I.sourceComponent ≫
        (E.action sigma).toHom) =
    E.sourceComponentStructure I.sourceComponent ≫
      (E.action (sigma * tau)).toHom
  rw [← Category.assoc, I.componentSemilinearMap_over]
  simp [Va3FiniteGaloisBase.twistedSourceComponentStructure]

/-- On the ordinary generic fibre, the transported generic action has the
same underlying map on the component as its integral EP extension. -/
theorem genericAction_proj
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (sigma : E.group) :
    (I.genericAction sigma).toHom ≫
        ICMGeometry.genericFibreProj
          (E.sourceComponentStructure I.sourceComponent) =
      ICMGeometry.genericFibreProj
          (E.sourceComponentStructure I.sourceComponent) ≫
        I.componentSemilinearMap A sigma := by
  apply (cancel_epi
    (E.twistedGenericFibreIso I.sourceComponent sigma).hom).mp
  simp only [← Category.assoc]
  change I.genericSemilinearComponentMap sigma ≫
      ICMGeometry.genericFibreProj
        (E.sourceComponentStructure I.sourceComponent) = _
  rw [← I.componentSemilinearMap_generic A sigma,
    ICMGeometry.genericFibreMap_proj]
  simp

/-- The generic fibre of the integral `tau`-map, viewed between two twisted
models, is obtained by untwisting, applying the canonical generic action, and
retwisting.  This is the comparison needed to deduce the integral cocycle
from the already constructed generic `HeckeAction`. -/
theorem componentSemilinearMap_generic_twisted
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (sigma tau : E.group) :
    ICMGeometry.genericFibreMap (I.componentSemilinearMap A tau)
        (I.componentSemilinearMap_twisted_over A sigma tau) =
      (E.twistedGenericFibreIso I.sourceComponent (sigma * tau)).hom ≫
        (I.genericAction tau).toHom ≫
        (E.twistedGenericFibreIso I.sourceComponent sigma).inv := by
  apply ICMGeometry.genericFibre_hom_ext
  · simp only [ICMGeometry.genericFibreMap_proj, Category.assoc]
    rw [E.twistedGenericFibreIso_inv_proj, I.genericAction_proj A tau]
    simp
  · simp only [ICMGeometry.genericFibreMap_struct, Category.assoc]
    symm
    rw [E.twistedGenericFibreIso_inv_struct]
    rw [← Category.assoc (I.genericAction tau).toHom]
    rw [I.genericAction_semilinear]
    rw [Category.assoc
      (ICMGeometry.genericFibreStruct
        (E.sourceComponentStructure I.sourceComponent))]
    rw [← Category.assoc
      (E.twistedGenericFibreIso I.sourceComponent (sigma * tau)).hom]
    rw [E.twistedGenericFibreIso_hom_struct]
    simp

/-- The identity of the integral component has exactly the generic fibre used
by the canonical semilinear map at the neutral Galois element. -/
theorem genericFibreMap_inclusion_one
    (I : Va3SourceIntegralComponent D E C) :
    ICMGeometry.genericFibreMap I.sourceComponent.inclusion (by
        simp [Va3FiniteGaloisBase.twistedSourceComponentStructure]) =
      I.genericSemilinearMap 1 := by
  apply ICMGeometry.genericFibre_hom_ext
  · simp [genericSemilinearMap, genericSemilinearComponentMap]
  · rw [ICMGeometry.genericFibreMap_struct,
      I.genericSemilinearMap_over]

/-- The generic fibre of the composite integral maps is the product in the
already constructed generic `HeckeAction`.  No integral action law is used in
this proof. -/
theorem componentSemilinearMap_comp_generic
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (sigma tau : E.group) :
    ICMGeometry.genericFibreMap
        (I.componentSemilinearMap A tau ≫
          I.componentSemilinearMap A sigma) (by
            rw [Category.assoc, I.componentSemilinearMap_over,
              I.componentSemilinearMap_twisted_over]) =
      I.genericSemilinearComponentMap (sigma * tau) := by
  rw [ICMGeometry.genericFibreMap_comp
    (I.componentSemilinearMap A tau)
    (I.componentSemilinearMap_twisted_over A sigma tau)
    (I.componentSemilinearMap A sigma)
    (I.componentSemilinearMap_over A sigma),
    I.componentSemilinearMap_generic_twisted A sigma tau,
    I.componentSemilinearMap_generic]
  simp [genericSemilinearComponentMap]

/-- EP uniqueness promotes the neutral law of the generic Shimura-component
action to the actual integral component. -/
theorem componentSemilinearMap_one
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData) :
    I.componentSemilinearMap A 1 = 𝟙 I.sourceComponent.carrier := by
  let hOver : I.sourceComponent.inclusion ≫ E.sourceModel.structureMorphism =
      E.twistedSourceComponentStructure I.sourceComponent 1 := by
    simp [Va3FiniteGaloisBase.twistedSourceComponentStructure]
  let candidate : {f : I.sourceComponent.carrier ⟶ E.sourceModel.carrier //
      f ≫ E.sourceModel.structureMorphism =
        E.twistedSourceComponentStructure I.sourceComponent 1} :=
    ⟨I.sourceComponent.inclusion, hOver⟩
  have hCandidate : ICMGeometry.genericFibreMap candidate.1 candidate.2 =
      I.genericSemilinearMap 1 := by
    exact I.genericFibreMap_inclusion_one
  have hChosen : ICMGeometry.genericFibreMap
        (I.extendedSemilinearMap A 1).1
        (I.extendedSemilinearMap A 1).2 =
      I.genericSemilinearMap 1 :=
    I.extendedSemilinearMap_generic A 1
  have hEq : I.extendedSemilinearMap A 1 = candidate :=
    (E.extendGenericSemilinearMap A I.sourceComponent 1 I.sourceComponent_smooth
      (I.genericSemilinearMap 1)
      (I.genericSemilinearMap_over 1)).unique hChosen hCandidate
  apply (cancel_mono I.sourceComponent.inclusion).mp
  rw [I.componentSemilinearMap_inclusion, Category.id_comp]
  exact congrArg Subtype.val hEq

/-- EP uniqueness likewise promotes the generic multiplication law to the
actual integral component.  The order on the right is the one dictated by
`AutOver.toHom_mul`. -/
theorem componentSemilinearMap_mul
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (sigma tau : E.group) :
    I.componentSemilinearMap A (sigma * tau) =
      I.componentSemilinearMap A tau ≫
        I.componentSemilinearMap A sigma := by
  let f := I.componentSemilinearMap A tau ≫
    I.componentSemilinearMap A sigma
  let hComponentOver : f ≫
        E.sourceComponentStructure I.sourceComponent =
      E.twistedSourceComponentStructure I.sourceComponent (sigma * tau) := by
    change (I.componentSemilinearMap A tau ≫
        I.componentSemilinearMap A sigma) ≫
        E.sourceComponentStructure I.sourceComponent = _
    rw [Category.assoc, I.componentSemilinearMap_over,
      I.componentSemilinearMap_twisted_over]
  let hOver : f ≫ I.sourceComponent.inclusion ≫
        E.sourceModel.structureMorphism =
      E.twistedSourceComponentStructure I.sourceComponent (sigma * tau) := by
    exact hComponentOver
  let candidate : {g : I.sourceComponent.carrier ⟶ E.sourceModel.carrier //
      g ≫ E.sourceModel.structureMorphism =
        E.twistedSourceComponentStructure I.sourceComponent (sigma * tau)} :=
    ⟨f ≫ I.sourceComponent.inclusion, hOver⟩
  have hCandidate : ICMGeometry.genericFibreMap candidate.1 candidate.2 =
      I.genericSemilinearMap (sigma * tau) := by
    rw [genericSemilinearMap]
    rw [ICMGeometry.genericFibreMap_comp f hComponentOver
        I.sourceComponent.inclusion (by rfl),
      I.componentSemilinearMap_comp_generic]
  have hChosen : ICMGeometry.genericFibreMap
        (I.extendedSemilinearMap A (sigma * tau)).1
        (I.extendedSemilinearMap A (sigma * tau)).2 =
      I.genericSemilinearMap (sigma * tau) :=
    I.extendedSemilinearMap_generic A (sigma * tau)
  have hEq : I.extendedSemilinearMap A (sigma * tau) = candidate :=
    (E.extendGenericSemilinearMap A I.sourceComponent (sigma * tau) I.sourceComponent_smooth
      (I.genericSemilinearMap (sigma * tau))
      (I.genericSemilinearMap_over (sigma * tau))).unique
        hChosen hCandidate
  apply (cancel_mono I.sourceComponent.inclusion).mp
  rw [I.componentSemilinearMap_inclusion]
  exact congrArg Subtype.val hEq

/-- Each integral semilinear component map is an actual automorphism over the
target reflex base.  Its inverse is the map attached to the inverse Galois
element; both inverse identities are consequences of the proved integral
cocycle law. -/
noncomputable def componentAut
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (sigma : E.group) :
    FiniteLevel.AutOver
      (E.sourceComponentStructure I.sourceComponent ≫ E.base.baseMap) := by
  let e : I.sourceComponent.carrier ≅ I.sourceComponent.carrier :=
    { hom := I.componentSemilinearMap A sigma
      inv := I.componentSemilinearMap A sigma⁻¹
      hom_inv_id := by
        simpa [I.componentSemilinearMap_one A] using
          (I.componentSemilinearMap_mul A sigma⁻¹ sigma).symm
      inv_hom_id := by
        simpa [I.componentSemilinearMap_one A] using
          (I.componentSemilinearMap_mul A sigma sigma⁻¹).symm }
  exact Over.isoMk e (by
    change I.componentSemilinearMap A sigma ≫
        (E.sourceComponentStructure I.sourceComponent ≫ E.base.baseMap) =
      E.sourceComponentStructure I.sourceComponent ≫ E.base.baseMap
    rw [← Category.assoc, I.componentSemilinearMap_over]
    change (E.sourceComponentStructure I.sourceComponent ≫
        (E.action sigma).toHom) ≫ E.base.baseMap = _
    rw [Category.assoc, FiniteLevel.AutOver.toHom_over])

@[simp]
theorem componentAut_toHom
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (sigma : E.group) :
    (I.componentAut A sigma).toHom = I.componentSemilinearMap A sigma := by
  rfl

/-- The EP-extended component maps form the actual integral Galois action.
The identity and multiplication fields are filled by the theorems above, not
by caller-supplied action laws. -/
noncomputable def componentAction
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData) :
    FiniteLevel.HeckeAction E.group
      (E.sourceComponentStructure I.sourceComponent ≫ E.base.baseMap) where
  toFun := I.componentAut A
  map_one' := by
    apply FiniteLevel.AutOver.toHom_injective
    simp [I.componentSemilinearMap_one A]
  map_mul' sigma tau := by
    apply FiniteLevel.AutOver.toHom_injective
    simp [I.componentSemilinearMap_mul A sigma tau]

@[simp]
theorem componentAction_toHom
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (sigma : E.group) :
    (I.componentAction A sigma).toHom =
      I.componentSemilinearMap A sigma := by
  rfl

/-- The constructed integral action covers the actual Galois action on the
extension base.  This is precisely the semilinearity field of the eventual
Mumford descent datum. -/
theorem componentAction_semilinear
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (sigma : E.group) :
    (I.componentAction A sigma).toHom ≫ I.sourceComponent.inclusion ≫
        E.sourceModel.structureMorphism =
      I.sourceComponent.inclusion ≫ E.sourceModel.structureMorphism ≫
        (E.action sigma).toHom := by
  exact I.componentSemilinearMap_semilinear A sigma

/-- The EP-constructed component action fixes the projection to the original
source model.  This is proved from canonical generic compatibility and EP
uniqueness, not supplied as an action field. -/
theorem componentAction_sourceProjection
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility) (sigma : E.group) :
    (I.componentAction A sigma).toHom ≫ I.sourceProjection =
      I.sourceProjection := by
  rw [I.componentAction_toHom, sourceProjection, ← Category.assoc,
    I.componentSemilinearMap_inclusion,
    I.extendedSemilinearMap_eq_sourceModelBaseChangeAction A K,
    Category.assoc, E.sourceModelBaseChangeAction_toHom_proj]

/-- **Mumford's affine-orbit hypothesis, deduced for the actual action.**

All points in one Galois orbit have the same image in the original source
model.  Choose an affine open neighbourhood of that single image; its inverse
image along the affine projection above is an affine open containing the
entire orbit. -/
theorem componentAction_orbit_hasAffineOpen
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility) (x : I.sourceComponent.carrier) :
    ∃ U : I.sourceComponent.carrier.Opens, IsAffineOpen U ∧
      ∀ sigma : E.group, (I.componentAction A sigma).toHom.base x ∈ U := by
  let q := I.sourceProjection
  letI : IsAffineHom q := I.sourceProjection_isAffineHom
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset
    (X := D.coverAllLevel.carrier) (U := ⊤) (x := q.base x) (by simp)
  refine ⟨q ⁻¹ᵁ V, hV.preimage q, ?_⟩
  intro sigma
  change q.base ((I.componentAction A sigma).toHom.base x) ∈ V
  have hPoint := congrArg
    (fun f : I.sourceComponent.carrier ⟶ D.coverAllLevel.carrier => f.base x)
    (I.componentAction_sourceProjection A K sigma)
  change q.base ((I.componentAction A sigma).toHom.base x) = q.base x at hPoint
  rw [hPoint]
  exact hxV

end Va3SourceIntegralComponent

/-- **The narrow cited/source component theorem used at Va3 line 4712.**

Va3 Remarks 3.2.14--3.2.15 reduce this to the closed-embedding theorem
modeled on [De1, 1.15], together with geometric connectedness supplied by the
existing auxiliary integral canonical model.  The proof of Va3 6.2.3 then
chooses the open-and-closed source component `C'_p` and its Galois-base
extension `C''_p` from the source ICM (line 4712; cf. Va3 3.2.3(1)--(2)).

Pinned Mathlib does not construct canonical Shimura varieties, and the
project's concrete ICM predicate deliberately omits their prime-to-`p`
component action.  This theorem is therefore retained as an
actual-object-indexed canonical-Shimura-component boundary.  Its output stops
at the actual generic components, the actual integral source component, and
their commuting generic-fibre identifications.  It contains no Galois action,
effective descent, descended open component, pro-etale factorization, EP
transfer, or target ICM conclusion. -/
structure Va3Remarks3214And3215ComponentTheorem
    {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B) where
  compare : ∀ E : Va3FiniteGaloisBase D.targetPrime.localRing,
    Va3GenericComponentComparison D E
  /-- Vasiu's actual `C''_p`, selected from the existing source ICM and
  identified with the generic component returned above. -/
  integralComponent : ∀ E : Va3FiniteGaloisBase D.targetPrime.localRing,
    Va3SourceIntegralComponent D E (compare E)
  /-- The selected generic component action is the restriction of the
  canonical Galois action on the actual scalar-extended source model.  This
  is the commuting generic-fibre relation supplied by the same canonical
  Shimura-component comparison, not an affine-orbit or descent conclusion. -/
  baseChangeCompatibility :
    ∀ E : Va3FiniteGaloisBase D.targetPrime.localRing,
      (integralComponent E).BaseChangeCompatibility

/-- **The actual Galois descent datum on a selected source component.**

The component is a genuine represented connected component of the source
model over the finite Galois base.  Its action is an actual group homomorphism
into scheme automorphisms over the target reflex base; hence its multiplication
law is the Galois cocycle.  `semilinear` says that this action covers the
displayed action on the Galois base.  The final field is precisely Mumford's
affine-orbit hypothesis, stated on actual points and actual affine opens. -/
structure Va3GaloisComponentDescentDatum
    {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) where
  /-- The selected actual connected component over the Galois base. -/
  sourceComponent : SchemeConnectedComponent E.sourceModel.carrier
  /-- The actual Galois action on the component over the target reflex base.
  As a group homomorphism, this includes the identity and cocycle laws. -/
  action : FiniteLevel.HeckeAction E.group
    ((sourceComponent.inclusion ≫ E.sourceModel.structureMorphism) ≫ E.base.baseMap)
  /-- The component action is semilinear over the Galois action on the
  extension base. -/
  semilinear : ∀ σ : E.group,
    (action σ).toHom ≫ sourceComponent.inclusion ≫
        E.sourceModel.structureMorphism =
      sourceComponent.inclusion ≫ E.sourceModel.structureMorphism ≫
        (E.action σ).toHom
  /-- Mumford's exact quotient-existence hypothesis: every finite orbit is
  contained in an affine open subscheme. -/
  orbit_hasAffineOpen : ∀ x : sourceComponent.carrier,
    ∃ U : sourceComponent.carrier.Opens, IsAffineOpen U ∧
      ∀ σ : E.group, (action σ).toHom.base x ∈ U
  /-- The component is smooth of finite type (see `Va3SourceIntegralComponent.sourceComponent_smooth`). -/
  sourceComponent_smooth : Smooth (E.sourceComponentStructure sourceComponent)

namespace Va3SourceIntegralComponent

variable {B : ModelGeometryBoundary.{v} S}
  {D : CorrectedPreabelianTransferData p hp S Lb B}
  {E : Va3FiniteGaloisBase D.targetPrime.localRing}
  {C : Va3GenericComponentComparison D E}

/-- The constructed action, its proved semilinearity, and the proved affine
orbit theorem assemble the actual datum consumed by Mumford's effectivity
theorem. -/
noncomputable def galoisComponentDescentDatum
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility) :
    Va3GaloisComponentDescentDatum D E where
  sourceComponent := I.sourceComponent
  action := I.componentAction A
  semilinear := I.componentAction_semilinear A
  orbit_hasAffineOpen := I.componentAction_orbit_hasAffineOpen A K
  sourceComponent_smooth := I.sourceComponent_smooth

end Va3SourceIntegralComponent

/-- **The effective output of the actual Galois component descent datum.**

The descended object is only an actual scheme over the target reflex base,
together with the actual quotient projection and the actual comparison after
base change back to the finite Galois cover.  The two comparison equations
make the isomorphism compatible both with the quotient projection and with
the extension-base structure map. -/
structure Va3EffectiveGaloisComponentDescent
    {B : ModelGeometryBoundary.{v} S}
    {D : CorrectedPreabelianTransferData p hp S Lb B}
    {E : Va3FiniteGaloisBase D.targetPrime.localRing}
    (A : Va3GaloisComponentDescentDatum D E) where
  /-- The descended component scheme over the target reflex base. -/
  descendedComponent : IntegralModelScheme D.targetPrime.localRing
  /-- The actual quotient/descent projection. -/
  projection : A.sourceComponent.carrier ⟶ descendedComponent.carrier
  /-- The projection lies over the target reflex base. -/
  projection_over : projection ≫ descendedComponent.structureMorphism =
    A.sourceComponent.inclusion ≫ E.sourceModel.structureMorphism ≫
      E.base.baseMap
  /-- The descended component has the actual categorical quotient universal
  property for the displayed Galois action. -/
  projection_isQuotient :
    FiniteLevel.IsFiniteLevelQuotient A.action ⊤ projection
  /-- Pulling the descended scheme back to the Galois base recovers the
  selected source component. -/
  baseChangeIso :
    ICMBaseChange.baseChangeModel E.base descendedComponent.structureMorphism ≅
      A.sourceComponent.carrier
  /-- The base-change comparison recovers the quotient projection. -/
  baseChangeIso_projection : baseChangeIso.hom ≫ projection =
    ICMBaseChange.baseChangeProj E.base descendedComponent.structureMorphism
  /-- The base-change comparison is over the finite Galois extension base. -/
  baseChangeIso_commutes : baseChangeIso.hom ≫ A.sourceComponent.inclusion ≫
      E.sourceModel.structureMorphism =
    ICMBaseChange.baseChangeStruct E.base descendedComponent.structureMorphism

namespace Va3EffectiveGaloisComponentDescent

variable {B : ModelGeometryBoundary.{v} S}
  {D : CorrectedPreabelianTransferData p hp S Lb B}
  {E : Va3FiniteGaloisBase D.targetPrime.localRing}

/-- **The Mumford-descended component is smooth over the target reflex
ring.**  Its pullback to the finite etale Galois cover is the selected smooth
component `C''_p`; smoothness therefore descends along that fppf cover.  This
is the formal-smoothness assertion for `C_p` in Va3, Lemma 6.2.3. -/
theorem descendedComponent_smooth (A : Va3GaloisComponentDescentDatum D E)
    (Q : Va3EffectiveGaloisComponentDescent A) :
    Smooth Q.descendedComponent.structureMorphism := by
  apply FlatBaseChange.smooth_of_pullback_snd_of_fppf
    Q.descendedComponent.structureMorphism E.base.baseMap
  change Smooth (ICMBaseChange.baseChangeStruct E.base
    Q.descendedComponent.structureMorphism)
  rw [← Q.baseChangeIso_commutes]
  letI : Smooth (E.sourceComponentStructure A.sourceComponent) :=
    A.sourceComponent_smooth
  infer_instance

end Va3EffectiveGaloisComponentDescent

/-- **The deliberately external effectivity theorem used at Va3 line 4712.**

This is the exact actual-object-indexed boundary for `[Mu1, p. 112]` (Mumford,
*Abelian Varieties*, Chapter III, Section 12, Theorem 1), together with the
standard Galois-descent identification after pullback.  Its input is the
actual finite Galois cover, actual faithful base action and quotient, actual
component action/cocycle, semilinearity equation, and Mumford affine-orbit
hypothesis.  Its output is only the descended component and its actual
base-change comparison. -/
structure Va3MumfordGaloisEffectivityTheorem
    {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B) where
  effectivity : ∀ (E : Va3FiniteGaloisBase D.targetPrime.localRing)
    (A : Va3GaloisComponentDescentDatum D E),
    Va3EffectiveGaloisComponentDescent A

namespace Va3SourceIntegralComponent

variable {B : ModelGeometryBoundary.{v} S}
  {D : CorrectedPreabelianTransferData p hp S Lb B}
  {E : Va3FiniteGaloisBase D.targetPrime.localRing}
  {C : Va3GenericComponentComparison D E}

/-- Applying Mumford's cited theorem to the datum constructed above produces
the actual descended component.  The only external step in this definition is
the already isolated `[Mu1, Ch. III, §12, Thm. 1]` effectivity theorem. -/
noncomputable def effectiveGaloisComponentDescent
    (T : Va3MumfordGaloisEffectivityTheorem D)
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility) :
    Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K) :=
  T.effectivity E (I.galoisComponentDescentDatum A K)

/-- **The Mumford-descended component has the target extension property.**

The source component EP is transported across the effective descent
isomorphism, giving EP after pullback to the finite Galois extension.  The
general fpqc EP-descent theorem then descends it to the target reflex ring.
This formalizes the etale-local EP argument at the end of Va3, Lemma 6.2.3. -/
theorem descendedComponent_extensionProperty
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    ICMGeometry.HasExtensionProperty
      D.targetGenericShimuraVariety.testClass
      Q.descendedComponent.structureMorphism := by
  have hsymm : Q.baseChangeIso.inv ≫
        ICMBaseChange.baseChangeStruct E.base
          Q.descendedComponent.structureMorphism =
      E.sourceComponentStructure I.sourceComponent := by
    rw [← Q.baseChangeIso_commutes]
    simp
    rfl
  have hbase : ICMGeometry.HasExtensionProperty A.testClass
      (ICMBaseChange.baseChangeStruct E.base
        Q.descendedComponent.structureMorphism) :=
    ICMGeometry.hasExtensionProperty_of_iso Q.baseChangeIso.symm hsymm
      (I.sourceComponent_extensionProperty A)
  exact ICMBaseChange.hasExtensionProperty_descent E.base A.targetCartesian
    A.targetHealthyBaseChange (by infer_instance) (by infer_instance) hbase

end Va3SourceIntegralComponent

/-! ### The descended component maps to the actual target ambient model

After the effective quotient is constructed, Va3's component `C_p` is not
merely a scheme over the target reflex ring: it maps to the integral model in
which the target Shimura component is normalized.  This map is forced by the
source construction.  Over the Galois extension, the selected source
component maps through `M₁ -> M` and the target-reflex base coordinate to the
actual pullback `M_{O_(v₂)}`.  The constructed Galois action fixes both
coordinates, so the map descends through the categorical quotient.

Thus no ambient morphism or normalization conclusion is added to Mumford's
effectivity boundary below.  The ambient morphism and its base equation are
deduced from the already constructed action and quotient universal property. -/

namespace Va3SourceIntegralComponent

variable {B : ModelGeometryBoundary.{v} S}
  {D : CorrectedPreabelianTransferData p hp S Lb B}
  {E : Va3FiniteGaloisBase D.targetPrime.localRing}
  {C : Va3GenericComponentComparison D E}

/-- The ambient map over the Galois extension is invariant under the actual
integral component action.  This is proved coordinatewise: the first
coordinate is fixed by EP uniqueness, and the second by semilinearity plus
the fact that the Galois base action lies over the target reflex base. -/
theorem toTargetAmbientOverExtension_invariant
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility) (sigma : E.group) :
    (I.componentAction A sigma).toHom ≫ I.toTargetAmbientOverExtension =
      I.toTargetAmbientOverExtension := by
  apply Limits.pullback.hom_ext
  · change (I.componentAction A sigma).toHom ≫
        I.toTargetAmbientOverExtension ≫
          Limits.pullback.fst D.baseModel.structureMorphism
            D.arithmeticBaseMap.baseMap =
      I.toTargetAmbientOverExtension ≫
        Limits.pullback.fst D.baseModel.structureMorphism
          D.arithmeticBaseMap.baseMap
    rw [I.toTargetAmbientOverExtension_fst, ← Category.assoc,
      I.componentAction_sourceProjection A K sigma]
  · change (I.componentAction A sigma).toHom ≫
        I.toTargetAmbientOverExtension ≫
          D.baseModelOverTargetPrime.structureMorphism =
      I.toTargetAmbientOverExtension ≫
        D.baseModelOverTargetPrime.structureMorphism
    rw [I.toTargetAmbientOverExtension_struct]
    have h := congrArg
      (fun q : I.sourceComponent.carrier ⟶
          ICMGeometry.baseScheme E.extensionRing => q ≫ E.base.baseMap)
      (I.componentAction_semilinear A sigma)
    simpa only [Category.assoc, FiniteLevel.AutOver.toHom_over] using h

end Va3SourceIntegralComponent

namespace Va3EffectiveGaloisComponentDescent

variable {B : ModelGeometryBoundary.{v} S}
  {D : CorrectedPreabelianTransferData p hp S Lb B}
  {E : Va3FiniteGaloisBase D.targetPrime.localRing}
  {C : Va3GenericComponentComparison D E}

/-- **The actual descended morphism `C_p -> M_{O_(v₂)}`.**

It is constructed from the categorical quotient universal property after
the preceding theorem proves invariance.  In particular it is not a field of
the Mumford effectivity theorem. -/
noncomputable def descendedToAmbient
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    Q.descendedComponent.carrier ⟶ D.baseModelOverTargetPrime.carrier :=
  Q.projection_isQuotient.desc I.toTargetAmbientOverExtension (by
    intro sigma _
    exact I.toTargetAmbientOverExtension_invariant A K sigma)

/-- Pulling the descended ambient morphism back along the quotient projection
recovers the concrete source-component morphism from which it was built. -/
@[reassoc (attr := simp)]
theorem projection_descendedToAmbient
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    Q.projection ≫ Q.descendedToAmbient I A K =
      I.toTargetAmbientOverExtension :=
  Q.projection_isQuotient.proj_desc _ _

/-- The descended ambient morphism is genuinely a morphism over the target
reflex-prime base.  The equation is proved after the quotient projection,
using its categorical epimorphism property. -/
theorem descendedToAmbient_over
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    Q.descendedToAmbient I A K ≫
        D.baseModelOverTargetPrime.structureMorphism =
      Q.descendedComponent.structureMorphism := by
  apply Q.projection_isQuotient.hom_ext
  rw [← Category.assoc, Q.projection_descendedToAmbient,
    I.toTargetAmbientOverExtension_struct, Q.projection_over]
  rfl

/-- The quotient property also gives uniqueness of the descended ambient
map from its pullback to the selected Galois component. -/
theorem descendedToAmbient_unique
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (f : Q.descendedComponent.carrier ⟶ D.baseModelOverTargetPrime.carrier)
    (hf : Q.projection ≫ f = I.toTargetAmbientOverExtension) :
    f = Q.descendedToAmbient I A K := by
  apply Q.projection_isQuotient.hom_ext
  rw [hf, Q.projection_descendedToAmbient]

/-- The effective quotient projection is the actual pullback of the finite
Galois arithmetic cover.  This is implicit in the carried base-change
isomorphism and is now recorded as the cartesian square used by descent. -/
theorem projection_isPullback
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    IsPullback Q.projection
      (E.sourceComponentStructure I.sourceComponent)
      Q.descendedComponent.structureMorphism E.base.baseMap := by
  apply (IsPullback.of_hasPullback Q.descendedComponent.structureMorphism
    E.base.baseMap).of_iso' Q.baseChangeIso.symm (Iso.refl _) (Iso.refl _)
      (Iso.refl _)
  · have h := congrArg (fun z => Q.baseChangeIso.inv ≫ z)
      Q.baseChangeIso_projection
    simpa [Category.assoc, ICMBaseChange.baseChangeProj] using h.symm
  · have h := congrArg (fun z => Q.baseChangeIso.inv ≫ z)
      Q.baseChangeIso_commutes
    simpa [Category.assoc, ICMBaseChange.baseChangeStruct] using h.symm
  · simp
  · simp

/-- The quotient projection is finite, by cartesian descent from the finite
Galois arithmetic map. -/
theorem projection_isFinite
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    IsFinite Q.projection := by
  exact MorphismProperty.of_isPullback (P := @IsFinite)
    (Q.projection_isPullback I A K).flip
      (inferInstance : IsFinite E.base.baseMap)

/-- The quotient projection is etale, by the same cartesian square. -/
theorem projection_etale
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    Etale Q.projection := by
  exact MorphismProperty.of_isPullback (P := @Etale)
    (Q.projection_isPullback I A K).flip
      (inferInstance : Etale E.base.baseMap)

/-- The quotient projection is surjective, so it is the finite etale fpqc
cover along which the normalization comparison is checked. -/
theorem projection_surjective
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    Surjective Q.projection := by
  exact MorphismProperty.of_isPullback (P := @Surjective)
    (Q.projection_isPullback I A K).flip
      (inferInstance : Surjective E.base.baseMap)

/-- The actual base change of the descended ambient map is the integral map
constructed upstairs on the selected Galois component, transported across the
effective descent isomorphism. -/
theorem baseChangeMap_descendedToAmbient_eq
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    ICMBaseChange.baseChangeMap E.base (Q.descendedToAmbient I A K)
        (Q.descendedToAmbient_over I A K) =
      Q.baseChangeIso.hom ≫ I.toTargetAmbientBaseChange := by
  apply ICMBaseChange.baseChange_hom_ext
  · rw [ICMBaseChange.baseChangeMap_proj, Category.assoc,
      I.toTargetAmbientBaseChange_proj]
    rw [← Q.projection_descendedToAmbient I A K,
      ← Category.assoc, Q.baseChangeIso_projection]
  · rw [ICMBaseChange.baseChangeMap_struct, Category.assoc,
      I.toTargetAmbientBaseChange_struct]
    exact Q.baseChangeIso_commutes.symm

/-- The scalar extension of `descendedToAmbient` is integral. -/
theorem baseChangeMap_descendedToAmbient_integral
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    IsIntegralHom
      (ICMBaseChange.baseChangeMap E.base (Q.descendedToAmbient I A K)
        (Q.descendedToAmbient_over I A K)) := by
  rw [Q.baseChangeMap_descendedToAmbient_eq I A K]
  letI : IsIntegralHom I.toTargetAmbientBaseChange :=
    I.toTargetAmbientBaseChange_integral
  infer_instance

/-- The descended component map is universally closed.  This is the half of
integrality which already has fpqc descent support in pinned Mathlib: after
the finite etale target-base cover its actual base change is integral, hence
universally closed. -/
theorem descendedToAmbient_universallyClosed
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    UniversallyClosed (Q.descendedToAmbient I A K) := by
  have hpb := ICMBaseChange.isPullback_baseChangeMap E.base
    (Q.descendedToAmbient I A K) (Q.descendedToAmbient_over I A K)
  have hcover :
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{0})
        (ICMBaseChange.baseChangeProj E.base
          D.baseModelOverTargetPrime.structureMorphism) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change Surjective
        (Limits.pullback.fst D.baseModelOverTargetPrime.structureMorphism
          E.base.baseMap)
      infer_instance
    · change Flat
        (Limits.pullback.fst D.baseModelOverTargetPrime.structureMorphism
          E.base.baseMap)
      infer_instance
    · change QuasiCompact
        (Limits.pullback.fst D.baseModelOverTargetPrime.structureMorphism
          E.base.baseMap)
      infer_instance
  apply MorphismProperty.of_isPullback_of_descendsAlong
    (P := @UniversallyClosed)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hpb.flip hcover
  letI : IsIntegralHom
      (ICMBaseChange.baseChangeMap E.base (Q.descendedToAmbient I A K)
        (Q.descendedToAmbient_over I A K)) :=
    Q.baseChangeMap_descendedToAmbient_integral I A K
  infer_instance

/-- The descended component map is locally of finite type.  Its composite
with the ambient structure morphism is the smooth structure morphism of the
descended component, and local finite type is right cancellative. -/
theorem descendedToAmbient_locallyOfFiniteType
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    LocallyOfFiniteType (Q.descendedToAmbient I A K) := by
  letI : Smooth Q.descendedComponent.structureMorphism :=
    Q.descendedComponent_smooth (I.galoisComponentDescentDatum A K)
  haveI : LocallyOfFiniteType
      (Q.descendedToAmbient I A K ≫
        D.baseModelOverTargetPrime.structureMorphism) := by
    rw [Q.descendedToAmbient_over I A K]
    infer_instance
  exact locallyOfFiniteType_of_comp (Q.descendedToAmbient I A K)
    D.baseModelOverTargetPrime.structureMorphism

/-- The descended component map is separated.  After the finite etale base
change it is integral, so its diagonal is universally closed.  Universally
closed morphisms descend fpqc, as do their diagonals; the diagonal downstairs
is always an immersion and a universally closed immersion is closed. -/
theorem descendedToAmbient_separated
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    IsSeparated (Q.descendedToAmbient I A K) := by
  let g := Q.descendedToAmbient I A K
  let g' := ICMBaseChange.baseChangeMap E.base g
    (Q.descendedToAmbient_over I A K)
  let pN := ICMBaseChange.baseChangeProj E.base
    D.baseModelOverTargetPrime.structureMorphism
  have hpb := ICMBaseChange.isPullback_baseChangeMap E.base g
    (Q.descendedToAmbient_over I A K)
  have hcover :
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{0}) pN := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change Surjective (Limits.pullback.fst
        D.baseModelOverTargetPrime.structureMorphism E.base.baseMap)
      infer_instance
    · change Flat (Limits.pullback.fst
        D.baseModelOverTargetPrime.structureMorphism E.base.baseMap)
      infer_instance
    · change QuasiCompact (Limits.pullback.fst
        D.baseModelOverTargetPrime.structureMorphism E.base.baseMap)
      infer_instance
  haveI : IsIntegralHom g' := by
    dsimp [g']
    exact Q.baseChangeMap_descendedToAmbient_integral I A K
  have hdiag : (MorphismProperty.diagonal @UniversallyClosed) g := by
    apply MorphismProperty.of_isPullback_of_descendsAlong
      (P := MorphismProperty.diagonal @UniversallyClosed)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hpb.flip hcover
    change UniversallyClosed (Limits.pullback.diagonal g')
    infer_instance
  letI : UniversallyClosed (Limits.pullback.diagonal g) := hdiag
  exact ⟨IsClosedImmersion.of_isPreimmersion (Limits.pullback.diagonal g)
    (Limits.pullback.diagonal g).isClosedMap.isClosed_range⟩

/-- The descended component map is locally quasi-finite.  Its scalar
extension is finite because it is both integral and locally of finite type.
For a point downstairs, choose a point above it in the finite etale target
cover.  The cartesian square then maps the finite upstairs fibre onto the
downstairs fibre, proving that every downstairs fibre is finite. -/
theorem descendedToAmbient_locallyQuasiFinite
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    LocallyQuasiFinite (Q.descendedToAmbient I A K) := by
  let g := Q.descendedToAmbient I A K
  let g' := ICMBaseChange.baseChangeMap E.base g
    (Q.descendedToAmbient_over I A K)
  let pM := ICMBaseChange.baseChangeProj E.base
    Q.descendedComponent.structureMorphism
  let pN := ICMBaseChange.baseChangeProj E.base
    D.baseModelOverTargetPrime.structureMorphism
  have hpb := ICMBaseChange.isPullback_baseChangeMap E.base g
    (Q.descendedToAmbient_over I A K)
  letI : LocallyOfFiniteType g := Q.descendedToAmbient_locallyOfFiniteType I A K
  letI : IsIntegralHom g' := by
    dsimp [g']
    exact Q.baseChangeMap_descendedToAmbient_integral I A K
  haveI : LocallyOfFiniteType g' := by
    exact MorphismProperty.of_isPullback (P := @LocallyOfFiniteType)
      hpb (inferInstance : LocallyOfFiniteType g)
  letI : IsFinite g' :=
    (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType g').mpr
      ⟨inferInstance, inferInstance⟩
  apply LocallyQuasiFinite.of_finite_preimage_singleton g
  intro x
  have hpN : Surjective pN := by
    change Surjective (Limits.pullback.fst
      D.baseModelOverTargetPrime.structureMorphism E.base.baseMap)
    infer_instance
  obtain ⟨x', hx'⟩ := hpN.surj x
  have hfinite : (g' ⁻¹' {x'}).Finite := g'.finite_preimage_singleton x'
  refine (hfinite.image pM.base).subset ?_
  intro y hy
  have hgy : g.base y = x := hy
  have heq : pN.base x' = g.base y := by rw [hx', hgy]
  obtain ⟨z, hzfst, hzsnd⟩ :=
    Scheme.Pullback.exists_preimage_pullback x' y heq
  let y' := hpb.flip.isoPullback.inv.base z
  have hy'g : g'.base y' = x' := by
    change (hpb.flip.isoPullback.inv ≫ g').base z = x'
    rw [hpb.flip.isoPullback_inv_fst]
    exact hzfst
  have hy'p : pM.base y' = y := by
    change (hpb.flip.isoPullback.inv ≫ pM).base z = y
    rw [hpb.flip.isoPullback_inv_snd]
    exact hzsnd
  exact ⟨y', hy'g, hy'p⟩

/-- The descended component map is finite.  It is proper by separatedness,
universal closedness and local finite type, and it is locally quasi-finite by
the finite-fibre argument above. -/
theorem descendedToAmbient_isFinite
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    IsFinite (Q.descendedToAmbient I A K) := by
  let g := Q.descendedToAmbient I A K
  letI : LocallyOfFiniteType g := Q.descendedToAmbient_locallyOfFiniteType I A K
  letI : IsSeparated g := Q.descendedToAmbient_separated I A K
  letI : UniversallyClosed g := Q.descendedToAmbient_universallyClosed I A K
  letI : IsProper g := ⟨⟩
  letI : LocallyQuasiFinite g := Q.descendedToAmbient_locallyQuasiFinite I A K
  exact IsFinite.of_isProper_of_locallyQuasiFinite g

/-- **The Mumford-descended component maps integrally to the target ambient
model.**  This is the normalization universal property's missing hypothesis;
it is derived from finite Galois descent and not stored in the effectivity
output. -/
theorem descendedToAmbient_integral
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    IsIntegralHom (Q.descendedToAmbient I A K) := by
  letI : IsFinite (Q.descendedToAmbient I A K) :=
    Q.descendedToAmbient_isFinite I A K
  infer_instance

/-! ### The descended generic component after the Galois extension

The effective quotient first identifies the descended component only after
pullback to the finite Galois arithmetic base.  Taking generic fibres and
using the already constructed Shimura-component comparisons therefore gives
an actual isomorphism after extension to the Galois fraction field.  This is
the dependency immediately preceding descent of that isomorphism to the
target reflex field in Va3, Lemma 6.2.3.

Nothing in this construction assumes that the descended component is a
normalization or an open component of the target model. -/

/-- Pulling the generic fibre of the Mumford-descended component to the
Galois fraction field recovers the generic fibre of the selected integral
source component.  The comparison is constructed from the actual
base-change isomorphism in the effective descent output. -/
noncomputable def descendedGenericOverExtensionIso
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    Limits.pullback
        (ICMGeometry.genericFibreStruct
          Q.descendedComponent.structureMorphism)
        E.base.genericMap ≅
      ICMGeometry.genericFibre
        (E.sourceComponentStructure I.sourceComponent) :=
  (ICMBaseChange.genericFibreBaseChangeIso E.base
      Q.descendedComponent.structureMorphism).symm ≪≫
    ICMGeometry.genericFibreMapIso Q.baseChangeIso
      Q.baseChangeIso_commutes

/-- The preceding generic comparison is an isomorphism over the actual
Galois fraction field. -/
theorem descendedGenericOverExtensionIso_over
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    (Q.descendedGenericOverExtensionIso I A K).hom ≫
        ICMGeometry.genericFibreStruct
          (E.sourceComponentStructure I.sourceComponent) =
      Limits.pullback.snd
        (ICMGeometry.genericFibreStruct
          Q.descendedComponent.structureMorphism)
        E.base.genericMap := by
  rw [descendedGenericOverExtensionIso, Iso.trans_hom]
  rw [ICMGeometry.genericFibreMapIso_hom, Category.assoc,
    ICMGeometry.genericFibreMap_struct]
  rw [← ICMBaseChange.genericFibreBaseChangeIso_hom_snd E.base
    Q.descendedComponent.structureMorphism]
  simp only [Iso.symm_hom, Iso.inv_hom_id_assoc]

/-- The component isomorphism induced by the finite Shimura map is an
isomorphism over the Galois fraction field also in the reverse direction. -/
theorem genericComponentComparison_inv_over
    :
    C.comparison.iso.inv ≫ C.targetComponent.inclusion ≫
        E.targetGenericOverExtensionStruct =
      C.coverComponent.inclusion ≫ E.coverGenericOverExtensionStruct := by
  have h : C.comparison.iso.hom ≫
        (C.coverComponent.inclusion ≫ E.coverGenericOverExtensionStruct) =
      C.targetComponent.inclusion ≫
        E.targetGenericOverExtensionStruct := by
    rw [← Category.assoc, C.comparison.commutes, Category.assoc,
      E.genericComparisonOverExtension_commutes]
  rw [← h]
  simp

/-- The selected target component over the Galois field is the actual scalar
extension of the component selected over the target reflex field, including
in the inverse direction used by the descended generic comparison. -/
theorem targetComponentBaseChangeIso_inv_over
    :
    C.targetComponentBaseChangeIso.inv ≫
        Limits.pullback.snd
          (C.targetComponentOverBase.inclusion ≫
            D.targetGenericShimuraVariety.structureMorphism)
          E.base.genericMap =
      C.targetComponent.inclusion ≫
        E.targetGenericOverExtensionStruct := by
  rw [← E.targetComponentOverExtensionMap_snd
    C.targetComponentOverBase]
  rw [← Category.assoc, ← C.targetComponentBaseChangeIso_commutes]
  simp

/-- **The actual generic component comparison after Galois extension.**

After extending the generic fibre of the Mumford-descended component to the
finite Galois field, it is identified successively with the generic fibre of
`C''_p`, the auxiliary Shimura component, the target Shimura component, and
finally the scalar extension of Vasiu's selected component `C`.  Every arrow
in this composite was constructed before effective descent; no target-model
or normalization conclusion is assumed. -/
noncomputable def descendedTargetGenericComparisonOverExtension
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    Limits.pullback
        (ICMGeometry.genericFibreStruct
          Q.descendedComponent.structureMorphism)
        E.base.genericMap ≅
      E.targetComponentOverExtension C.targetComponentOverBase :=
  Q.descendedGenericOverExtensionIso I A K ≪≫
    I.genericIso ≪≫ C.comparison.iso.symm ≪≫
      C.targetComponentBaseChangeIso.symm

/-- The constructed comparison of generic components is genuinely over the
finite Galois fraction field. -/
theorem descendedTargetGenericComparisonOverExtension_over
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    (Q.descendedTargetGenericComparisonOverExtension I A K).hom ≫
        Limits.pullback.snd
          (C.targetComponentOverBase.inclusion ≫
            D.targetGenericShimuraVariety.structureMorphism)
          E.base.genericMap =
      Limits.pullback.snd
        (ICMGeometry.genericFibreStruct
          Q.descendedComponent.structureMorphism)
        E.base.genericMap := by
  change (Q.descendedGenericOverExtensionIso I A K).hom ≫
      I.genericIso.hom ≫ C.comparison.iso.inv ≫
      C.targetComponentBaseChangeIso.inv ≫ _ = _
  rw [targetComponentBaseChangeIso_inv_over]
  rw [← Category.assoc, genericComponentComparison_inv_over]
  simp only [Category.assoc]
  rw [I.genericIso_over]
  exact Q.descendedGenericOverExtensionIso_over I A K

/-! ### Effective descent of the generic connected-component comparison

The comparison just constructed over the finite Galois fraction field is
equivariant for the two canonical scalar-extension actions.  Va3's actual
generic Galois torsor then makes the two projections categorical quotients.
Descending the comparison and its inverse separately, and checking their
identities after those epimorphic projections, constructs the required
isomorphism over the target reflex field.  No normalization or target-model
conclusion enters this descent. -/

theorem component_hom_ext
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    {Z : Scheme.{0}} {f g : Z ⟶ I.sourceComponent.carrier}
    (hproj : f ≫ Q.projection = g ≫ Q.projection)
    (hstruct : f ≫ I.sourceComponent.inclusion ≫
        E.sourceModel.structureMorphism =
      g ≫ I.sourceComponent.inclusion ≫
        E.sourceModel.structureMorphism) : f = g := by
  apply (cancel_mono Q.baseChangeIso.inv).mp
  apply Limits.pullback.hom_ext
  · have hinv : Q.baseChangeIso.inv ≫
        Limits.pullback.fst Q.descendedComponent.structureMorphism
          E.base.baseMap = Q.projection := by
      have h := Q.baseChangeIso_projection
      change Q.baseChangeIso.hom ≫ Q.projection =
        Limits.pullback.fst Q.descendedComponent.structureMorphism
          E.base.baseMap at h
      rw [← h]
      simp
    rw [Category.assoc, hinv, Category.assoc, hinv]
    exact hproj
  · have hinv : Q.baseChangeIso.inv ≫
        Limits.pullback.snd Q.descendedComponent.structureMorphism
          E.base.baseMap =
        I.sourceComponent.inclusion ≫ E.sourceModel.structureMorphism := by
      have h := Q.baseChangeIso_commutes
      change Q.baseChangeIso.hom ≫ I.sourceComponent.inclusion ≫
          E.sourceModel.structureMorphism =
        Limits.pullback.snd Q.descendedComponent.structureMorphism
          E.base.baseMap at h
      rw [← h]
      simp
    rw [Category.assoc, hinv, Category.assoc, hinv]
    exact hstruct

theorem descendedGenericOverExtensionIso_proj_projection
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    (Q.descendedGenericOverExtensionIso I A K).hom ≫
        ICMGeometry.genericFibreProj
          (E.sourceComponentStructure I.sourceComponent) ≫
        Q.projection =
      Limits.pullback.fst
          (ICMGeometry.genericFibreStruct
            Q.descendedComponent.structureMorphism)
          E.base.genericMap ≫
        ICMGeometry.genericFibreProj
          Q.descendedComponent.structureMorphism := by
  rw [descendedGenericOverExtensionIso, Iso.trans_hom,
    ICMGeometry.genericFibreMapIso_hom]
  have hmap := ICMGeometry.genericFibreMap_proj Q.baseChangeIso.hom
    Q.baseChangeIso_commutes
  change ICMGeometry.genericFibreMap Q.baseChangeIso.hom _ ≫
      ICMGeometry.genericFibreProj
        (E.sourceComponentStructure I.sourceComponent) =
    ICMGeometry.genericFibreProj
        (ICMBaseChange.baseChangeStruct E.base
          Q.descendedComponent.structureMorphism) ≫
      Q.baseChangeIso.hom at hmap
  have hmapQ := congrArg (fun z => z ≫ Q.projection) hmap
  simp only [Category.assoc] at hmapQ
  have hmapAll := congrArg (fun z =>
    (ICMBaseChange.genericFibreBaseChangeIso E.base
      Q.descendedComponent.structureMorphism).symm.hom ≫ z) hmapQ
  dsimp only at hmapAll
  simp only [Category.assoc]
  rw [hmapAll]
  have hp := Q.baseChangeIso_projection
  change Q.baseChangeIso.hom ≫ Q.projection =
    Limits.pullback.fst Q.descendedComponent.structureMorphism
      E.base.baseMap at hp
  rw [hp]
  have h := ICMBaseChange.genericFibreBaseChangeIso_hom_fst_proj E.base
    Q.descendedComponent.structureMorphism
  change (ICMBaseChange.genericFibreBaseChangeIso E.base
      Q.descendedComponent.structureMorphism).symm.hom ≫
      ICMBaseChange.bcToModel E.base
        Q.descendedComponent.structureMorphism = _
  rw [← h, ← Category.assoc]
  simp

theorem descendedGenericOverExtensionIso_equivariant
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) (sigma : E.group) :
    (E.genericBaseChangeAction
        (ICMGeometry.genericFibreStruct
          Q.descendedComponent.structureMorphism) sigma).toHom ≫
        (Q.descendedGenericOverExtensionIso I A K).hom =
      (Q.descendedGenericOverExtensionIso I A K).hom ≫
        (I.genericAction sigma).toHom := by
  apply ICMGeometry.genericFibre_hom_ext
  · apply Q.component_hom_ext I A K
    · have hinv := Q.projection_isQuotient.invariant sigma (by simp)
      change (I.componentAction A sigma).toHom ≫ Q.projection =
        Q.projection at hinv
      rw [I.componentAction_toHom] at hinv
      have hact := I.genericAction_proj A sigma
      have hactQ := congrArg (fun z => z ≫ Q.projection) hact
      simp only [Category.assoc] at hactQ
      have hactAll := congrArg (fun z =>
        (Q.descendedGenericOverExtensionIso I A K).hom ≫ z) hactQ
      dsimp only at hactAll
      simp only [Category.assoc]
      rw [Q.descendedGenericOverExtensionIso_proj_projection I A K]
      rw [hactAll]
      rw [hinv]
      simp
      exact (Q.descendedGenericOverExtensionIso_proj_projection I A K).symm
    · change
        ((E.genericBaseChangeAction
            (ICMGeometry.genericFibreStruct
              Q.descendedComponent.structureMorphism) sigma).toHom ≫
          (Q.descendedGenericOverExtensionIso I A K).hom) ≫
            ICMGeometry.genericFibreProj
              (E.sourceComponentStructure I.sourceComponent) ≫
            E.sourceComponentStructure I.sourceComponent =
        ((Q.descendedGenericOverExtensionIso I A K).hom ≫
          (I.genericAction sigma).toHom) ≫
            ICMGeometry.genericFibreProj
              (E.sourceComponentStructure I.sourceComponent) ≫
            E.sourceComponentStructure I.sourceComponent
      simp only [Category.assoc]
      rw [ICMGeometry.genericFibre_condition]
      have hover := Q.descendedGenericOverExtensionIso_over I A K
      have hoverI := congrArg (fun z =>
        z ≫ ICMGeometry.genericInclusion E.extensionRing) hover
      simp only [Category.assoc] at hoverI
      have hoverAll := congrArg (fun z =>
        (E.genericBaseChangeAction
          (ICMGeometry.genericFibreStruct
            Q.descendedComponent.structureMorphism) sigma).toHom ≫ z) hoverI
      dsimp only at hoverAll
      have hsem := I.genericAction_semilinear sigma
      have hsemI := congrArg (fun z =>
        z ≫ ICMGeometry.genericInclusion E.extensionRing) hsem
      simp only [Category.assoc] at hsemI
      have hsemAll := congrArg (fun z =>
        (Q.descendedGenericOverExtensionIso I A K).hom ≫ z) hsemI
      dsimp only at hsemAll
      have hoverAct := congrArg (fun z => z ≫
        (E.genericAction sigma).toHom ≫
          ICMGeometry.genericInclusion E.extensionRing) hover
      simp only [Category.assoc] at hoverAct
      rw [hoverAll, hsemAll, hoverAct]
      have hsnd := E.genericBaseChangeAction_toHom_snd
        (ICMGeometry.genericFibreStruct
          Q.descendedComponent.structureMorphism) sigma
      have hsndI := congrArg (fun z =>
        z ≫ ICMGeometry.genericInclusion E.extensionRing) hsnd
      simpa only [Category.assoc] using hsndI
  · have hover := Q.descendedGenericOverExtensionIso_over I A K
    have hoverAll := congrArg (fun z =>
      (E.genericBaseChangeAction
        (ICMGeometry.genericFibreStruct
          Q.descendedComponent.structureMorphism) sigma).toHom ≫ z) hover
    dsimp only at hoverAll
    have hsem := I.genericAction_semilinear sigma
    have hsemAll := congrArg (fun z =>
      (Q.descendedGenericOverExtensionIso I A K).hom ≫ z) hsem
    dsimp only at hsemAll
    have hoverAct := congrArg (fun z =>
      z ≫ (E.genericAction sigma).toHom) hover
    simp only [Category.assoc] at hoverAct
    simp only [Category.assoc]
    rw [hoverAll, hsemAll, hoverAct]
    exact E.genericBaseChangeAction_toHom_snd _ sigma

theorem descendedTargetGenericComparisonOverExtension_equivariant
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) (sigma : E.group) :
    (E.genericBaseChangeAction
        (ICMGeometry.genericFibreStruct
          Q.descendedComponent.structureMorphism) sigma).toHom ≫
        (Q.descendedTargetGenericComparisonOverExtension I A K).hom =
      (Q.descendedTargetGenericComparisonOverExtension I A K).hom ≫
        (E.genericBaseChangeAction
          (C.targetComponentOverBase.inclusion ≫
            D.targetGenericShimuraVariety.structureMorphism) sigma).toHom := by
  have h0 := Q.descendedGenericOverExtensionIso_equivariant I A K sigma
  have hI : (I.genericAction sigma).toHom ≫ I.genericIso.hom =
      I.genericIso.hom ≫ (C.coverAction sigma).toHom := by
    simp [Va3SourceIntegralComponent.genericAction,
      Va3GenericComponentComparison.transportAction_toHom]
    rfl
  have hC : (C.coverAction sigma).toHom ≫ C.comparison.iso.inv =
      C.comparison.iso.inv ≫ (C.targetAction sigma).toHom := by
    simp [Va3GenericComponentComparison.coverAction,
      Va3GenericComponentComparison.transportAction_toHom]
  have hT : (C.targetAction sigma).toHom ≫
        C.targetComponentBaseChangeIso.inv =
      C.targetComponentBaseChangeIso.inv ≫
        (E.genericBaseChangeAction
          (C.targetComponentOverBase.inclusion ≫
            D.targetGenericShimuraVariety.structureMorphism) sigma).toHom := by
    simp [Va3GenericComponentComparison.targetAction,
      Va3GenericComponentComparison.transportAction_toHom]
  have h0' := congrArg (fun z => z ≫ I.genericIso.hom ≫
    C.comparison.iso.inv ≫ C.targetComponentBaseChangeIso.inv) h0
  simp only [Category.assoc] at h0'
  have hI' := congrArg (fun z =>
    (Q.descendedGenericOverExtensionIso I A K).hom ≫ z ≫
      C.comparison.iso.inv ≫ C.targetComponentBaseChangeIso.inv) hI
  simp only [Category.assoc] at hI'
  have hC' := congrArg (fun z =>
    (Q.descendedGenericOverExtensionIso I A K).hom ≫ I.genericIso.hom ≫
      z ≫ C.targetComponentBaseChangeIso.inv) hC
  simp only [Category.assoc] at hC'
  have hT' := congrArg (fun z =>
    (Q.descendedGenericOverExtensionIso I A K).hom ≫ I.genericIso.hom ≫
      C.comparison.iso.inv ≫ z) hT
  dsimp only at hT'
  change _ ≫ (Q.descendedGenericOverExtensionIso I A K).hom ≫
      I.genericIso.hom ≫ C.comparison.iso.inv ≫
        C.targetComponentBaseChangeIso.inv = _
  exact h0'.trans (hI'.trans (hC'.trans hT'))

noncomputable def descendedTargetGenericComparisonHom
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    ICMGeometry.genericFibre Q.descendedComponent.structureMorphism ⟶
      C.targetComponentOverBase.carrier :=
  let hq := FiniteGroupQuotient.isFiniteLevelQuotient_of_isGlobalFpqcTorsor
    (A.genericScalarExtensionTorsor
      (ICMGeometry.genericFibre Q.descendedComponent.structureMorphism)
      (ICMGeometry.genericFibreStruct
        Q.descendedComponent.structureMorphism))
  hq.desc
    ((Q.descendedTargetGenericComparisonOverExtension I A K).hom ≫
      Limits.pullback.fst
        (C.targetComponentOverBase.inclusion ≫
          D.targetGenericShimuraVariety.structureMorphism)
        E.base.genericMap) (by
      intro sigma _
      rw [← Category.assoc,
        Q.descendedTargetGenericComparisonOverExtension_equivariant I A K]
      simp)

@[reassoc (attr := simp)]
theorem descendedTargetGenericComparisonHom_projection
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    Limits.pullback.fst
        (ICMGeometry.genericFibreStruct
          Q.descendedComponent.structureMorphism)
        E.base.genericMap ≫
      Q.descendedTargetGenericComparisonHom I A K =
    (Q.descendedTargetGenericComparisonOverExtension I A K).hom ≫
      Limits.pullback.fst
        (C.targetComponentOverBase.inclusion ≫
          D.targetGenericShimuraVariety.structureMorphism)
        E.base.genericMap := by
  let hq := FiniteGroupQuotient.isFiniteLevelQuotient_of_isGlobalFpqcTorsor
    (A.genericScalarExtensionTorsor
      (ICMGeometry.genericFibre Q.descendedComponent.structureMorphism)
      (ICMGeometry.genericFibreStruct
        Q.descendedComponent.structureMorphism))
  let g := (Q.descendedTargetGenericComparisonOverExtension I A K).hom ≫
    Limits.pullback.fst
      (C.targetComponentOverBase.inclusion ≫
        D.targetGenericShimuraVariety.structureMorphism)
      E.base.genericMap
  have hg : ∀ sigma ∈ (⊤ : Subgroup E.group),
      (E.genericBaseChangeAction
        (ICMGeometry.genericFibreStruct
          Q.descendedComponent.structureMorphism) sigma).toHom ≫ g = g := by
    intro sigma _
    dsimp only [g]
    rw [← Category.assoc,
      Q.descendedTargetGenericComparisonOverExtension_equivariant I A K]
    simp
  simpa [descendedTargetGenericComparisonHom, hq, g] using hq.proj_desc g hg

theorem descendedTargetGenericComparisonOverExtension_inv_equivariant
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) (sigma : E.group) :
    (E.genericBaseChangeAction
        (C.targetComponentOverBase.inclusion ≫
          D.targetGenericShimuraVariety.structureMorphism) sigma).toHom ≫
        (Q.descendedTargetGenericComparisonOverExtension I A K).inv =
      (Q.descendedTargetGenericComparisonOverExtension I A K).inv ≫
        (E.genericBaseChangeAction
          (ICMGeometry.genericFibreStruct
            Q.descendedComponent.structureMorphism) sigma).toHom := by
  apply (cancel_mono
    (Q.descendedTargetGenericComparisonOverExtension I A K).hom).mp
  simp only [Category.assoc]
  rw [Iso.inv_hom_id, Category.comp_id]
  rw [Q.descendedTargetGenericComparisonOverExtension_equivariant I A K]
  simp

noncomputable def descendedTargetGenericComparisonInv
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    C.targetComponentOverBase.carrier ⟶
      ICMGeometry.genericFibre Q.descendedComponent.structureMorphism :=
  let hq := FiniteGroupQuotient.isFiniteLevelQuotient_of_isGlobalFpqcTorsor
    (A.genericScalarExtensionTorsor C.targetComponentOverBase.carrier
      (C.targetComponentOverBase.inclusion ≫
        D.targetGenericShimuraVariety.structureMorphism))
  hq.desc
    ((Q.descendedTargetGenericComparisonOverExtension I A K).inv ≫
      Limits.pullback.fst
        (ICMGeometry.genericFibreStruct
          Q.descendedComponent.structureMorphism)
        E.base.genericMap) (by
      intro sigma _
      rw [← Category.assoc,
        Q.descendedTargetGenericComparisonOverExtension_inv_equivariant I A K]
      simp)

@[reassoc (attr := simp)]
theorem descendedTargetGenericComparisonInv_projection
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    Limits.pullback.fst
        (C.targetComponentOverBase.inclusion ≫
          D.targetGenericShimuraVariety.structureMorphism)
        E.base.genericMap ≫
      Q.descendedTargetGenericComparisonInv I A K =
    (Q.descendedTargetGenericComparisonOverExtension I A K).inv ≫
      Limits.pullback.fst
        (ICMGeometry.genericFibreStruct
          Q.descendedComponent.structureMorphism)
        E.base.genericMap := by
  let hq := FiniteGroupQuotient.isFiniteLevelQuotient_of_isGlobalFpqcTorsor
    (A.genericScalarExtensionTorsor C.targetComponentOverBase.carrier
      (C.targetComponentOverBase.inclusion ≫
        D.targetGenericShimuraVariety.structureMorphism))
  let g := (Q.descendedTargetGenericComparisonOverExtension I A K).inv ≫
    Limits.pullback.fst
      (ICMGeometry.genericFibreStruct
        Q.descendedComponent.structureMorphism)
      E.base.genericMap
  have hg : ∀ sigma ∈ (⊤ : Subgroup E.group),
      (E.genericBaseChangeAction
        (C.targetComponentOverBase.inclusion ≫
          D.targetGenericShimuraVariety.structureMorphism) sigma).toHom ≫ g = g := by
    intro sigma _
    dsimp only [g]
    rw [← Category.assoc,
      Q.descendedTargetGenericComparisonOverExtension_inv_equivariant I A K]
    simp
  simpa [descendedTargetGenericComparisonInv, hq, g] using hq.proj_desc g hg

theorem descendedTargetGenericComparisonHom_inv
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    Q.descendedTargetGenericComparisonHom I A K ≫
        Q.descendedTargetGenericComparisonInv I A K =
      𝟙 (ICMGeometry.genericFibre
        Q.descendedComponent.structureMorphism) := by
  let hq := FiniteGroupQuotient.isFiniteLevelQuotient_of_isGlobalFpqcTorsor
    (A.genericScalarExtensionTorsor
      (ICMGeometry.genericFibre Q.descendedComponent.structureMorphism)
      (ICMGeometry.genericFibreStruct
        Q.descendedComponent.structureMorphism))
  apply hq.hom_ext
  simp

theorem descendedTargetGenericComparisonInv_hom
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    Q.descendedTargetGenericComparisonInv I A K ≫
        Q.descendedTargetGenericComparisonHom I A K =
      𝟙 C.targetComponentOverBase.carrier := by
  let hq := FiniteGroupQuotient.isFiniteLevelQuotient_of_isGlobalFpqcTorsor
    (A.genericScalarExtensionTorsor C.targetComponentOverBase.carrier
      (C.targetComponentOverBase.inclusion ≫
        D.targetGenericShimuraVariety.structureMorphism))
  apply hq.hom_ext
  simp

noncomputable def descendedTargetGenericComparison
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    ICMGeometry.genericFibre Q.descendedComponent.structureMorphism ≅
      C.targetComponentOverBase.carrier where
  hom := Q.descendedTargetGenericComparisonHom I A K
  inv := Q.descendedTargetGenericComparisonInv I A K
  hom_inv_id := Q.descendedTargetGenericComparisonHom_inv I A K
  inv_hom_id := Q.descendedTargetGenericComparisonInv_hom I A K

theorem descendedTargetGenericComparison_over
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    (Q.descendedTargetGenericComparison I A K).hom ≫
        C.targetComponentOverBase.inclusion ≫
        D.targetGenericShimuraVariety.structureMorphism =
      ICMGeometry.genericFibreStruct
        Q.descendedComponent.structureMorphism := by
  let hq := FiniteGroupQuotient.isFiniteLevelQuotient_of_isGlobalFpqcTorsor
    (A.genericScalarExtensionTorsor
      (ICMGeometry.genericFibre Q.descendedComponent.structureMorphism)
      (ICMGeometry.genericFibreStruct
        Q.descendedComponent.structureMorphism))
  apply hq.hom_ext
  simp only [descendedTargetGenericComparison,
    Q.descendedTargetGenericComparisonHom_projection_assoc]
  rw [Limits.pullback.condition]
  rw [← Category.assoc
    (Q.descendedTargetGenericComparisonOverExtension I A K).hom,
    Q.descendedTargetGenericComparisonOverExtension_over I A K]
  exact Limits.pullback.condition.symm

/-- The inverse descended comparison is also over the target reflex field. -/
theorem descendedTargetGenericComparison_inv_over
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    (Q.descendedTargetGenericComparison I A K).inv ≫
        ICMGeometry.genericFibreStruct
          Q.descendedComponent.structureMorphism =
      C.targetComponentOverBase.inclusion ≫
        D.targetGenericShimuraVariety.structureMorphism := by
  rw [← Q.descendedTargetGenericComparison_over I A K]
  simp

/-- Transport the natural target-component stabilizer action to the generic
fibre of the Mumford-descended component. -/
noncomputable def descendedGenericStabilizerAction
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C) :
    FiniteLevel.HeckeAction H.stabilizer
      (ICMGeometry.genericFibreStruct
        Q.descendedComponent.structureMorphism) :=
  Va3GenericComponentComparison.transportAction
    (Q.descendedTargetGenericComparison I A K).symm
    (Q.descendedTargetGenericComparison_inv_over I A K) H.genericAction

/-- The transported generic action is conjugation by the proved component
comparison, so it is exactly the natural target Shimura action. -/
theorem descendedGenericStabilizerAction_toHom
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C) (gamma : H.stabilizer) :
    (Q.descendedGenericStabilizerAction I A K H gamma).toHom =
      (Q.descendedTargetGenericComparison I A K).hom ≫
        (H.genericAction gamma).toHom ≫
        (Q.descendedTargetGenericComparison I A K).inv := by
  rw [descendedGenericStabilizerAction,
    Va3GenericComponentComparison.transportAction_toHom]
  rfl

/-- **The target component stabilizer acts on `C_p`.**

Smoothness makes `C_p` an allowed healthy test object, and its newly proved
extension property extends every generic Hecke automorphism uniquely.  EP
uniqueness supplies the identity, multiplication, and inverse laws through
`ICMGeometry.extendGenericAction`; no integral action law is assumed. -/
noncomputable def descendedStabilizerAction
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C) :
    FiniteLevel.HeckeAction H.stabilizer
      Q.descendedComponent.structureMorphism :=
  ICMGeometry.extendGenericAction
    D.targetGenericShimuraVariety.testClass
    Q.descendedComponent.structureMorphism
    (Q.descendedComponent_smooth (I.galoisComponentDescentDatum A K))
    (I.descendedComponent_extensionProperty A K Q)
    (Q.descendedGenericStabilizerAction I A K H)

/-- On generic fibres, the integral stabilizer action is the transported
natural action with which the construction began. -/
theorem descendedStabilizerAction_generic
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C) (gamma : H.stabilizer) :
    ICMGeometry.genericFibreMap
        (Q.descendedStabilizerAction I A K H gamma).toHom
        (FiniteLevel.AutOver.toHom_over
          (Q.descendedStabilizerAction I A K H gamma)) =
      (Q.descendedGenericStabilizerAction I A K H gamma).toHom := by
  exact ICMGeometry.extendGenericAction_generic
    D.targetGenericShimuraVariety.testClass
    Q.descendedComponent.structureMorphism
    (Q.descendedComponent_smooth (I.galoisComponentDescentDatum A K))
    (I.descendedComponent_extensionProperty A K Q)
    (Q.descendedGenericStabilizerAction I A K H) gamma

/-- **Va3's compact-open quotient of the descended component.**

This is the remaining canonical-continuity input in the reduction to Va3
3.3.2.  It carries an actual categorical quotient by `𝒽₀`, and the
actual finite-etale tower and limit realization asserting that `C_p` is a
pro-etale cover of that quotient.  Smoothness and finite type are stated on
the actual quotient structure morphism.  It contains no ambient open
immersion, normalization, global target model, or ICM conclusion. -/
structure Va3TargetComponentCompactQuotientData
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C) where
  quotient : FiniteLevel.FiniteLevelQuotient
    (Q.descendedStabilizerAction I A K H) H.compactOpen.toSubgroup
  /-- Deligne continuity: the quotient projection is exhibited as the limit
  of an actual cofiltered tower of actual etale covers. -/
  realization : ProEtale.VasiuProEtaleCoverData quotient.proj
  /-- The compact quotient is smooth over the target reflex ring. -/
  quotient_smooth : Smooth quotient.structMor
  /-- The compact quotient is locally of finite type. -/
  quotient_locallyOfFiniteType : LocallyOfFiniteType quotient.structMor
  /-- Together with local finite type, this is finite type over the target
  reflex ring. -/
  quotient_quasiCompact : QuasiCompact quotient.structMor

namespace Va3TargetComponentCompactQuotientData

/-- The actual compact-open quotient projection is a Vasiu pro-etale cover,
derived from its carried tower and limit realization. -/
theorem projection_proEtale
    (R : Va3TargetComponentCompactQuotientData I A K Q H) :
    ProEtale.IsVasiuProEtaleCover R.quotient.proj :=
  ⟨R.realization⟩

/-- In particular the compact-open quotient projection is surjective. -/
theorem projection_surjective
    (R : Va3TargetComponentCompactQuotientData I A K Q H) :
    Surjective R.quotient.proj :=
  R.projection_proEtale.surjective

/-- In particular the compact-open quotient projection is flat: the
Deligne-continuity clause of Va3 6.2.3 says that it is a pro-étale *cover*,
and a cover is faithfully flat. -/
theorem projection_flat
    (R : Va3TargetComponentCompactQuotientData I A K Q H) :
    Flat R.quotient.proj :=
  R.projection_proEtale.flat

/-- The quotient projection is automatically a morphism over the target
reflex ring by the categorical quotient universal property. -/
theorem projection_over
    (R : Va3TargetComponentCompactQuotientData I A K Q H) :
    R.quotient.proj ≫ R.quotient.structMor =
      Q.descendedComponent.structureMorphism :=
  R.quotient.proj_structMor

end Va3TargetComponentCompactQuotientData

/-- **The integral component-induction model.**  This is the disjoint union
of one copy of the Mumford-descended component `C_p` for every distinct
ambient Hecke translate of its generic fibre. -/
noncomputable def componentInducedTargetModel
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C) :
    IntegralModelScheme D.targetPrime.localRing where
  carrier := ∐ fun _ : H.OrbitComponent => Q.descendedComponent.carrier
  structureMorphism := Limits.Sigma.desc fun _ : H.OrbitComponent =>
    Q.descendedComponent.structureMorphism

/-- Smoothness of `C_p` assembles over the disjoint component coproduct. -/
theorem componentInducedTargetModel_smooth
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C) :
    Smooth (Q.componentInducedTargetModel I A K H).structureMorphism := by
  apply IsZariskiLocalAtSource.sigmaDesc
  intro U
  exact Q.descendedComponent_smooth (I.galoisComponentDescentDatum A K)

/-- **The generic fibre of the integral component-induction model is the
full target Shimura variety.**  Base change first distributes over the
coproduct, each generic component is identified with the selected target
component, and Va3 3.3.2 identifies their Hecke translates with the ambient
Shimura variety. -/
noncomputable def componentInducedTargetGenericIso
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C) :
    ICMGeometry.genericFibre
        (Q.componentInducedTargetModel I A K H).structureMorphism ≅
      D.targetGenericShimuraVariety.carrier :=
  (ICMGeometry.sigmaPullbackIso
      (fun _ : H.OrbitComponent => Q.descendedComponent.carrier)
      (fun _ : H.OrbitComponent => Q.descendedComponent.structureMorphism)
      (ICMGeometry.genericInclusion D.targetPrime.localRing)).symm ≪≫
    Limits.Sigma.mapIso
      (fun _ : H.OrbitComponent =>
        Q.descendedTargetGenericComparison I A K) ≪≫
    asIso (Va3TargetComponentStabilizerData.componentInductionMap H)

/-- The assembled generic-fibre isomorphism respects the target reflex-field
structure morphisms. -/
theorem componentInducedTargetGenericIso_over
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K))
    (H : Va3TargetComponentStabilizerData D E C) :
    (Q.componentInducedTargetGenericIso I A K H).hom ≫
        D.targetGenericShimuraVariety.structureMorphism =
      ICMGeometry.genericFibreStruct
        (Q.componentInducedTargetModel I A K H).structureMorphism := by
  apply (cancel_epi (ICMGeometry.sigmaPullbackIso
    (fun _ : H.OrbitComponent => Q.descendedComponent.carrier)
    (fun _ : H.OrbitComponent => Q.descendedComponent.structureMorphism)
    (ICMGeometry.genericInclusion D.targetPrime.localRing)).hom).mp
  apply Limits.Sigma.hom_ext _ _ fun U => ?_
  simp [componentInducedTargetGenericIso, componentInducedTargetModel,
    ICMGeometry.genericFibreStruct]
  simpa only [Category.assoc] using
    Q.descendedTargetGenericComparison_over I A K

/-- **The descended generic-component isomorphism is the generic restriction
of the actual descended morphism to `M_{O_(v₂)}`.**

This is the source deduction immediately after effective Galois descent in
Va3 Lemma 6.2.3.  The canonical compatibility is known on `C''_p` over the
finite Galois field; the actual generic scalar-extension torsor is an
effective quotient, so equality descends to the target reflex field.  No
normalization or open-component conclusion is used. -/
theorem descendedTargetGenericComparison_toAmbient
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    (Q.descendedTargetGenericComparison I A K).hom ≫
        C.targetComponentOverBase.inclusion ≫
        (D.targetGenericToBaseChange D.targetGenericFunctoriality).hom =
      ICMGeometry.genericFibreProj
          Q.descendedComponent.structureMorphism ≫
        Q.descendedToAmbient I A K := by
  let hq := FiniteGroupQuotient.isFiniteLevelQuotient_of_isGlobalFpqcTorsor
    (A.genericScalarExtensionTorsor
      (ICMGeometry.genericFibre Q.descendedComponent.structureMorphism)
      (ICMGeometry.genericFibreStruct
        Q.descendedComponent.structureMorphism))
  apply hq.hom_ext
  simp only [descendedTargetGenericComparison,
    Q.descendedTargetGenericComparisonHom_projection_assoc]
  have hcomponent :
      C.targetComponentBaseChangeIso.inv ≫
          Limits.pullback.fst
            (C.targetComponentOverBase.inclusion ≫
              D.targetGenericShimuraVariety.structureMorphism)
            E.base.genericMap ≫
          C.targetComponentOverBase.inclusion =
        C.targetComponent.inclusion ≫
          Limits.pullback.fst
            D.targetGenericShimuraVariety.structureMorphism
            E.base.genericMap := by
    apply (cancel_epi C.targetComponentBaseChangeIso.hom).mp
    simp only [Iso.hom_inv_id_assoc]
    rw [← Category.assoc C.targetComponentBaseChangeIso.hom,
      C.targetComponentBaseChangeIso_commutes,
      E.targetComponentOverExtensionMap_fst]
  change (Q.descendedGenericOverExtensionIso I A K).hom ≫
      I.genericIso.hom ≫ C.comparison.iso.inv ≫
      C.targetComponentBaseChangeIso.inv ≫
      Limits.pullback.fst
          (C.targetComponentOverBase.inclusion ≫
            D.targetGenericShimuraVariety.structureMorphism)
          E.base.genericMap ≫
      C.targetComponentOverBase.inclusion ≫
      (D.targetGenericToBaseChange D.targetGenericFunctoriality).hom = _
  have hcomponentAmbient := congrArg (fun z => z ≫
    (D.targetGenericToBaseChange D.targetGenericFunctoriality).hom) hcomponent
  simp only [Category.assoc] at hcomponentAmbient ⊢
  rw [hcomponentAmbient]
  rw [← K.targetAmbientMap_eq]
  rw [← Q.projection_descendedToAmbient I A K]
  have hprojection := congrArg (fun z => z ≫
      Q.descendedToAmbient I A K)
    (Q.descendedGenericOverExtensionIso_proj_projection I A K)
  simpa only [Category.assoc] using hprojection

/-- **The generic fibre of the Mumford-descended component is a connected
component of the target generic Shimura variety.**

This is the next source deduction in Va3 Lemma 6.2.3 after the descended
generic comparison and its compatibility with `descendedToAmbient`: the
descended component `C_p` has generic fibre carried isomorphically onto the
selected component `C`, so it is itself a genuine connected component of
`Sh(G₂,X₂)/H_{2p}` over the target reflex field.  It is this component in
which the normalization is subsequently taken.

Nothing here assumes normalization, an open component of the constructed
target normalization, or any ICM conclusion. -/
noncomputable def descendedGenericComponent
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    SchemeConnectedComponent D.targetGenericShimuraVariety.carrier where
  carrier := ICMGeometry.genericFibre Q.descendedComponent.structureMorphism
  inclusion := (Q.descendedTargetGenericComparison I A K).hom ≫
    C.targetComponentOverBase.inclusion
  isOpenImmersion := by
    haveI := C.targetComponentOverBase.isOpenImmersion
    infer_instance
  isClosedImmersion := by
    haveI := C.targetComponentOverBase.isClosedImmersion
    infer_instance
  point := (Q.descendedTargetGenericComparison I A K).inv.base
    C.targetComponentOverBase.point
  range_eq_connectedComponent := by
    have hsurj : Function.Surjective
        (Q.descendedTargetGenericComparison I A K).hom.base :=
      (Scheme.homeoOfIso (Q.descendedTargetGenericComparison I A K)).surjective
    have he : ∀ x, (Q.descendedTargetGenericComparison I A K).hom.base
        ((Q.descendedTargetGenericComparison I A K).inv.base x) = x := fun x =>
      (Scheme.homeoOfIso
        (Q.descendedTargetGenericComparison I A K)).apply_symm_apply x
    have hrange : Set.range
        ((Q.descendedTargetGenericComparison I A K).hom ≫
          C.targetComponentOverBase.inclusion).base
        = Set.range C.targetComponentOverBase.inclusion.base := by
      rw [Scheme.Hom.comp_base]
      exact (hsurj.range_comp _)
    have hpt : ((Q.descendedTargetGenericComparison I A K).hom ≫
        C.targetComponentOverBase.inclusion).base
          ((Q.descendedTargetGenericComparison I A K).inv.base
            C.targetComponentOverBase.point)
        = C.targetComponentOverBase.inclusion.base
            C.targetComponentOverBase.point := by
      show C.targetComponentOverBase.inclusion.base
          ((Q.descendedTargetGenericComparison I A K).hom.base
            ((Q.descendedTargetGenericComparison I A K).inv.base
              C.targetComponentOverBase.point))
        = C.targetComponentOverBase.inclusion.base
            C.targetComponentOverBase.point
      rw [he]
    rw [hrange, hpt]
    exact C.targetComponentOverBase.range_eq_connectedComponent

/-- The descended generic component lies over the target reflex field. -/
theorem descendedGenericComponent_over
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    (Q.descendedGenericComponent I A K).inclusion ≫
        D.targetGenericShimuraVariety.structureMorphism =
      ICMGeometry.genericFibreStruct
        Q.descendedComponent.structureMorphism := by
  simpa only [descendedGenericComponent, Category.assoc] using
    Q.descendedTargetGenericComparison_over I A K

/-- **The descended component maps to `M_{O_(v₂)}` compatibly with its
generic component.**  This is `descendedTargetGenericComparison_toAmbient`
stated against `descendedGenericComponent`, which is the form the
normalization step consumes: the generic fibre of `C_p`, viewed inside
`Sh(G₂,X₂)/H_{2p}` through its own connected component, followed by the
generic-to-model map, is the generic restriction of `descendedToAmbient`. -/
theorem descendedGenericComponent_inclusion_toAmbient
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    (Q.descendedGenericComponent I A K).inclusion ≫
        (D.targetGenericToBaseChange D.targetGenericFunctoriality).hom =
      ICMGeometry.genericFibreProj
          Q.descendedComponent.structureMorphism ≫
        Q.descendedToAmbient I A K := by
  simpa only [descendedGenericComponent, Category.assoc] using
    Q.descendedTargetGenericComparison_toAmbient I A K

/-! ### The relative normalization comparison for the descended component

The preceding integrality theorem and generic-factorization equation now put
`C_p` under Mathlib's universal property of relative normalization.  The
resulting morphism is the canonical finite birational comparison whose
isomorphism is the remaining regularity/normality step in Va3's argument. -/

/-- The normalization datum for the selected target generic component.  Its
generic object is literally the generic fibre of `C_p`, mapped into the
ambient target-prime model through the proved component inclusion. -/
noncomputable def descendedGenericComponentNormalizationData
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    SchemeNormalization.SchemeNormalizationData
      (ICMGeometry.baseScheme D.targetPrime.localRing) where
  model := D.baseModelOverTargetPrime.carrier
  modelToBase := D.baseModelOverTargetPrime.structureMorphism
  generic := (Q.descendedGenericComponent I A K).carrier
  genericToModel := (Q.descendedGenericComponent I A K).inclusion ≫
    (D.targetGenericToBaseChange D.targetGenericFunctoriality).hom

/-- **The Mumford-descended smooth component is the relative normalization of
the ambient target model in its selected generic component.**  Smoothness
identifies `C_p` with its normalization in its own generic fibre, and the
proved integrality of `C_p ⟶ M_{O_(v₂)}` then gives the claim by
transitivity of relative normalization. -/
theorem descendedToAmbient_isNormalization
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    SchemeNormalization.IsNormalizationOfIn
      (Q.descendedGenericComponentNormalizationData I A K).genericToModel
      (Q.descendedToAmbient I A K) := by
  let r := Q.descendedComponent.structureMorphism
  let j := ICMGeometry.genericFibreProj r
  let q := Q.descendedToAmbient I A K
  letI : QuasiCompact (ICMGeometry.genericInclusion
      D.targetPrime.localRing) :=
    genericInclusion_quasiCompact D.targetPrime.localRing
  letI : QuasiSeparated (ICMGeometry.genericInclusion
      D.targetPrime.localRing) :=
    genericInclusion_quasiSeparated D.targetPrime.localRing
  letI : QuasiCompact j := by
    change QuasiCompact (Limits.pullback.fst r
      (ICMGeometry.genericInclusion D.targetPrime.localRing))
    infer_instance
  letI : QuasiSeparated j := by
    change QuasiSeparated (Limits.pullback.fst r
      (ICMGeometry.genericInclusion D.targetPrime.localRing))
    infer_instance
  have hj : SchemeNormalization.IsNormalizationOfIn j
      (𝟙 Q.descendedComponent.carrier) :=
    smooth_genericFibreProj_isNormalization_id r
      (Q.descendedComponent_smooth (I.galoisComponentDescentDatum A K))
  letI : IsIntegralHom q := Q.descendedToAmbient_integral I A K
  have h := SchemeNormalization.IsNormalizationOfIn.comp_integral_id j q hj
  convert h using 1
  exact Q.descendedGenericComponent_inclusion_toAmbient I A K

/-- The canonical map from the relative normalization of the ambient model in
the selected generic component to the Mumford-descended integral component.
It exists because `descendedToAmbient` is now proved integral. -/
noncomputable def normalizationToDescendedComponent
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    (Q.descendedGenericComponentNormalizationData I A K).normalization ⟶
      Q.descendedComponent.carrier := by
  letI : IsIntegralHom (Q.descendedToAmbient I A K) :=
    Q.descendedToAmbient_integral I A K
  exact (Q.descendedGenericComponentNormalizationData I A K).desc
    (ICMGeometry.genericFibreProj
      Q.descendedComponent.structureMorphism)
    (Q.descendedToAmbient I A K)
    (Q.descendedGenericComponent_inclusion_toAmbient I A K)

/-- The canonical comparison lies over the ambient target-prime model. -/
theorem normalizationToDescendedComponent_toAmbient
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    Q.normalizationToDescendedComponent I A K ≫
        Q.descendedToAmbient I A K =
      (Q.descendedGenericComponentNormalizationData I A K).nu := by
  letI : IsIntegralHom (Q.descendedToAmbient I A K) :=
    Q.descendedToAmbient_integral I A K
  exact (Q.descendedGenericComponentNormalizationData I A K).desc_comp
    (ICMGeometry.genericFibreProj
      Q.descendedComponent.structureMorphism)
    (Q.descendedToAmbient I A K)
    (Q.descendedGenericComponent_inclusion_toAmbient I A K)

/-- On the selected generic component, the canonical normalization comparison
is exactly the generic-fibre projection into `C_p`. -/
theorem toNormalization_normalizationToDescendedComponent
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    (Q.descendedGenericComponentNormalizationData I A K).toNormalization ≫
        Q.normalizationToDescendedComponent I A K =
      ICMGeometry.genericFibreProj
        Q.descendedComponent.structureMorphism := by
  letI : IsIntegralHom (Q.descendedToAmbient I A K) :=
    Q.descendedToAmbient_integral I A K
  exact (Q.descendedGenericComponentNormalizationData I A K).toNormalization_desc
    (ICMGeometry.genericFibreProj
      Q.descendedComponent.structureMorphism)
    (Q.descendedToAmbient I A K)
    (Q.descendedGenericComponent_inclusion_toAmbient I A K)

/-- The canonical normalization comparison is an isomorphism.  This is the
precise scheme-theoretic form of the smooth-normal component identification
in Va3 Lemma 6.2.3. -/
theorem normalizationToDescendedComponent_isIso
    (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
    (K : I.BaseChangeCompatibility)
    (Q : Va3EffectiveGaloisComponentDescent
      (I.galoisComponentDescentDatum A K)) :
    IsIso (Q.normalizationToDescendedComponent I A K) := by
  let r := Q.descendedComponent.structureMorphism
  let j := ICMGeometry.genericFibreProj r
  let q := Q.descendedToAmbient I A K
  letI : QuasiCompact j := by
    change QuasiCompact (Limits.pullback.fst r
      (ICMGeometry.genericInclusion D.targetPrime.localRing))
    infer_instance
  letI : QuasiSeparated j := by
    change QuasiSeparated (Limits.pullback.fst r
      (ICMGeometry.genericInclusion D.targetPrime.localRing))
    infer_instance
  have hj : SchemeNormalization.IsNormalizationOfIn j
      (𝟙 Q.descendedComponent.carrier) :=
    smooth_genericFibreProj_isNormalization_id r
      (Q.descendedComponent_smooth (I.galoisComponentDescentDatum A K))
  letI : IsIntegralHom q := Q.descendedToAmbient_integral I A K
  change IsIso
    (((Q.descendedGenericComponentNormalizationData I A K).genericToModel
      ).normalizationDesc j q
        (Q.descendedGenericComponent_inclusion_toAmbient I A K))
  exact SchemeNormalization.normalizationDesc_isIso_of_factorization
    (Q.descendedGenericComponentNormalizationData I A K).genericToModel
    j q (Q.descendedGenericComponent_inclusion_toAmbient I A K) hj

end Va3EffectiveGaloisComponentDescent

/-- **The exact strict-henselian component comparison object named in Va3,
Lemma 6.2.3.**

This is a target statement/object for the next source deduction, not an
external theorem field: it selects genuine represented components of the
actual source model and the actual constructed target normalization after
base change to the common strict henselization, together with an actual
isomorphism over that base.  Constructing this object from the finite Shimura
comparison and effective Galois descent is the remaining Va3 proof step. -/
structure Va3StrictHenselianComponentComparison
    {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (H : Va3CommonStrictHenselization D)
    (g : GenericToModelMap D.targetGenericShimuraVariety.carrier
      D.baseModelOverTargetPrime.carrier) where
  sourceComponent : SchemeConnectedComponent H.sourceModel.carrier
  targetComponent : SchemeConnectedComponent (H.targetModel g).carrier
  comparison : SchemeConnectedComponentIsoOver H.sourceModel (H.targetModel g)
    sourceComponent targetComponent

/-- **A surjectively covered integral open immersion is clopen.**

Suppose `N → U → Y` has surjective first map, the second map is an open
immersion, and the composite is integral.  Integrality makes the composite
universally closed.  Universal closedness descends across a surjective
precomposition, so `U → Y` has closed image.  An open immersion is already a
preimmersion; closed image therefore upgrades it to a closed immersion.

This is the exact scheme-theoretic argument behind the word "closed" in
GST's "open closed subscheme": once the normalization covers the selected
open component surjectively, closedness is not an additional source theorem. -/
theorem isClosedImmersion_of_isOpenImmersion_of_surjective_of_comp_isIntegral
    {N U Y : Scheme.{v}} (n : N ⟶ U) (i : U ⟶ Y)
    (hopen : IsOpenImmersion i) (hsurj : Surjective n)
    (hint : IsIntegralHom (n ≫ i)) : IsClosedImmersion i := by
  letI : IsOpenImmersion i := hopen
  letI : Surjective n := hsurj
  letI : IsIntegralHom (n ≫ i) := hint
  letI : UniversallyClosed i := UniversallyClosed.of_comp_surjective n i
  exact IsClosedImmersion.of_isPreimmersion i i.isClosedMap.isClosed_range

/-- **The transfer theorem of GST §8.2.4, built from the proof of [Va3, Lem. 6.2.3] /
[Va6, Prop. 2.4.3] — not the statement of Lemma 6.2.3** (audit N09 of
`VASIU_HOSTILE_AUDIT_2026-09-20_ROUND2.md`).  Lemma 6.2.3 is an equivalence (the model
of one quadruple exists and has the EP iff the other's does) together with a clause on
connected components over `O_(v)^sh`; this structure has different hypotheses and a
one-directional conclusion.

Inputs, all actual: `M₁` is a pro-étale cover of `M`; `E(G₁,X₁) = E(G,X)`;
`E(G,X) ≤ E(G₂,X₂)`; `G₁^der ≅ G₂^der`; `G₂^der → G^der` is an isogeny.

The target generic morphism is constructed above from source-level Shimura
functoriality and the base ICM. Output, all actual: an actual scheme `U` with
an actual open immersion into the actual base change `M_{O_(v₂)}`, and an actual morphism
`M₂ ⟶ U` which is a pro-étale cover, realizes the normalization of
`M_{O_(v₂)}` in `Sh(G₂,X₂)/H_{2p}`, and makes `M₂` an integral canonical model
of `(G₂,X₂,H_{2p},v₂)`.  Closedness of `U → M_{O_(v₂)}` follows from
the preceding theorem, because the normalization morphism is integral and the
pro-étale cover is surjective.

The conclusion asserts the single-object `IsIntegralCanonicalModel` — including
the extension property — at the finite level `H_{2p}`, which is false for real
non-compact targets (audit item 1).  The corrected statement is
`Va3Lemma623SourceFaithfulTransferTheorem` (`RequestProject.Conditional.FiniteLevelOfICM`),
which this one implies. -/
structure Va3Lemma623TransferTheorem {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B) where
  /-- The implication itself. -/
  apply_theorem :
    ProEtale.IsVasiuProEtaleCover D.coverNormalization →
    S.reflexField D.hodgeCover.coverDatum = S.reflexField D.hodgeCover.adjointDatum →
    (S.reflexField D.hodgeCover.adjointDatum).field ≤ (S.reflexField D.targetDatum).field →
    D.coverDerivedIdentification.IsIsomorphism →
    AffineGroupHopf.Hom.IsCentralIsogeny D.derivedIsogeny →
    ∃ (U : Scheme.{0})
      (i : U ⟶ D.baseModelOverTargetPrime.carrier)
      (n : (D.targetNormalizationModel
        (D.targetGenericToBaseChange D.targetGenericFunctoriality)).carrier ⟶ U),
      IsOpenImmersion i ∧ ProEtale.IsVasiuProEtaleCover n ∧
        n ≫ i = D.targetNormalizationMorphism
          (D.targetGenericToBaseChange D.targetGenericFunctoriality) ∧
        B.IsIntegralCanonicalModel D.targetGroup
          D.targetFiniteAdelicLevel D.targetDatum
          (S.reflexField D.targetDatum) D.targetPrime
          (D.targetNormalizationModel
            (D.targetGenericToBaseChange D.targetGenericFunctoriality))

/-! ## 8. The corrected preabelian endpoint -/

/-- **GST §8.2.4 on the corrected carrier.**

From the corrected transfer data and the one named external theorem one
obtains, for the actual represented groups, actual reflex primes and actual
schemes involved:

* the actual inclusion `E(G₁,X₁) ≤ E(G₂,X₂)` of actual number fields, *proved*
  from the actual identification `E(G₁,X₁) = E(G,X)`;
* an actual scheme `M₂` over the actual `Spec O_(v₂)`, an actual open **and**
  closed immersion `U ↪ M_{O_(v₂)}` (Mathlib's actual `IsOpenImmersion` and
  `IsClosedImmersion`), and an actual morphism `M₂ ⟶ U` which is a pro-étale
  cover — claim (i) of the source;
* `M₂` realizes the actual normalization of `M_{O_(v₂)}` in `Sh(G₂,X₂)/H_{2p}`
  and is an integral canonical model of `(G₂,X₂,H_{2p},v₂)` — claim (ii);
* the actual `AlgebraicGeometry.Smooth`ness of `M₂` over `Spec O_(v₂)`,
  *derived* from the concrete ICM witness in (ii).

Classification: TYPE_FAITHFUL_BLUEPRINT.  It is not TYPE_EXACT: canonical
Shimura varieties and their cited finite-map functoriality theorem, plus the
strict-henselian component/descent transfer theorem itself, are external.
Pro-étaleness, target normalization, and ICM properties are concrete. What has been removed is the
`BARE_PROP_PLACEHOLDER` architecture: there is no `Prop` field with a witness
anywhere in the carrier, and every external predicate is indexed by actual
mathematical objects. -/
theorem gst_8_2_4_preabelian_transfer {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B)
    (Tr : Va3Lemma623TransferTheorem D) :
    (S.reflexField D.hodgeCover.coverDatum).field ≤ (S.reflexField D.targetDatum).field ∧
      ∃ (M₂ : IntegralModelScheme D.targetPrime.localRing) (U : Scheme.{0})
        (i : U ⟶ D.baseModelOverTargetPrime.carrier) (n : M₂.carrier ⟶ U)
        (g : GenericToModelMap D.targetGenericShimuraVariety.carrier
          D.baseModelOverTargetPrime.carrier),
        IsOpenImmersion i ∧ IsClosedImmersion i ∧
          ProEtale.IsVasiuProEtaleCover n ∧
          SchemeNormalization.IsNormalizationOfIn g.hom (n ≫ i) ∧
          B.IsIntegralCanonicalModel D.targetGroup
            D.targetFiniteAdelicLevel D.targetDatum
            (S.reflexField D.targetDatum) D.targetPrime M₂ ∧
          Smooth M₂.structureMorphism := by
  refine ⟨D.coverReflexField_le_target, ?_⟩
  let g := D.targetGenericToBaseChange D.targetGenericFunctoriality
  obtain ⟨U, i, n, hopen, hpro, hfactor, hicm⟩ :=
    Tr.apply_theorem D.coverModel_proEtale D.coverReflexField_eq D.baseReflexField_le
      D.coverDerivedIdentification_isIso D.derivedIsogeny_isCentralIsogeny
  have hcompIntegral : IsIntegralHom (n ≫ i) := by
    rw [hfactor]
    exact D.targetNormalizationMorphism_integral g
  have hclosed : IsClosedImmersion i :=
    isClosedImmersion_of_isOpenImmersion_of_surjective_of_comp_isIntegral
      n i hopen hpro.surjective hcompIntegral
  refine ⟨D.targetNormalizationModel g, U, i, n, g, hopen, hclosed, hpro, ?_, hicm,
    B.icm_smooth hicm⟩
  rw [hfactor]
  exact D.targetNormalization_isNormalization g

/-- Weak structural consequences of the corrected transfer carrier.

Every inhabitant supplies a finite-type coordinate Hopf algebra, a
finite-dimensional reflex field, a prime, schemes with structure morphisms,
and a smooth base model.  These conclusions rule out the literal
all-`PUnit`/all-`True` encoding, but they are not an anti-degeneracy theorem:
the represented satisfiability model below uses a trivial group, a point model,
and identity maps.  Mathematical nontriviality is imposed separately by
`HonestM1Witness`. -/
theorem CorrectedPreabelianTransferData.actual_content {B : ModelGeometryBoundary.{v} S}
    (D : CorrectedPreabelianTransferData p hp S Lb B) :
    Algebra.FiniteType ℚ D.targetGroup.Coord ∧
      FiniteDimensional ℚ (S.reflexField D.targetDatum).field ∧
      D.targetPrime.prime.IsPrime ∧
      Smooth D.baseModel.structureMorphism ∧
      D.coverNormalization ≫ D.baseModel.structureMorphism = D.coverModel.structureMorphism :=
  ⟨D.targetGroup.finiteTypeCoord, (S.reflexField D.targetDatum).finiteDimensional,
    D.targetPrime.isPrime, D.baseModel_smooth, D.coverNormalization_over⟩

/-! ## 9. Satisfiability probe using represented objects

The old carrier could be inhabited by selecting `PUnit` for every type and
`True` for every proposition.  The model below instead supplies represented
schemes, a prime ideal, a localization, and etale transitions, reusing the
represented good-Hodge-cover model of Job B.  It is deliberately degenerate
and proves only that the corrected interface is satisfiable; it does not prove
the anti-vacuity conditions required by `HonestM1Witness`. -/

namespace RepresentedPreabelianTransferModel

open RepresentedHodgeCoverModel

/-- The actual prime of the actual reflex field `ℚ` used by the model. -/
noncomputable def prime : ReflexPrimeDatum ReflexNumberField.rat :=
  ReflexPrimeDatum.some ReflexNumberField.rat

/-- **The interpreted model-geometry boundary.**

The external generic Shimura variety is chosen concretely as the actual generic base
  `Spec Frac(O_(w))`, with the smooth healthy-regular test class.  Consequently
  `IsIntegralCanonicalModel` is the repository's concrete generic-fibre and
  extension-property predicate; it is no longer interpreted by this boundary.

Every *actual* notion used by the carrier (smoothness, étaleness, open and
closed immersions, the schemes themselves, the prime, the localization) still
has to be exhibited. -/
noncomputable def geometryBoundary : ModelGeometryBoundary.{0} shimuraBoundary where
  healthyRegularTestClass := fun _ w =>
    ICMGeometry.HealthyRegularTestClass.smoothTestClass w.localRing
  genericShimuraVariety := fun _ _ _ _ w =>
    { testClass := ICMGeometry.HealthyRegularTestClass.smoothTestClass w.localRing
      carrier := ICMGeometry.genericBase w.localRing
      structureMorphism := 𝟙 _ }
  genericShimuraVariety_testClass := by
    intros
    rfl
  finiteMapFunctoriality := by
    intro G₁ G₂ X₁ X₂ H₁ H₂ v₁ v₂ f
    haveI : IsIso (Limits.pullback.snd (𝟙 (ICMGeometry.genericBase v₂.localRing))
        f.genericBaseMap) := by
      infer_instance
    exact
      { hom := inv (Limits.pullback.snd
          (𝟙 (ICMGeometry.genericBase v₂.localRing)) f.genericBaseMap)
        commutes := by simp
        integral := by infer_instance }

noncomputable def targetDerivedEmbedding :
    AffineGroupHopf.Hom
      (AffineGroupHopf.ClosedSubgroup.whole G).toAffineGroup G :=
  (AffineGroupHopf.ClosedSubgroup.whole G).inclusion

theorem targetDerivedEmbedding_isClosedImmersion :
    Function.Surjective targetDerivedEmbedding :=
  AffineGroupHopf.ClosedSubgroup.inclusion_isClosedImmersion _

noncomputable def targetDerivedImage : G.ClosedSubgroup :=
  DerivedImageData.image targetDerivedEmbedding
    targetDerivedEmbedding_isClosedImmersion

noncomputable def targetDerivedIso :
    AffineGroupHopf.Hom
      (AffineGroupHopf.ClosedSubgroup.whole G).toAffineGroup
      targetDerivedImage.toAffineGroup :=
  DerivedImageData.identification targetDerivedEmbedding
    targetDerivedEmbedding_isClosedImmersion

theorem targetDerivedIso_isIso : targetDerivedIso.IsIsomorphism :=
  DerivedImageData.identification_isIso targetDerivedEmbedding
    targetDerivedEmbedding_isClosedImmersion

/-- **The corrected preabelian transfer data, inhabited by actual objects.**

The reflex fields are actual number fields, the prime is an actual prime ideal
of the actual ring of integers `𝓞 ℚ`, `O_(v)` is an actual localization, the
models are the actual affine schemes `Spec O_(v)` with their actual identity
structure morphisms, the finite-level tower has actual identity transitions
(actually étale), the groups are actual Hopf objects and the levels actual
subgroups of actual point groups.

Note that `geometryBoundary.icm_smooth` is now a theorem of the concrete ICM
definition: the model must exhibit the actual generic-fibre isomorphism and
extension property. -/
noncomputable def data :
    CorrectedPreabelianTransferData 5 prime_five shimuraBoundary embeddingBoundary
      geometryBoundary where
  hodgeCover := RepresentedHodgeCoverModel.data
  targetGroup := G
  targetDatum := PUnit.unit
  targetIsShimuraPair := trivial
  targetToBase := AffineGroupHopf.Hom.id G
  targetToBase_mapsDatum := trivial
  coverDerivedEmbedding := targetDerivedEmbedding
  coverDerivedEmbedding_isClosedImmersion := targetDerivedEmbedding_isClosedImmersion
  coverDerivedToBase_isCentralIsogeny := by
    let φ := (AffineGroupHopf.ClosedSubgroup.whole
        RepresentedHodgeCoverModel.data.adjointGroup).factorMap
      (AffineGroupHopf.Hom.comp (AffineGroupHopf.Hom.id G)
        targetDerivedEmbedding)
      (by
        intro a ha
        rw [AffineGroupHopf.ClosedSubgroup.whole_ideal,
          HopfIdeal.bot_toIdeal, Ideal.mem_bot] at ha
        rw [ha, map_zero])
    change φ.IsCentralIsogeny
    have hsource : Function.Surjective
        (algebraMap ℚ
          RepresentedHodgeCoverModel.data.coverDerived.toAffineGroup.Coord) :=
      AffineGroupHopf.ClosedSubgroup.algebraMap_toAffineGroup_surjective
        RepresentedHodgeCoverModel.data.coverDerived algebraMap_G_surjective
    have htarget : Function.Surjective
        (algebraMap ℚ
          (AffineGroupHopf.ClosedSubgroup.whole
            RepresentedHodgeCoverModel.data.adjointGroup).toAffineGroup.Coord) :=
      AffineGroupHopf.ClosedSubgroup.algebraMap_toAffineGroup_surjective
        _ algebraMap_G_surjective
    refine ⟨hasCentralFiniteFlatKernel_of_algebraMap_surjective φ hsource,
      AffineGroupHopf.Hom.IsFppfSurjective.of_coord_bijective ?_⟩
    constructor
    · intro a b hab
      obtain ⟨r, rfl⟩ := htarget a
      obtain ⟨s, rfl⟩ := htarget b
      have hrs : r = s := by
        have h := congrArg
          (Bialgebra.counitAlgHom ℚ
            RepresentedHodgeCoverModel.data.coverDerived.toAffineGroup.Coord) hab
        simpa using h
      rw [hrs]
    · intro a
      obtain ⟨r, rfl⟩ := hsource a
      exact ⟨algebraMap ℚ
        (AffineGroupHopf.ClosedSubgroup.whole
          RepresentedHodgeCoverModel.data.adjointGroup).toAffineGroup.Coord r,
        ((φ : (AffineGroupHopf.ClosedSubgroup.whole
          RepresentedHodgeCoverModel.data.adjointGroup).toAffineGroup.Coord →ₐ[ℚ]
          (AffineGroupHopf.ClosedSubgroup.whole G).toAffineGroup.Coord).commutes r)⟩
  targetIntegralModel := integralModel
  targetIntegralModel_isUnramifiedAtP := integralModel_isUnramified
  targetPAdicLevel := PAdicLevel.top
  targetPAdicLevel_isHyperspecial := by
    ext x
    simp [PAdicLevel.top, IntegralModelAtP.padicIntegralLevel]
    refine ⟨1, ?_⟩
    exact (subsingleton_G_points _).elim _ _
  targetAwayFromPLevel := AwayFromPLevel.top
  targetFiniteAdelicLevel := FiniteAdelicLevel.top
  targetToBasePAdicLevelCompatibility := by
    simp [PAdicLevel.MapsTo, PAdicLevel.top, RepresentedHodgeCoverModel.data]
  targetToBaseAwayFromPLevelCompatibility := by
    simp [AwayFromPLevel.MapsTo, AwayFromPLevel.top, RepresentedHodgeCoverModel.data]
  targetToBaseFiniteAdelicLevelCompatibility := by
    simp [FiniteAdelicLevel.MapsTo, FiniteAdelicLevel.top,
      RepresentedHodgeCoverModel.data]
  targetToCover := AffineGroupHopf.Hom.id G
  targetToCover_mapsDatum := trivial
  targetToCover_coverDerivedEmbedding_commutes := by
    apply AffineGroupHopf.Hom.ext
    intro x
    obtain ⟨r, rfl⟩ := algebraMap_G_surjective x
    exact ((((AffineGroupHopf.Hom.comp (AffineGroupHopf.Hom.id G)
        targetDerivedEmbedding) :
          G.Coord →ₐc[ℚ]
            (AffineGroupHopf.ClosedSubgroup.whole G).toAffineGroup.Coord) :
          G.Coord →ₐ[ℚ]
            (AffineGroupHopf.ClosedSubgroup.whole G).toAffineGroup.Coord).commutes r).trans
      (((((AffineGroupHopf.ClosedSubgroup.whole G).inclusion) :
          G.Coord →ₐc[ℚ]
            (AffineGroupHopf.ClosedSubgroup.whole G).toAffineGroup.Coord) :
          G.Coord →ₐ[ℚ]
            (AffineGroupHopf.ClosedSubgroup.whole G).toAffineGroup.Coord).commutes r).symm
  targetToCoverPAdicLevelCompatibility := by
    simp [PAdicLevel.MapsTo, PAdicLevel.top, RepresentedHodgeCoverModel.data]
  targetToCoverAwayFromPLevelCompatibility := by
    simp [AwayFromPLevel.MapsTo, AwayFromPLevel.top, RepresentedHodgeCoverModel.data]
  targetToCoverFiniteAdelicLevelCompatibility := by
    simp [FiniteAdelicLevel.MapsTo, FiniteAdelicLevel.top,
      RepresentedHodgeCoverModel.data]
  toricReflexField_le_adjoint := le_rfl
  baseReflexField_le := le_rfl
  basePrime := prime
  baseModel := IntegralModelScheme.affine _
  baseGenericIso := ICMGeometry.idGenericIso _
  baseModel_isSmoothIntegralModel := (ICMGeometry.isIntegralCanonicalModel_id
    (ICMGeometry.HealthyRegularTestClass.smoothTestClass _)).toIsSmoothIntegralModel
  baseModel_allLevelEP := ⟨ICMGeometry.AllLevelCoverWithEP.ofHasExtensionProperty
    (ICMGeometry.isIntegralCanonicalModel_id
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass _)).extensionProperty⟩
  baseTower := FiniteLevelTower.const _
  coverModel := IntegralModelScheme.affine _
  coverGenericToBaseModel := genericInclusionMap prime.localRing
  coverNormalization := 𝟙 _
  coverNormalization_over := Category.id_comp _
  coverNormalization_isNormalization := by
    simpa [IntegralModelScheme.affine] using
      (genericInclusion_isNormalization_id prime.localRing)
  coverModel_proEtale := ProEtale.isVasiuProEtaleCover_id _
  coverGenericIso := ICMGeometry.idGenericIso _
  coverModel_isSmoothIntegralModel := (ICMGeometry.isIntegralCanonicalModel_id
    (ICMGeometry.HealthyRegularTestClass.smoothTestClass _)).toIsSmoothIntegralModel
  coverAllLevel := ICMGeometry.AllLevelCoverWithEP.ofHasExtensionProperty
    (ICMGeometry.isIntegralCanonicalModel_id
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass _)).extensionProperty
  coverAllLevel_healthy := by
    change Smooth (𝟙 _ ≫ _)
    rw [Category.id_comp]
    exact (ICMGeometry.isIntegralCanonicalModel_id
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass _)).smooth
  coverAllLevel_integral := by
    change IsIntegralHom (𝟙 _)
    infer_instance

@[simp]
theorem data_targetPrime : data.targetPrime = prime := by
  simp [CorrectedPreabelianTransferData.targetPrime, data]

/-- In the represented reflexive case the arithmetic local-ring extension
`O_(v) ⟶ O_(v₂)` used by the target base change is the canonical
equivalence induced by the equality of the two prime records. -/
theorem data_localizationHom :
    data.localizationHom =
      (ReflexPrimeDatum.localRingEquivOfEq data_targetPrime.symm).toRingHom := by
  exact ReflexPrimeDatum.localizationHom_eq_localRingEquivOfEq
    data.baseReflexField_le data_targetPrime.symm data.targetPrime_liesOver

/-- Consequently the projection from the actual target-prime base change back
to the base model is an isomorphism. This is the first geometric reduction of
the Va3 transfer theorem in its identity/reflexive case. -/
theorem data_baseModelOverTargetPrime_projection_isIso :
    IsIso (Limits.pullback.fst data.baseModel.structureMorphism
      (Spec.map (CommRingCat.ofHom data.localizationHom))) := by
  haveI : IsIso (Spec.map (CommRingCat.ofHom data.localizationHom)) := by
    rw [data_localizationHom]
    change IsIso (Spec.map
      (ReflexPrimeDatum.localRingEquivOfEq data_targetPrime.symm).toCommRingCatIso.hom)
    infer_instance
  infer_instance

/-- The structure morphism of that reflexive base change is also an
isomorphism: geometrically the base-changed model is again `Spec O_(v)`. -/
theorem data_baseModelOverTargetPrime_structure_isIso :
    IsIso data.baseModelOverTargetPrime.structureMorphism := by
  change IsIso (Limits.pullback.snd data.baseModel.structureMorphism
    (Spec.map (CommRingCat.ofHom data.localizationHom)))
  haveI : IsIso data.baseModel.structureMorphism := by
    change IsIso (𝟙 (Spec (CommRingCat.of prime.localRing)))
    infer_instance
  infer_instance

/-- Generic Shimura functoriality in the represented reflexive case.  Since
both represented Shimura varieties are their generic arithmetic bases, the
required morphism is the inverse of the second projection from the pullback
of the identity map. -/
noncomputable def data_targetGenericFunctoriality :
    data.TargetGenericFunctoriality := by
  haveI : IsIso (Limits.pullback.snd
      data.baseGenericShimuraVariety.structureMorphism data.genericBaseMap) := by
    change IsIso (Limits.pullback.snd (𝟙 _) data.genericBaseMap)
    infer_instance
  exact
    { hom := inv (Limits.pullback.snd
      data.baseGenericShimuraVariety.structureMorphism data.genericBaseMap)
      commutes := by
        change inv (Limits.pullback.snd (𝟙 _) data.genericBaseMap) ≫
            Limits.pullback.snd (𝟙 _) data.genericBaseMap = 𝟙 _
        simp
      integral := by infer_instance }

/-- The identity/reflexive transfer case has an actual map from the target
generic Shimura variety into the target-prime base change. It is obtained by
the generic inclusion followed by the inverse of the base-change structure
isomorphism, rather than supplied as an external witness. -/
noncomputable def data_targetGenericToBaseChange : GenericToModelMap
    data.targetGenericShimuraVariety.carrier
    data.baseModelOverTargetPrime.carrier := by
  letI : IsIso data.baseModelOverTargetPrime.structureMorphism :=
    data_baseModelOverTargetPrime_structure_isIso
  exact
    { hom := (genericInclusionMap data.targetPrime.localRing).hom ≫
        inv data.baseModelOverTargetPrime.structureMorphism
      quasiCompact := by infer_instance
      quasiSeparated := by infer_instance }

/-- The constructed target generic map lies over the ordinary inclusion of
the fraction-field point into `Spec O_(v)`. -/
theorem data_targetGenericToBaseChange_over :
    data_targetGenericToBaseChange.hom ≫
        data.baseModelOverTargetPrime.structureMorphism =
      (genericInclusionMap data.targetPrime.localRing).hom := by
  letI : IsIso data.baseModelOverTargetPrime.structureMorphism :=
    data_baseModelOverTargetPrime_structure_isIso
  simp [data_targetGenericToBaseChange]

/-- The generic morphism constructed by the finite-map functoriality boundary
is the previously verified reflexive generic morphism.  This identifies the
source-functorial construction with the normalization calculation used by the
represented Va3 theorem. -/
theorem data_targetGenericToBaseChange_fromFunctoriality :
    data.targetGenericToBaseChange data.targetGenericFunctoriality =
      data_targetGenericToBaseChange := by
  letI : IsIso data.baseModelOverTargetPrime.structureMorphism :=
    data_baseModelOverTargetPrime_structure_isIso
  apply GenericToModelMap.ext
  apply (cancel_mono data.baseModelOverTargetPrime.structureMorphism).mp
  rw [data.targetGenericToBaseChange_over]
  change (𝟙 _) ≫ ICMGeometry.genericInclusion data.targetPrime.localRing = _
  rw [Category.id_comp, data_targetGenericToBaseChange_over]
  rfl

/-- In the reflexive identity case, the target-prime base-changed model is
itself the relative normalization of its target generic fibre. This is the
normalization clause of Va3 Lemma 6.2.3, obtained by transporting the
integrally-closed DVR calculation across the base-change isomorphism. -/
theorem data_targetNormalization_isNormalization :
    SchemeNormalization.IsNormalizationOfIn data_targetGenericToBaseChange.hom
      (𝟙 data.baseModelOverTargetPrime.carrier) := by
  letI : IsIso data.baseModelOverTargetPrime.structureMorphism :=
    data_baseModelOverTargetPrime_structure_isIso
  let f := data.baseModelOverTargetPrime.structureMorphism
  have h := SchemeNormalization.IsNormalizationOfIn.postcompose_iso
    (genericInclusionMap data.targetPrime.localRing).hom
    (genericInclusion_isNormalization_id data.targetPrime.localRing) (asIso f).symm
  have h' := SchemeNormalization.IsNormalizationOfIn.precompose_iso
    data_targetGenericToBaseChange.hom h (asIso f)
  simpa [data_targetGenericToBaseChange, f] using h'

/-- The generic fibre of the reflexive target-prime base change is actually
isomorphic to the represented target Shimura variety `Spec Frac(O_(v))`. -/
noncomputable def data_targetGenericIso :
    ICMGeometry.genericFibre data.baseModelOverTargetPrime.structureMorphism ≅
      data.targetGenericShimuraVariety.carrier := by
  letI : IsIso data.baseModelOverTargetPrime.structureMorphism :=
    data_baseModelOverTargetPrime_structure_isIso
  change ICMGeometry.genericFibre data.baseModelOverTargetPrime.structureMorphism ≅
    ICMGeometry.genericBase data.targetPrime.localRing
  exact ICMGeometry.genericIsoOfModelIso
    (ICMGeometry.idGenericIso data.targetPrime.localRing)
    (asIso data.baseModelOverTargetPrime.structureMorphism).symm
    (by simp [ICMGeometry.baseScheme])

/-- The reflexive target-prime base change is an actual integral canonical
model. Its extension property is transported from the identity model along
the structure isomorphism. -/
theorem data_baseModelOverTargetPrime_isICM :
    geometryBoundary.IsIntegralCanonicalModel data.targetGroup
      data.targetFiniteAdelicLevel data.targetDatum
      (shimuraBoundary.reflexField data.targetDatum) data.targetPrime
      data.baseModelOverTargetPrime := by
  letI : IsIso data.baseModelOverTargetPrime.structureMorphism :=
    data_baseModelOverTargetPrime_structure_isIso
  refine ⟨data_targetGenericIso, ?_⟩
  exact ICMGeometry.IsIntegralCanonicalModel.of_iso
    (ICMGeometry.isIntegralCanonicalModel_id
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass data.targetPrime.localRing))
    (asIso data.baseModelOverTargetPrime.structureMorphism).symm
    (by simp [ICMGeometry.baseScheme])

/-- **A proved Va3 6.2.3 transfer theorem for the reflexive represented
datum.** The target normalization, pro-étale cover, open-closed locus, and
integral canonical model are all the actual reflexive base change. Thus this
instance no longer consumes the external transfer theorem boundary. -/
noncomputable def transferTheorem : Va3Lemma623TransferTheorem data where
  apply_theorem := by
    intro _ _ _ _ _
    rw [data_targetGenericToBaseChange_fromFunctoriality]
    let g := data_targetGenericToBaseChange
    obtain ⟨e, he⟩ := data_targetNormalization_isNormalization
    refine ⟨data.baseModelOverTargetPrime.carrier, 𝟙 _, e.inv, ?_⟩
    refine ⟨by infer_instance,
      ProEtale.isVasiuProEtaleCover_of_iso e.symm
        (ProEtale.isVasiuProEtaleCover_id _), ?_, ?_⟩
    · change e.inv ≫ 𝟙 _ = (data.targetNormalizationData g).nu
      rw [Category.comp_id]
      apply (cancel_epi e.hom).mp
      simpa [g] using he.symm
    · exact ModelGeometryBoundary.IsIntegralCanonicalModel.of_iso geometryBoundary
        data_baseModelOverTargetPrime_isICM e (by
          change e.hom ≫ (data.targetNormalizationData g).nu ≫
              data.baseModelOverTargetPrime.structureMorphism =
            data.baseModelOverTargetPrime.structureMorphism
          rw [← Category.assoc, show e.hom ≫ (data.targetNormalizationData g).nu = 𝟙 _ by
            simpa [g] using he, Category.id_comp])

/-- The corrected GST/Va3 endpoint for the represented datum follows with no
external transfer-theorem argument. -/
noncomputable def represented_transfer_conclusion :=
  gst_8_2_4_preabelian_transfer data transferTheorem

/-- **The endpoint applies to actual objects.**  Anti-vacuity witness for
`gst_8_2_4_preabelian_transfer`: the corrected carrier is inhabited, so the
endpoint is not a statement about an empty type, and the actual smoothness
conclusion is actually available. -/
theorem endpoint_holds :
    ∃ D : CorrectedPreabelianTransferData 5 prime_five shimuraBoundary embeddingBoundary
        geometryBoundary,
      Smooth D.baseModel.structureMorphism :=
  ⟨data, data.baseModel_smooth⟩

/-! ### The concrete predicates are restrictive

The two theorems below show that the concrete pro-étale and ICM definitions
each reject actual objects.
The witness is the actual empty scheme `Spec 0` over the actual `Spec ℚ` and
over the actual `Spec O_(v)`. -/

/-- The actual morphism `Spec 0 ⟶ Spec ℚ` of actual schemes: the source is the
actual empty scheme, so this morphism is actually not surjective. -/
noncomputable def emptyToRat : Spec (CommRingCat.of PUnit.{1}) ⟶ Spec (CommRingCat.of ℚ) :=
  Spec.map (CommRingCat.punitIsTerminal.from (CommRingCat.of ℚ))

/-- `Spec 0 ⟶ Spec ℚ` is actually not surjective: its source has no points and
its target has one. -/
theorem not_surjective_emptyToRat : ¬ Surjective emptyToRat := by
  intro h
  obtain ⟨y⟩ := (inferInstance : Nonempty ↥(Spec (CommRingCat.of ℚ)))
  obtain ⟨x, -⟩ := h.1 y
  exact (inferInstance : IsEmpty ↥(Spec (CommRingCat.of PUnit.{1}))).elim x

/-- **The concrete pro-étale predicate is not `True`.** There is an actual
morphism of actual schemes that it rejects. -/
theorem vasiuProEtaleCover_not_trivial :
    ¬ ∀ {X Y : Scheme.{0}} (f : X ⟶ Y), ProEtale.IsVasiuProEtaleCover f :=
  fun h => not_surjective_emptyToRat (h emptyToRat).surjective

/-- The actual model over `Spec O_(v)` whose carrier is the actual empty scheme
`Spec 0`. -/
noncomputable def emptyModel : IntegralModelScheme prime.localRing where
  carrier := Spec (CommRingCat.of PUnit.{1})
  structureMorphism := Spec.map (CommRingCat.punitIsTerminal.from (CommRingCat.of prime.localRing))

/-- **The interpreted integral-canonical-model predicate is not `True`.**  The
actual empty model over the actual `Spec O_(v)` is actually rejected by it:
its carrier has no points, while `Spec O_(v)` has at least one. -/
theorem geometryBoundary_isIntegralCanonicalModel_not_trivial :
    ¬ ∀ M : IntegralModelScheme prime.localRing,
        geometryBoundary.IsIntegralCanonicalModel G FiniteAdelicLevel.top
          PUnit.unit ReflexNumberField.rat prime M := by
  intro h
  obtain ⟨e, he⟩ := h emptyModel
  obtain ⟨y⟩ := (inferInstance : Nonempty ↥(Spec (CommRingCat.of prime.localRing)))
  obtain ⟨x, -⟩ := he.surjective.1 y
  exact (inferInstance : IsEmpty ↥(Spec (CommRingCat.of PUnit.{1}))).elim x

end RepresentedPreabelianTransferModel

/-! ## 10. Regression guards for the inversion

The corrected carrier must not silently regrow the bare-`Prop` vocabulary of
`CorrectedPreabelianSourceData`.  The fixtures below record, as checked error
messages, that the replaced fields do not exist on the new structure. -/

section InversionRegression

/--
error: Unknown constant `VasiuICM.CorrectedPreabelianTransferData.SourceNormalization`
-/
#guard_msgs in
#check @VasiuICM.CorrectedPreabelianTransferData.SourceNormalization

/--
error: Unknown constant `VasiuICM.CorrectedPreabelianTransferData.TargetNormalization`
-/
#guard_msgs in
#check @VasiuICM.CorrectedPreabelianTransferData.TargetNormalization

/--
error: Unknown constant `VasiuICM.CorrectedPreabelianTransferData.LowerIntegralModel`
-/
#guard_msgs in
#check @VasiuICM.CorrectedPreabelianTransferData.LowerIntegralModel

/--
error: Unknown constant `VasiuICM.CorrectedPreabelianTransferData.SourceReflexFieldIdentification`
-/
#guard_msgs in
#check @VasiuICM.CorrectedPreabelianTransferData.SourceReflexFieldIdentification

/--
error: Unknown constant `VasiuICM.CorrectedPreabelianTransferData.TargetReflexFieldIdentification`
-/
#guard_msgs in
#check @VasiuICM.CorrectedPreabelianTransferData.TargetReflexFieldIdentification

/--
error: Unknown constant `VasiuICM.CorrectedPreabelianTransferData.SourceHyperspecialIdentification`
-/
#guard_msgs in
#check @VasiuICM.CorrectedPreabelianTransferData.SourceHyperspecialIdentification

/--
error: Unknown constant `VasiuICM.CorrectedPreabelianTransferData.TargetHyperspecialIdentification`
-/
#guard_msgs in
#check @VasiuICM.CorrectedPreabelianTransferData.TargetHyperspecialIdentification

/--
error: Unknown constant `VasiuICM.CorrectedPreabelianTransferData.FiniteLevel`
-/
#guard_msgs in
#check @VasiuICM.CorrectedPreabelianTransferData.FiniteLevel

end InversionRegression

end VasiuICM

#print axioms VasiuICM.gst_8_2_4_preabelian_transfer
#print axioms VasiuICM.CorrectedPreabelianTransferData.actual_content
#print axioms VasiuICM.SchemeConnectedComponentIsoOver.symm
#print axioms VasiuICM.RepresentedPreabelianTransferModel.endpoint_holds
#print axioms
  VasiuICM.RepresentedPreabelianTransferModel.vasiuProEtaleCover_not_trivial
#print axioms
  VasiuICM.RepresentedPreabelianTransferModel.geometryBoundary_isIntegralCanonicalModel_not_trivial
