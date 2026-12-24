import RequestProject.Conditional.CorrectedHodgeCoverSourceData
import RequestProject.Concrete.ReflexPrimeArithmeticBase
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

/- `ReflexNumberField.instNumberField` is defined in
`RequestProject/Concrete/ReflexPrimeArithmeticBase.lean`. -/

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
      simpa [ReflexNumberField.ringOfIntegersAlgebra] using!
        ReflexNumberField.ringOfIntegersHom_injective h)
  letI : Algebra E.field F.field :=
    (IntermediateField.inclusion h).toRingHom.toAlgebra
  refine ⟨Algebra.intNorm (𝓞 E.field) (𝓞 F.field) x,
    (Algebra.intNorm_ne_zero (A := 𝓞 E.field) (B := 𝓞 F.field)).2 hx, ?_⟩
  simpa [ReflexNumberField.ringOfIntegersAlgebra] using!
    (Algebra.dvd_algebraMap_intNorm_self (𝓞 E.field) (𝓞 F.field) x)

/- `ReflexPrimeDatum`, its `isPrime` instance and `ReflexPrimeDatum.localRing`
(Vasiu's `v` and `O_(v)`) are defined in
`RequestProject/Concrete/ReflexPrimeArithmeticBase.lean`. -/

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
  · simpa using! (IsLocalization.injective (S := v.localRing)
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
      simpa [mem_nonZeroDivisors_iff_ne_zero] using! ha
    simpa [mem_nonZeroDivisors_iff_ne_zero] using!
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

/- Mathlib v4.31: instance search now gives `FractionRing (Localization.AtPrime p)` its
`Localization.AtPrime p`-algebra structure through the instance for fraction rings of
algebras over `R`, not the localization's own one.  The two agree. -/
theorem atPrime_fractionRing_algebraMap_eq_v431'
    {R : Type*} [CommRing R] [IsDomain R] (p : Ideal R) [p.IsPrime]
    (a : Localization.AtPrime p) :
    algebraMap (Localization.AtPrime p) (FractionRing (Localization.AtPrime p)) a =
      @algebraMap (Localization.AtPrime p) (FractionRing (Localization.AtPrime p)) _ _
        OreLocalization.instAlgebra a := by
  let A := Localization.AtPrime p
  have h := IsLocalization.ringHom_ext (M := p.primeCompl) (S := A)
    (j := algebraMap A (FractionRing A))
    (k := @algebraMap A (FractionRing A) _ _ OreLocalization.instAlgebra) (by
      ext r
      simp only [RingHom.comp_apply, RingHom.algebraMap_toAlgebra, IsLocalization.lift_eq]
      rw [← IsScalarTower.algebraMap_apply]
      all_goals rfl)
  exact congrArg (fun f : A →+* FractionRing A => f a) h

theorem atPrime_fractionRing_nonempty_v431
    {R : Type*} [CommRing R] [IsDomain R] (p : Ideal R) [p.IsPrime] :
    Nonempty (FractionRing (Localization.AtPrime p) ≃ₐ[Localization.AtPrime p]
      FractionRing R) := by
  classical
  let A := Localization.AtPrime p
  have key := atPrime_fractionRing_algebraMap_eq_v431' p
  have hE : ∃ E : FractionRing A ≃+* FractionRing R, ∀ a : A,
      E (@algebraMap A (FractionRing A) _ _ OreLocalization.instAlgebra a) =
        algebraMap A (FractionRing R) a := by
    letI : Algebra A (FractionRing A) := OreLocalization.instAlgebra
    let e := IsLocalization.algEquiv (nonZeroDivisors A) (FractionRing A) (FractionRing R)
    exact ⟨e.toRingEquiv, fun a => e.commutes a⟩
  obtain ⟨E, hE⟩ := hE
  -- Mathlib Dec 2026: `AlgEquiv` records the scalar action itself; the statement's action is the
  -- localization's own, so build the equivalence with that algebra structure.
  letI : Algebra A (FractionRing A) := OreLocalization.instAlgebra
  exact ⟨AlgEquiv.ofCommutes (e := E) hE⟩

/-- The fraction field of a prime localization is canonically equivalent to
the fraction field of the original domain, with Mathlib's distinguished
`AtPrime` algebra structure. -/
noncomputable def ReflexPrimeDatum.localFractionEquiv {E : ReflexNumberField}
    (v : ReflexPrimeDatum E) :
    FractionRing v.localRing ≃+* FractionRing (𝓞 E.field) :=
  (Classical.choice (show Nonempty
      (FractionRing v.localRing ≃ₐ[v.localRing]
        FractionRing (𝓞 E.field)) by
    exact atPrime_fractionRing_nonempty_v431 v.prime)).toRingEquiv

/-- The local fraction-field equivalence respects the canonical map from the
prime localization. -/
theorem ReflexPrimeDatum.localFractionEquiv_algebraMap
    {E : ReflexNumberField} (v : ReflexPrimeDatum E) (x : v.localRing) :
    v.localFractionEquiv
        (algebraMap v.localRing (FractionRing v.localRing) x) =
      algebraMap v.localRing (FractionRing (𝓞 E.field)) x := by
  -- Mathlib Dec 2026: the equivalence carries the localization's own algebra structure.
  unfold ReflexPrimeDatum.localFractionEquiv
  rw [atPrime_fractionRing_algebraMap_eq_v431' v.prime x]
  letI : Algebra v.localRing (FractionRing v.localRing) := OreLocalization.instAlgebra
  exact (Classical.choice (show Nonempty
      (FractionRing v.localRing ≃ₐ[v.localRing]
        FractionRing (𝓞 E.field)) by
    exact atPrime_fractionRing_nonempty_v431 v.prime)).commutes x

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
  -- Mathlib v4.31: compare the two algebra structures on the fraction fields first.
  have h := ReflexPrimeDatum.fractionRingHom_algebraMap hvw x
  try simp only [atPrime_fractionRing_algebraMap_eq_v431'] at h
  simpa [instAlgebraAtPrimeFractionRing] using! h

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
    (h.symm ▸ v).LiesOver (by simpa [h] using! i) w := by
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
  -- Mathlib v4.31: `convert` leaves the identity comparison of the base maps.
  all_goals first
    | rfl
    | (congr 1; ext x; rfl)
    | with_unfolding_all rfl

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
  all_goals first
    | rfl
    | (ext x; rfl)
    | with_unfolding_all rfl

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
  -- Mathlib v4.31: `simp` no longer unfolds the action; it is `equiv.symm` by definition.
  exact U.equiv.apply_symm_apply _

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
  all_goals first
    | exact hs.symm
    | rfl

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

end VasiuICM
