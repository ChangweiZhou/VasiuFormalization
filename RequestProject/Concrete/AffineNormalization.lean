import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.NumberTheory.NumberField.Basic

/-!
# Affine normalization: the normalization of `Spec A` in a generic algebra `L`

## The source clause being formalized

Both sources use *relative* normalization, never "normality of the model
itself":

* [Va3, 6.1.2 (Theorem)] — "`(G₁,X₁,H₁,v₁)` has an integral canonical model
  `𝓜₁` … obtained by taking **the normalization of `𝓜_{O_(v₁)}` in the ring of
  fractions `𝓡` of `Sh_{H₁}(G₁,X₁)`**.  The scheme `𝓜₁` is a pro-étale cover of
  an open closed subscheme of `𝓜_{O_(v₁)}`."
* [Va3, 3.2.15] — "`𝓜` is **the normalization of the Zariski closure of
  `Sh_H(G,X)` in `𝓜₁ O_(v)`**".
* [Va3, 6.2.3] (the lemma quoted by GST §8.2.4) — its proof uses the
  normalization `E(Gᵢ,Xᵢ)_{(p)}` of `ℤ_{(p)}` **in** the reflex field
  `E(Gᵢ,Xᵢ)`; this is literally the affine case treated here.
* [GST, ST.tex, proof of Cor. 8.2.3 / §8.2.4] — "we can speak about the
  normalization `𝓝₁` of `𝓝` in (the ring of fractions of)
  `Sh(G_{1,ℚ},X₁)/H_{1p}`", and "the normalization of `𝓜_{O_(v₂)}` in
  `Sh(G_{2,ℚ},X₂)/H_{2p}` is (i) a pro-étale cover of an open closed subscheme
  of `𝓜_{O_(v₂)}` and (ii) an integral canonical model of `(G_{2,ℚ},X₂,X₂,v₂)`".

So the datum always consists of **three** distinct objects:

1. a base model `M` (affinely: a ring `A`),
2. a specified *generic object* — the ring of fractions `𝓡` of a finite-level
   Shimura variety, an extension of the ring of fractions of `M` (affinely: an
   `A`-algebra `L`),
3. the **normalization of `M` in that generic object** (affinely:
   `integralClosure A L`).

This file formalizes point 3 in the affine case, as an actual construction, and
proves the standard package around it.  The distinction between (1), (2), (3)
is preserved throughout: the generic algebra `L` is *always* an explicit
argument, never `FractionRing A` by default.

## Main definitions

* `VasiuICM.AffineNormalization.ringNormalizationIn A L` — the actual
  `integralClosure A L`, i.e. the coordinate ring of the normalization of
  `Spec A` in `Spec L`.
* `VasiuICM.AffineNormalization.specNormalizationIn A L` — the actual scheme
  `Spec (integralClosure A L)`.
* `VasiuICM.AffineNormalization.normalizationMorphism A L` — the actual scheme
  morphism `Spec (integralClosure A L) ⟶ Spec A`.
* `VasiuICM.AffineNormalization.localizationNormalizationHom` — the actual ring
  homomorphism `integralClosure R S → integralClosure Rf Sf` induced by a
  localization.

## Main theorems

* `isIntegral_ringNormalizationIn`, `mem_ringNormalizationIn_iff`: the
  construction really is the set of integral elements.
* `ringNormalizationIn_universal`: the universal property among `A`-subalgebras
  of `L` (largest integral one).
* `ringNormalizationIn_idem`, `isIntegrallyClosed_ringNormalizationIn`:
  idempotence and normality.
* `normalizationMorphism_isIntegralHom`: the actual scheme morphism is an
  actual integral morphism (Mathlib's `IsIntegralHom`).
* `isFractionRing_ringNormalizationIn`, `fractionRingEquiv`: generic-fibre
  recovery — for a finite extension `L` of the fraction field `K` of a domain
  `A`, the normalization has generic fibre exactly `L`.
* `isLocalization_ringNormalizationIn`: normalization commutes with
  localization, `S⁻¹(integralClosure A L) = integralClosure (S⁻¹A) (S⁻¹L)`.
* `ringNormalizationIn_self_of_isIntegrallyClosed` and
  `ringNormalizationOfIntegers`, `ringNormalizationIn_prodRat_ne_bot`:
  nonvacuity examples.
-/

namespace VasiuICM.AffineNormalization

open AlgebraicGeometry CategoryTheory

universe u v

/-! ## 1. The actual affine normalization -/

/-- **The normalization of `A` in `L`** ([Va3, 6.1.2]: "the normalization of
`𝓜_{O_(v₁)}` in the ring of fractions `𝓡`"), in the affine case where the base
model is `Spec A` and the specified generic object is `Spec L`.

This is an *actual* construction: the integral closure of `A` in the specified
generic `A`-algebra `L`.  It is deliberately **not** `integralClosure A
(FractionRing A)`: the source normalizes *in a specified extension* of the ring
of fractions. -/
@[reducible] def ringNormalizationIn (A : Type u) (L : Type v) [CommRing A] [CommRing L]
    [Algebra A L] : Subalgebra A L :=
  integralClosure A L

variable {A : Type u} {L : Type v} [CommRing A] [CommRing L] [Algebra A L]

/-- Membership in the normalization is *integrality*, by construction
(the affine content of "normalization" in [Va3, 6.1.2]). -/
theorem mem_ringNormalizationIn_iff {x : L} :
    x ∈ ringNormalizationIn A L ↔ IsIntegral A x := Iff.rfl

/-- Every element of the normalization of `A` in `L` is integral over `A`. -/
theorem isIntegral_of_mem_ringNormalizationIn {x : L}
    (hx : x ∈ ringNormalizationIn A L) : IsIntegral A x := hx

/-- The normalization is an integral `A`-algebra: `algebraMap A A^nor` is
integral.  (Affine shadow of "the morphism `𝓝 → 𝓜_{O_(v)}` … is finite", the
first half — integrality — of [Va3, proof of Prop. 3.4.1] as quoted in
GST ST.tex.) -/
instance isIntegral_ringNormalizationIn :
    Algebra.IsIntegral A (ringNormalizationIn A L) :=
  ⟨fun x => integralClosure.isIntegral x⟩

/-- The structural map `A → A^nor`. -/
theorem algebraMap_mem_ringNormalizationIn (a : A) :
    algebraMap A L a ∈ ringNormalizationIn A L :=
  (ringNormalizationIn A L).algebraMap_mem a

/-- **Universal property at the level of subalgebras.**  The normalization of
`A` in `L` contains every `A`-subalgebra of `L` all of whose elements are
integral over `A`, and is itself such a subalgebra; i.e. it is the largest
integral `A`-subalgebra of the specified generic algebra. -/
theorem ringNormalizationIn_universal (B : Subalgebra A L) :
    B ≤ ringNormalizationIn A L ↔ Algebra.IsIntegral A B :=
  le_integralClosure_iff_isIntegral

/-- The normalization of `A` in `L` is integrally closed in `L`: normalizing
twice changes nothing ([Va3] uses this implicitly whenever it re-normalizes an
already normalized model). -/
theorem ringNormalizationIn_idem :
    ringNormalizationIn (ringNormalizationIn A L) L = ⊥ :=
  integralClosure_idem

/-- Compatibility with actual ring/algebra equivalences of the *generic*
object: an `A`-algebra equivalence `L ≃ₐ[A] L'` induces an actual `A`-algebra
equivalence of the two normalizations.  (In the source, the generic object is
only specified up to canonical isomorphism.) -/
noncomputable def congrGeneric {L' : Type v} [CommRing L'] [Algebra A L']
    (e : L ≃ₐ[A] L') : ringNormalizationIn A L ≃ₐ[A] ringNormalizationIn A L' :=
  e.mapIntegralClosure

@[simp]
theorem congrGeneric_apply {L' : Type v} [CommRing L'] [Algebra A L']
    (e : L ≃ₐ[A] L') (x : ringNormalizationIn A L) :
    ((congrGeneric e x : L') : L') = e (x : L) := rfl

/-- **Compatibility with actual ring equivalences.**  If the base ring and the
specified generic algebra are both replaced by isomorphic ones, compatibly with
the structural maps, then the two normalizations are actually isomorphic.  This
is what lets one replace `A` and `L` by the global sections of `Spec A` and
`Spec L` (used in `RequestProject/Conditional/SchemeNormalization.lean` to
identify Mathlib's scheme-theoretic normalization with this affine one). -/
noncomputable def congrRingEquiv {R : Type u} {S : Type v} {A' : Type u} {L' : Type v}
    [CommRing R] [CommRing S] [CommRing A'] [CommRing L'] [Algebra R S] [Algebra A' L']
    (e₁ : R ≃+* A') (e₂ : S ≃+* L')
    (h : (algebraMap A' L').comp (e₁ : R →+* A') = (e₂ : S →+* L').comp (algebraMap R S)) :
    ringNormalizationIn R S ≃+* ringNormalizationIn A' L' := by
  have h' : (algebraMap R S).comp (e₁.symm : A' →+* R)
      = (e₂.symm : L' →+* S).comp (algebraMap A' L') := by
    ext x
    apply e₂.injective
    have hx := congrArg (fun f => f (e₁.symm x)) h
    simp only [RingHom.comp_apply] at hx ⊢
    simpa using! hx.symm
  exact RingEquiv.ofRingHom
    ((e₂ : S →+* L').restrict _ _ (fun x hx => hx.map_of_comp_eq (e₁ : R →+* A') (e₂ : S →+* L') h))
    ((e₂.symm : L' →+* S).restrict _ _
      (fun x hx => hx.map_of_comp_eq (e₁.symm : A' →+* R) (e₂.symm : L' →+* S) h'))
    (by ext x; simp [RingHom.restrict]) (by ext x; simp [RingHom.restrict])

@[simp]
theorem congrRingEquiv_apply {R : Type u} {S : Type v} {A' : Type u} {L' : Type v}
    [CommRing R] [CommRing S] [CommRing A'] [CommRing L'] [Algebra R S] [Algebra A' L']
    (e₁ : R ≃+* A') (e₂ : S ≃+* L')
    (h : (algebraMap A' L').comp (e₁ : R →+* A') = (e₂ : S →+* L').comp (algebraMap R S))
    (x : ringNormalizationIn R S) :
    ((congrRingEquiv e₁ e₂ h x : L')) = e₂ (x : S) := rfl

/-! ## 2. The actual affine scheme and the actual normalization morphism -/

section SchemeLevel

variable {A L : Type u} [CommRing A] [CommRing L] [Algebra A L]

/-- **The normalization scheme** `Spec(A^nor)` — an actual `Scheme`, the affine
case of the object called "the normalization of `𝓜` in `𝓡`" in
[Va3, 6.1.2]. -/
noncomputable def specNormalizationIn (A L : Type u) [CommRing A] [CommRing L]
    [Algebra A L] : Scheme.{u} :=
  Spec (CommRingCat.of (ringNormalizationIn A L))

/-- **The actual normalization morphism** `ν : Spec(A^nor) ⟶ Spec A`, the
affine case of the morphism `𝓝 → 𝓜_{O_(v)}` of [Va3, proof of Prop. 3.4.1]. -/
noncomputable def normalizationMorphism (A L : Type u) [CommRing A] [CommRing L]
    [Algebra A L] : specNormalizationIn A L ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (ringNormalizationIn A L)))

/-- The actual normalization morphism is an actual **integral** morphism of
schemes (Mathlib's `AlgebraicGeometry.IsIntegralHom`).  This is the part of
"the morphism `𝓝 → 𝓜_{O_(v)}` of `O_(v)`-schemes is finite"
([Va3, proof of Prop. 3.4.1], quoted in GST ST.tex) which holds with **no**
finiteness hypothesis at all. -/
instance normalizationMorphism_isIntegralHom :
    IsIntegralHom (normalizationMorphism A L) := by
  rw [normalizationMorphism, IsIntegralHom.SpecMap_iff]
  exact fun x => integralClosure.isIntegral x

/-- Finiteness of the normalization morphism, **once** the corresponding ring
map is finite.  The hypothesis is not automatic; see
`SCHEME_NORMALIZATION_IMPLEMENTATION_REPORT.md`. -/
theorem normalizationMorphism_isFinite
    (h : (CommRingCat.ofHom (algebraMap A (ringNormalizationIn A L))).hom.Finite) :
    IsFinite (normalizationMorphism A L) := by
  rw [normalizationMorphism, IsFinite.SpecMap_iff]
  exact h

end SchemeLevel

/-! ## 3. Generic-fibre recovery

[Va3, 6.1.2] normalizes *in* `𝓡`, and the resulting scheme has `Spec 𝓡` as its
generic fibre.  Affinely: the fraction field of `A^nor` is exactly `L`, as soon
as `L` is a finite extension of the fraction field `K` of the domain `A`.

Note the three objects are kept apart: `A` (base), `K = Frac A`, and `L` (the
specified generic algebra, a finite extension of `K`). -/

section GenericFibre

variable (K : Type u) {A L : Type u} [CommRing A] [IsDomain A] [Field K] [Field L]
  [Algebra A K] [IsFractionRing A K] [Algebra A L] [Algebra K L] [IsScalarTower A K L]

/-- **Generic-fibre recovery.**  If the specified generic object `L` is a
finite extension of the fraction field `K` of the base domain `A`, then the
normalization of `A` in `L` has `L` itself as its ring of fractions.  This is
the affine form of "`𝓜₁` has generic fibre `Sh_{H₁}(G₁,X₁)`" in
[Va3, 6.1.2]. -/
theorem isFractionRing_ringNormalizationIn [FiniteDimensional K L] :
    IsFractionRing (ringNormalizationIn A L) L :=
  integralClosure.isFractionRing_of_finite_extension K L

/-- The actual algebra equivalence exhibiting generic-fibre recovery:
`Frac(A^nor) ≃ L`. -/
noncomputable def fractionRingEquiv [FiniteDimensional K L] :
    FractionRing (ringNormalizationIn A L) ≃ₐ[ringNormalizationIn A L] L :=
  letI := isFractionRing_ringNormalizationIn K (A := A) (L := L)
  FractionRing.algEquiv (ringNormalizationIn A L) L

/-- The normalization taken in a finite extension of the fraction field is an
actual **normal** (integrally closed) domain — the "normal" in "normalization".
[Va3, 3.2.3] requires the integral canonical model to be normal. -/
theorem isIntegrallyClosed_ringNormalizationIn [FiniteDimensional K L] :
    IsIntegrallyClosed (ringNormalizationIn A L) :=
  integralClosure.isIntegrallyClosedOfFiniteExtension K

end GenericFibre

/-! ## 4. Localization compatibility

This is the compatibility Vasiu needs when passing from `O_E` to `O_(v)`: the
model is normalized over the localized arithmetic base, and the source freely
identifies the two operations ([Va3, 6.1.2] normalizes `𝓜_{O_(v₁)}`, i.e. the
*localized* base change of a model over the ring of integers).

We construct the actual comparison homomorphism and prove the actual
localization statement. -/

section Localization

variable {R S Rf Sf : Type u} [CommRing R] [CommRing S] [CommRing Rf] [CommRing Sf]
  [Algebra R S] [Algebra R Rf] [Algebra S Sf] [Algebra Rf Sf] [Algebra R Sf]
  [IsScalarTower R S Sf] [IsScalarTower R Rf Sf]

/-- The actual comparison homomorphism
`integralClosure R S → integralClosure Rf Sf`, i.e. "normalize, then localize"
maps into "localize, then normalize". -/
noncomputable def localizationNormalizationHom :
    ringNormalizationIn R S →+* ringNormalizationIn Rf Sf :=
  (algebraMap S Sf).restrict _ _ fun _ hx =>
    (hx.map (IsScalarTower.toAlgHom R S Sf)).tower_top

@[simp]
theorem localizationNormalizationHom_apply (x : ringNormalizationIn R S) :
    ((localizationNormalizationHom (R := R) (S := S) (Rf := Rf) (Sf := Sf) x : Sf)) =
      algebraMap S Sf (x : S) := rfl

/-- The algebra structure on the localized normalization defined by the actual
comparison homomorphism. -/
noncomputable instance algebraNormalizationLocalization :
    Algebra (ringNormalizationIn R S) (ringNormalizationIn Rf Sf) :=
  (localizationNormalizationHom (R := R) (S := S) (Rf := Rf) (Sf := Sf)).toAlgebra

instance : IsScalarTower (ringNormalizationIn R S) (ringNormalizationIn Rf Sf) Sf :=
  .of_algebraMap_eq' rfl

instance : IsScalarTower R (ringNormalizationIn R S) (ringNormalizationIn Rf Sf) := by
  refine .of_algebraMap_eq' (RingHom.ext fun x => Subtype.ext ?_)
  show algebraMap R Sf x = algebraMap S Sf (algebraMap R S x)
  rw [← IsScalarTower.algebraMap_apply]

/-- **Normalization commutes with localization.**  If `Rf` is the localization
of `R` at `M` and `Sf` the localization of the generic algebra `S` at the image
of `M`, then the normalization of `Rf` in `Sf` *is* the localization of the
normalization of `R` in `S` at the image of `M`:

`M⁻¹ (integralClosure R S) = integralClosure (M⁻¹R) (M⁻¹S)`.

This is what lets the source pass from a model over `O_E` to the model over
`O_(v)` without changing what "normalization in the generic object" means. -/
theorem isLocalization_ringNormalizationIn (M : Submonoid R) [IsLocalization M Rf]
    [IsLocalization (Algebra.algebraMapSubmonoid S M) Sf] :
    IsLocalization (Algebra.algebraMapSubmonoid (ringNormalizationIn R S) M)
      (ringNormalizationIn Rf Sf) :=
  IsLocalization.integralClosure (S := S) M

/-- The `Away` version, used when the arithmetic base is localized away from a
single element. -/
theorem isLocalization_away_ringNormalizationIn (f : R) [IsLocalization.Away f Rf]
    [IsLocalization.Away (algebraMap R S f) Sf] :
    IsLocalization.Away (algebraMap R (ringNormalizationIn R S) f)
      (ringNormalizationIn Rf Sf) :=
  IsLocalization.Away.integralClosure (S := S) f

end Localization

/-! ## 5. Nonvacuity: the construction is genuinely mathematical -/

/-- **Example A (trivial normalization).**  If `A` is an integrally closed
domain and the specified generic object is its own fraction field, the
normalization recovers `A`: `A^nor = ⊥`, the image of `A`. -/
theorem ringNormalizationIn_self_of_isIntegrallyClosed (A : Type u) (K : Type v) [CommRing A]
    [CommRing K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] :
    ringNormalizationIn A K = ⊥ :=
  IsIntegrallyClosed.integralClosure_eq_bot A K

/-- **Example A′ (concrete).**  The normalization of `ℤ` in `ℚ` is `ℤ`. -/
theorem ringNormalizationIn_int_rat : ringNormalizationIn ℤ ℚ = ⊥ :=
  ringNormalizationIn_self_of_isIntegrallyClosed ℤ ℚ

/-- **Example B (nontrivial normalization in a number field).**  For a number
field `K`, the normalization of `ℤ` in `K` is by construction the ring of
integers `𝓞 K`.  This is precisely the operation `[Va3, 6.2.3]` performs on the
reflex field: "`E(Gᵢ,Xᵢ)_{(p)}` is the normalization of `ℤ_{(p)}` in
`E(Gᵢ,Xᵢ)`". -/
theorem ringNormalizationOfIntegers (K : Type v) [Field K] [NumberField K] :
    ringNormalizationIn ℤ K = integralClosure ℤ K := rfl

/-- **Example B′ (nontrivial normalization, elementary).**  The generic object
of the source is typically *not* connected (it is a finite-level Shimura
variety with many components), and then the normalization is strictly larger
than the base.  Here: `(1,0)` is integral over `ℤ` inside `ℚ × ℚ`. -/
theorem one_zero_mem_ringNormalizationIn_prodRat :
    ((1, 0) : ℚ × ℚ) ∈ ringNormalizationIn ℤ (ℚ × ℚ) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.X, ?_, ?_⟩
  · monicity!
  · simp [Polynomial.eval₂_sub]

/-- **Example B′, continued.**  The normalization of `ℤ` in `ℚ × ℚ` is strictly
bigger than the image of `ℤ`: the construction is not an empty wrapper. -/
theorem ringNormalizationIn_prodRat_ne_bot :
    ringNormalizationIn ℤ (ℚ × ℚ) ≠ ⊥ := by
  intro h
  have hmem : ((1, 0) : ℚ × ℚ) ∈ (⊥ : Subalgebra ℤ (ℚ × ℚ)) :=
    h ▸ one_zero_mem_ringNormalizationIn_prodRat
  rw [Algebra.mem_bot] at hmem
  obtain ⟨n, hn⟩ := hmem
  have h1 : (n : ℚ) = 1 := congrArg Prod.fst hn
  have h2 : (n : ℚ) = 0 := congrArg Prod.snd hn
  rw [h1] at h2
  exact one_ne_zero h2

end VasiuICM.AffineNormalization
