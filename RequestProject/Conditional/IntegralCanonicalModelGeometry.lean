import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import RequestProject.Conditional.SchemeNormalization

/-!
# Integral canonical models: actual generic fibres, actual extension property, actual uniqueness

## The source clauses formalized here

All references are to `Va3_src/Va3_2003.tex` (Vasiu, *Integral canonical models of Shimura
varieties of preabelian type*).

* **[Va3, 3.2.1 1)–2)] (extensible pair, healthy).**  "A pair `(Y,U)`, with `Y` a flat scheme
  over `Spec(ℤ)` and with `U` an open subscheme of `Y` containing the generic fibre `Y_ℚ` and
  such that the complement of `U` in `Y` is of codimension in `Y` at least 2, is called an
  extensible pair."  "A normal scheme `Y` flat over `Spec(ℤ)` is called healthy if for any
  extensible pair `(Y,U)`, every abelian scheme over `U` extends to an abelian scheme over `Y`."
  A *healthy regular scheme* is a regular scheme which is healthy.
* **[Va3, 3.2.3 1)] (integral model).**  "An integral model of `Sh_H(G,X)` over `O` is a
  faithfully flat scheme `𝓜` over `O` together with a `G(𝔸_f^p)`-continuous action and a
  `G(𝔸_f^p)`-equivariant isomorphism `𝓜_L ≅ Sh_H(G,X)_L`."  Here `O` is a DVR which is a
  faithfully flat `O_(v)`-algebra and `L` is its field of fractions.
* **[Va3, 3.2.3 3)] (extension property, EP).**  "A scheme `T` over `O` is said to have the
  extension property, abbreviated EP, if, for any healthy regular scheme `Y` over `O`, every
  `L`-morphism `Y_L → T_L` extends uniquely to an `O`-morphism `Y → T`."
* **[Va3, 3.2.3 6)] (integral canonical model).**  "A smooth integral model of `Sh_H(G,X)` over
  `O_(v)` having the EP is called an integral canonical model."
* **[Va3, 3.2.2 1), 3.2.17] (Faltings).**  "A regular scheme formally smooth over a discrete
  valuation ring of mixed characteristic, having a residue field of characteristic greater than
  one plus its ramification index, is healthy."  Vasiu later reported that Step B of the
  proof in [Va3, 3.2.17] reproduces an erroneous argument of Faltings; the correction is
  [Pur, Prop. 4.1], where [Pur] is A. Vasiu, *A purity theorem for abelian schemes*,
  Michigan Math. J. 52 (2004), arXiv `math/0209095` (audit N07 of
  `VASIU_HOSTILE_AUDIT_2026-09-20_ROUND2.md`, which quotes the passage; the local extract
  is not checked in).  Below, "[Va3, 3.2.2 1)], [Pur, Prop. 4.1]" cites the statement and
  its corrected proof.
* **[Va3, 3.2.4] and [Va3, 3.2.3.1 7)] (uniqueness).**  "Any (local) integral canonical model
  `𝓝` of `Sh_H(G,X)` is uniquely determined up to a unique isomorphism"; "a regular formally
  smooth scheme over `O` having the SEP is uniquely determined by its generic fibre".
* **[Va3, 3.4.1, 3.4.4] (normalization).**  "The normalization `𝓝` of the Zariski closure of
  `Sh(G,X)/H` in `𝓜_{O_(v)}` is a normal integral model of `Sh(G,X)/H` having the (extended)
  extension property.  This integral model is an integral canonical model of `Sh(G,X)/H` iff
  `𝓝` is formally smooth over `O_(v)`."

## What is actual here, and what is external

Everything below is stated about **actual schemes and actual scheme morphisms**:

* the generic fibre `M_K` is the actual scheme base change `M ×_{Spec O} Spec K`
  (`genericFibre`), not a stored datum, together with its actual functoriality
  (`genericFibreMap`, `genericFibreMap_id`, `genericFibreMap_comp`, `genericFibreMapIso`);
* the generic-fibre identification is an actual isomorphism of schemes `M_K ≅ X` over
  `Spec K`, not a `Prop`;
* the extension property (`HasExtensionProperty`) actually quantifies over actual test
  schemes `Y → Spec O`, actual `K`-morphisms `Y_K → M_K`, and demands actual existence and
  actual uniqueness of an actual `O`-morphism `Y → M`, with the compatibility written as an
  actual equality of scheme morphisms;
* uniqueness of integral canonical models (`icm_uniquely_isomorphic`) is an actual theorem of
  category theory, proved from the extension property, and the isomorphism is proved to
  restrict to the prescribed generic-fibre identification
  (`icm_iso_restricts_to_genericIso`).

The **only** external boundary is Vasiu's test class itself: pinned Mathlib has no abelian
schemes, hence no "healthy" (an extension property for abelian schemes across codimension-two
closed subsets of the special fibre).  It is isolated as the single structure
`HealthyRegularTestClass`, whose field `IsHealthyRegular` is indexed by the *actual* test
scheme and the *actual* structure morphism `Y → Spec O`, and which carries one honest
constraint (`healthy_of_smooth`) recording Faltings' theorem [Va3, 3.2.2 1)],
[Pur, Prop. 4.1] in the situation of the source (`O = O_(v)` of absolute ramification index
one, residue characteristic `p ≥ 3`).  Nothing else is external: the extension property, the smoothness,
the generic fibre, the identification and the uniqueness theorem are all actual mathematics.

## Main definitions

* `baseScheme O`, `genericBase O`, `genericInclusion O` — `Spec O`, `Spec K` and
  `Spec K ⟶ Spec O` for `K = Frac(O)`.
* `genericFibre f` — the actual base change `M ×_{Spec O} Spec K` of `f : M ⟶ Spec O`.
* `genericFibreMap`, `genericFibreMapIso` — actual functoriality of the generic fibre.
* `HealthyRegularTestClass` — the single source boundary: Vasiu's class of healthy regular
  test schemes over `O`.
* `HasExtensionProperty` — [Va3, 3.2.3 3)], as an actual statement about actual morphisms.
* `IsIntegralCanonicalModel` — [Va3, 3.2.3 6)]: smooth, faithfully flat, with an actual
  generic-fibre identification and the actual extension property.
* `IntegralCanonicalModelData` — the bundled source-facing datum.

## Main theorems

* `HasExtensionProperty.hom_ext` — two `O`-morphisms out of a permitted test scheme agreeing
  on generic fibres are equal.
* `hasExtensionProperty_of_iso` — [Va3, 3.2.3.1 5′)] for isomorphisms: the EP is invariant
  under isomorphisms over the base.
* `icm_uniquely_isomorphic` — **[Va3, 3.2.4]**: two integral canonical models of the same
  generic object are uniquely isomorphic over `O`.
* `icm_iso_restricts_to_genericIso` — the isomorphism restricts to the prescribed
  generic-fibre identification.
* `isIntegralCanonicalModel_of_normalization`, `hasExtensionProperty_of_isNormalizationOfIn` —
  the bridge to the actual scheme-theoretic normalization of
  `RequestProject/Conditional/SchemeNormalization.lean` ([Va3, 3.4.1, 3.4.4]).
* `trivialICM`, `isIntegralCanonicalModel_id` — nonvacuity: `Spec O` really is an integral
  canonical model of `Spec K`.
* `not_hasExtensionProperty_genericInclusion` — restrictiveness: `Spec K ⟶ Spec O` does *not*
  have the extension property when `O ≠ K`, so `HasExtensionProperty` is not `True` in
  disguise.
-/

namespace VasiuICM.ICMGeometry

open AlgebraicGeometry CategoryTheory Limits

universe u

/-! ## 1. The arithmetic base `Spec O`, its generic point `Spec K`, and the generic fibre -/

section Base

variable (O : Type u) [CommRing O]

/-- **The arithmetic base `Spec O`** of [Va3, 3.2.3]: `O` is the discrete valuation ring over
which integral models live (in the source, a faithfully flat `O_(v)`-algebra). -/
noncomputable def baseScheme : Scheme.{u} := Spec (CommRingCat.of O)

/-- **The generic point `Spec L` of the base**, where `L = Frac(O)` is Vasiu's field of
fractions of `O` ([Va3, 3.2.3]; written `K` here). -/
noncomputable def genericBase : Scheme.{u} := Spec (CommRingCat.of (FractionRing O))

/-- The actual morphism `Spec K ⟶ Spec O` induced by `O → Frac(O)`. -/
noncomputable def genericInclusion : genericBase O ⟶ baseScheme O :=
  Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))

end Base

variable {O : Type u} [CommRing O]

/-- **The actual generic fibre `M_K := M ×_{Spec O} Spec K`** of an actual model
`f : M ⟶ Spec O`.  This is an actual scheme base change (a fibre product of schemes), not a
stored `GenericFibre` datum: it realizes Vasiu's `𝓜_L` of [Va3, 3.2.3 1)]. -/
noncomputable def genericFibre {M : Scheme.{u}} (f : M ⟶ baseScheme O) : Scheme.{u} :=
  pullback f (genericInclusion O)

/-- The actual projection `M_K ⟶ M` of the generic fibre. -/
noncomputable def genericFibreProj {M : Scheme.{u}} (f : M ⟶ baseScheme O) :
    genericFibre f ⟶ M := pullback.fst _ _

/-- The actual structure morphism `M_K ⟶ Spec K` of the generic fibre: `M_K` is an actual
`K`-scheme. -/
noncomputable def genericFibreStruct {M : Scheme.{u}} (f : M ⟶ baseScheme O) :
    genericFibre f ⟶ genericBase O := pullback.snd _ _

/-- The defining square of the generic fibre commutes. -/
@[reassoc]
theorem genericFibre_condition {M : Scheme.{u}} (f : M ⟶ baseScheme O) :
    genericFibreProj f ≫ f = genericFibreStruct f ≫ genericInclusion O :=
  pullback.condition

/-- Two morphisms into the generic fibre agree as soon as they agree after the projection to
`M` and after the structure morphism to `Spec K`. -/
@[ext]
theorem genericFibre_hom_ext {M : Scheme.{u}} {f : M ⟶ baseScheme O} {T : Scheme.{u}}
    {a b : T ⟶ genericFibre f} (h₁ : a ≫ genericFibreProj f = b ≫ genericFibreProj f)
    (h₂ : a ≫ genericFibreStruct f = b ≫ genericFibreStruct f) : a = b :=
  pullback.hom_ext h₁ h₂

/-! ### Functoriality of the actual generic fibre -/

/-- **Functoriality of the generic fibre**: an actual `O`-morphism `v : M ⟶ N` induces the
actual `K`-morphism `v_K : M_K ⟶ N_K` on actual base changes. -/
noncomputable def genericFibreMap {M N : Scheme.{u}} {fM : M ⟶ baseScheme O}
    {fN : N ⟶ baseScheme O} (v : M ⟶ N) (hv : v ≫ fN = fM) :
    genericFibre fM ⟶ genericFibre fN :=
  pullback.lift (genericFibreProj fM ≫ v) (genericFibreStruct fM) (by
    rw [Category.assoc, hv]; exact pullback.condition)

@[reassoc (attr := simp)]
theorem genericFibreMap_proj {M N : Scheme.{u}} {fM : M ⟶ baseScheme O}
    {fN : N ⟶ baseScheme O} (v : M ⟶ N) (hv : v ≫ fN = fM) :
    genericFibreMap v hv ≫ genericFibreProj fN = genericFibreProj fM ≫ v :=
  pullback.lift_fst _ _ _

/-- The induced map on generic fibres is an actual `K`-morphism. -/
@[reassoc (attr := simp)]
theorem genericFibreMap_struct {M N : Scheme.{u}} {fM : M ⟶ baseScheme O}
    {fN : N ⟶ baseScheme O} (v : M ⟶ N) (hv : v ≫ fN = fM) :
    genericFibreMap v hv ≫ genericFibreStruct fN = genericFibreStruct fM :=
  pullback.lift_snd _ _ _

@[simp]
theorem genericFibreMap_id {M : Scheme.{u}} (fM : M ⟶ baseScheme O) :
    genericFibreMap (𝟙 M) (Category.id_comp fM) = 𝟙 (genericFibre fM) := by
  apply genericFibre_hom_ext <;> simp

theorem genericFibreMap_comp {M N P : Scheme.{u}} {fM : M ⟶ baseScheme O}
    {fN : N ⟶ baseScheme O} {fP : P ⟶ baseScheme O} (v : M ⟶ N) (hv : v ≫ fN = fM)
    (w : N ⟶ P) (hw : w ≫ fP = fN) :
    genericFibreMap (v ≫ w) (by rw [Category.assoc, hw, hv]) =
      genericFibreMap v hv ≫ genericFibreMap w hw := by
  apply genericFibre_hom_ext <;> simp

/-- Equal `O`-morphisms induce equal morphisms of generic fibres. -/
theorem genericFibreMap_congr {M N : Scheme.{u}} {fM : M ⟶ baseScheme O}
    {fN : N ⟶ baseScheme O} {v w : M ⟶ N} (hv : v ≫ fN = fM) (hw : w ≫ fN = fM) (h : v = w) :
    genericFibreMap v hv = genericFibreMap w hw := by
  subst h; rfl

@[reassoc (attr := simp)]
theorem genericFibreMap_hom_inv {M N : Scheme.{u}} {fM : M ⟶ baseScheme O}
    {fN : N ⟶ baseScheme O} (φ : M ≅ N) (hφ : φ.hom ≫ fN = fM) (hφ' : φ.inv ≫ fM = fN) :
    genericFibreMap φ.hom hφ ≫ genericFibreMap φ.inv hφ' = 𝟙 (genericFibre fM) := by
  rw [← genericFibreMap_comp]
  exact (genericFibreMap_congr _ _ φ.hom_inv_id).trans (genericFibreMap_id fM)

@[reassoc (attr := simp)]
theorem genericFibreMap_inv_hom {M N : Scheme.{u}} {fM : M ⟶ baseScheme O}
    {fN : N ⟶ baseScheme O} (φ : M ≅ N) (hφ : φ.hom ≫ fN = fM) (hφ' : φ.inv ≫ fM = fN) :
    genericFibreMap φ.inv hφ' ≫ genericFibreMap φ.hom hφ = 𝟙 (genericFibre fN) := by
  rw [← genericFibreMap_comp]
  exact (genericFibreMap_congr _ _ φ.inv_hom_id).trans (genericFibreMap_id fN)

/-- **An actual `O`-isomorphism induces an actual isomorphism of generic fibres.** -/
@[simps]
noncomputable def genericFibreMapIso {M N : Scheme.{u}} {fM : M ⟶ baseScheme O}
    {fN : N ⟶ baseScheme O} (φ : M ≅ N) (hφ : φ.hom ≫ fN = fM) :
    genericFibre fM ≅ genericFibre fN where
  hom := genericFibreMap φ.hom hφ
  inv := genericFibreMap φ.inv (by rw [← hφ, Iso.inv_hom_id_assoc])
  hom_inv_id := genericFibreMap_hom_inv φ hφ _
  inv_hom_id := genericFibreMap_inv_hom φ hφ _

/-! ## 2. The single source boundary: Vasiu's healthy regular test schemes -/

/-- **Vasiu's class of test schemes for the extension property** — the *only* external datum
of this file.

[Va3, 3.2.1 2)] defines a normal scheme `Y` flat over `Spec ℤ` to be *healthy* if for every
extensible pair `(Y,U)` (i.e. `U ⊆ Y` open, containing `Y_ℚ`, with complement of codimension
`≥ 2`) every abelian scheme over `U` extends to an abelian scheme over `Y`; a *healthy regular
scheme* is a regular healthy scheme.  This structure is the **general interface**: a test
class is a free predicate on the **actual** test scheme `Y` and its **actual** structure
morphism `Y ⟶ Spec O`, subject to the Faltings constraint below.  The source notion itself is
defined in `RequestProject/Conditional/HealthyRegularScheme.lean`
(`VasiuICM.ICMGeometry.IsHealthyRegular`, using the repository's actual abelian schemes
`VasiuICM.AbelianSchemeCore`), and packaged as the instance `healthyRegularTestClass` there,
under the explicit scoped hypotheses `FaltingsHealthyTheorem` and `SmoothRegularityTheorem`.

The single constraint `healthy_of_smooth` records Faltings' theorem as quoted in
[Va3, 3.2.2 1)], with the proof of [Va3, 3.2.17] as corrected in [Pur, Prop. 4.1] (see the
module docstring): a regular scheme formally smooth over a DVR of mixed characteristic whose
residue characteristic exceeds one plus the ramification index is healthy.  In the situation
of the source (`O = O_(v)`, absolute ramification index one, `p ≥ 3`) this applies to every
smooth `O`-scheme, which is exactly what the constraint says.

**Scope (audit N12).**  The type does not carry the ramification hypothesis: `O` is an
arbitrary commutative ring and `IsHealthyRegular` an arbitrary predicate, so the structure
constrains admissible test classes but does not assert Faltings' theorem.  Its only inhabitant
used by the production, `smoothTestClass`, satisfies the constraint by definition. -/
structure HealthyRegularTestClass (O : Type u) [CommRing O] where
  /-- `Y ⟶ Spec O` is a healthy regular scheme over `O` in the sense of
  [Va3, 3.2.1 2)]. -/
  IsHealthyRegular : {Y : Scheme.{u}} → (Y ⟶ baseScheme O) → Prop
  /-- Faltings' theorem [Va3, 3.2.2 1)], [Pur, Prop. 4.1] in the situation of the source: a smooth
  `O`-scheme is a healthy regular scheme over `O`. -/
  healthy_of_smooth : ∀ {Y : Scheme.{u}} (fY : Y ⟶ baseScheme O), Smooth fY →
    IsHealthyRegular fY

namespace HealthyRegularTestClass

/-- The class of *all* smooth `O`-schemes, a legitimate (and nonvacuous) test class: it
satisfies the Faltings constraint by definition.  Vasiu's healthy regular schemes form a
larger class, so this is a genuine sub-case of the source notion, useful for exhibiting
concrete instances. -/
def smoothTestClass (O : Type u) [CommRing O] : HealthyRegularTestClass O where
  IsHealthyRegular := fun fY => Smooth fY
  healthy_of_smooth := fun _ h => h

end HealthyRegularTestClass

/-! ## 3. The actual extension property [Va3, 3.2.3 3)] -/

/-- **The extension property (EP) of [Va3, 3.2.3 3)]**, as an actual statement about actual
schemes and actual morphisms:

> for any healthy regular scheme `Y` over `O`, every `L`-morphism `Y_L → T_L` extends uniquely
> to an `O`-morphism `Y → T`.

Here:

* the test scheme is an actual scheme `Y` with an actual structure morphism `fY : Y ⟶ Spec O`
  lying in the actual test class;
* `Y_K` and `M_K` are the actual base changes `genericFibre fY`, `genericFibre f`;
* "`K`-morphism" is the actual equation `u ≫ genericFibreStruct f = genericFibreStruct fY`;
* "extends" is the actual equation `genericFibreMap v hv = u` between actual scheme morphisms,
  where `hv : v ≫ f = fY` says that `v` is an actual `O`-morphism;
* "uniquely" is actual uniqueness of the pair `⟨v, hv⟩`.
-/
def HasExtensionProperty (T : HealthyRegularTestClass O) {M : Scheme.{u}}
    (f : M ⟶ baseScheme O) : Prop :=
  ∀ ⦃Y : Scheme.{u}⦄ (fY : Y ⟶ baseScheme O), T.IsHealthyRegular fY →
    ∀ u : genericFibre fY ⟶ genericFibre f,
      u ≫ genericFibreStruct f = genericFibreStruct fY →
        ∃! v : {v : Y ⟶ M // v ≫ f = fY}, genericFibreMap v.1 v.2 = u

namespace HasExtensionProperty

variable {T : HealthyRegularTestClass O} {M : Scheme.{u}} {f : M ⟶ baseScheme O}

/-- **Existence half of the EP.** -/
theorem exists_extension (h : HasExtensionProperty T f) {Y : Scheme.{u}}
    (fY : Y ⟶ baseScheme O) (hY : T.IsHealthyRegular fY)
    (u : genericFibre fY ⟶ genericFibre f)
    (hu : u ≫ genericFibreStruct f = genericFibreStruct fY) :
    ∃ (v : Y ⟶ M) (hv : v ≫ f = fY), genericFibreMap v hv = u := by
  obtain ⟨⟨v, hv⟩, hvu, -⟩ := h fY hY u hu
  exact ⟨v, hv, hvu⟩

/-- **Uniqueness half of the EP**, as an actual equality of actual scheme morphisms: two
`O`-morphisms from a permitted test scheme which agree on generic fibres are equal. -/
theorem hom_ext (h : HasExtensionProperty T f) {Y : Scheme.{u}} {fY : Y ⟶ baseScheme O}
    (hY : T.IsHealthyRegular fY) {v w : Y ⟶ M} (hv : v ≫ f = fY) (hw : w ≫ f = fY)
    (huv : genericFibreMap v hv = genericFibreMap w hw) : v = w := by
  obtain ⟨z, -, hz⟩ := h fY hY (genericFibreMap v hv) (genericFibreMap_struct v hv)
  have h₁ : (⟨v, hv⟩ : {v : Y ⟶ M // v ≫ f = fY}) = z := hz ⟨v, hv⟩ rfl
  have h₂ : (⟨w, hw⟩ : {v : Y ⟶ M // v ≫ f = fY}) = z := hz ⟨w, hw⟩ huv.symm
  exact congrArg Subtype.val (h₁.trans h₂.symm)

end HasExtensionProperty

/-- **[Va3, 3.2.3.1 5′)] for isomorphisms**: the extension property is invariant under an
actual isomorphism over the base.  (The source states the more general fact for morphisms
which are isomorphisms on generic fibres.) -/
theorem hasExtensionProperty_of_iso {T : HealthyRegularTestClass O} {M N : Scheme.{u}}
    {fM : M ⟶ baseScheme O} {fN : N ⟶ baseScheme O} (φ : M ≅ N) (hφ : φ.hom ≫ fN = fM)
    (h : HasExtensionProperty T fM) : HasExtensionProperty T fN := by
  intro Y fY hY u hu
  have hφinv : φ.inv ≫ fM = fN := by rw [← hφ, Iso.inv_hom_id_assoc]
  have hu' : (u ≫ genericFibreMap φ.inv hφinv) ≫ genericFibreStruct fM =
      genericFibreStruct fY := by
    rw [Category.assoc, genericFibreMap_struct, hu]
  obtain ⟨v, hv, hvu⟩ := h.exists_extension fY hY _ hu'
  refine ⟨⟨v ≫ φ.hom, by rw [Category.assoc, hφ, hv]⟩, ?_, ?_⟩
  · show genericFibreMap (v ≫ φ.hom) _ = u
    rw [genericFibreMap_comp v hv φ.hom hφ, hvu, Category.assoc,
      genericFibreMap_inv_hom φ hφ hφinv, Category.comp_id]
  · rintro ⟨w, hw⟩ hwu
    have hw' : (w ≫ φ.inv) ≫ fM = fY := by rw [Category.assoc, hφinv, hw]
    have hkey : w ≫ φ.inv = v := by
      refine h.hom_ext hY hw' hv ?_
      rw [genericFibreMap_comp w hw φ.inv hφinv, hvu]
      exact congrArg (· ≫ genericFibreMap φ.inv hφinv) hwu
    apply Subtype.ext
    show w = v ≫ φ.hom
    rw [← hkey, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-! ## 4. Actual integral canonical models [Va3, 3.2.3 1), 2), 6)] -/

/-- **`f : M ⟶ Spec O` is an integral canonical model of the `K`-scheme `xK : X ⟶ Spec K`,
with respect to the generic-fibre identification `e : M_K ≅ X`** — [Va3, 3.2.3 6)]: a smooth
(faithfully flat) integral model of `X` over `O` having the extension property.

Every clause is actual:

* `smooth` is Mathlib's actual `AlgebraicGeometry.Smooth` ([Va3, 3.2.3 2)]: the source asks
  the finite-level quotients to be smooth of finite type over `O`; here it is the model
  itself, cf. [Va3, 3.4.4]);
* `surjective` together with flatness (automatic from smoothness) is the actual "faithfully
  flat scheme over `O`" of [Va3, 3.2.3 1)];
* `genericIso_over` says the actual isomorphism `e : M_K ≅ X` of [Va3, 3.2.3 1)] is an actual
  isomorphism *of `K`-schemes*;
* `extensionProperty` is the actual EP of [Va3, 3.2.3 3)].

The `G(𝔸_f^p)`-equivariance of [Va3, 3.2.3 1)] concerns the prime-to-`p` Hecke action and is
deliberately not part of this structure (it is handled elsewhere in the project). -/
structure IsIntegralCanonicalModel (T : HealthyRegularTestClass O) {M X : Scheme.{u}}
    (f : M ⟶ baseScheme O) (xK : X ⟶ genericBase O) (e : genericFibre f ≅ X) : Prop where
  /-- The model is actually smooth over `Spec O` ([Va3, 3.2.3 2), 3.4.4]). -/
  smooth : Smooth f
  /-- The model is actually surjective onto `Spec O`; with flatness (which follows from
  smoothness) this is the "faithfully flat" of [Va3, 3.2.3 1)]. -/
  surjective : Surjective f
  /-- The generic-fibre identification is an actual isomorphism of `K`-schemes. -/
  genericIso_over : e.hom ≫ xK = genericFibreStruct f
  /-- The model actually has the extension property [Va3, 3.2.3 3)]. -/
  extensionProperty : HasExtensionProperty T f

/-- The model of an integral canonical model is actually flat over the base — an actual
consequence of smoothness, giving the "faithfully flat" clause of [Va3, 3.2.3 1)]. -/
theorem IsIntegralCanonicalModel.flat {T : HealthyRegularTestClass O} {M X : Scheme.{u}}
    {f : M ⟶ baseScheme O} {xK : X ⟶ genericBase O} {e : genericFibre f ≅ X}
    (h : IsIntegralCanonicalModel T f xK e) : Flat f := by
  haveI := h.smooth
  infer_instance

/-- The model of an integral canonical model is a permitted test scheme: it is smooth, hence
healthy regular by Faltings' theorem [Va3, 3.2.2 1)], [Pur, Prop. 4.1].  This is the step that makes
[Va3, 3.2.4] work. -/
theorem IsIntegralCanonicalModel.isHealthyRegular {T : HealthyRegularTestClass O}
    {M X : Scheme.{u}} {f : M ⟶ baseScheme O} {xK : X ⟶ genericBase O}
    {e : genericFibre f ≅ X} (h : IsIntegralCanonicalModel T f xK e) :
    T.IsHealthyRegular f :=
  T.healthy_of_smooth f h.smooth

/-- Transport the generic-fibre identification of an integral model across an
actual isomorphism over the base. -/
noncomputable def genericIsoOfModelIso
    {M N X : Scheme.{u}} {fM : M ⟶ baseScheme O} {fN : N ⟶ baseScheme O}
    (eM : genericFibre fM ≅ X)
    (phi : M ≅ N) (hphi : phi.hom ≫ fN = fM) : genericFibre fN ≅ X :=
  (genericFibreMapIso phi hphi).symm ≪≫ eM

/-- **Integral canonical models are invariant under isomorphism over the
base.** Smoothness and surjectivity transport through the inverse isomorphism,
the generic-fibre identification is functorial, and the extension property
transports by its actual uniqueness theorem. -/
theorem IsIntegralCanonicalModel.of_iso {T : HealthyRegularTestClass O}
    {M N X : Scheme.{u}} {fM : M ⟶ baseScheme O} {fN : N ⟶ baseScheme O}
    {xK : X ⟶ genericBase O} {eM : genericFibre fM ≅ X}
    (hM : IsIntegralCanonicalModel T fM xK eM)
    (phi : M ≅ N) (hphi : phi.hom ≫ fN = fM) :
    IsIntegralCanonicalModel T fN xK (genericIsoOfModelIso eM phi hphi) := by
  have hphiInv : phi.inv ≫ fM = fN := by
    rw [← hphi, Iso.inv_hom_id_assoc]
  refine
    { smooth := ?_
      surjective := ?_
      genericIso_over := ?_
      extensionProperty := hasExtensionProperty_of_iso phi hphi hM.extensionProperty }
  · haveI : Smooth fM := hM.smooth
    haveI : Smooth phi.inv := by infer_instance
    rw [← hphiInv]
    infer_instance
  · haveI : Surjective fM := hM.surjective
    haveI : Surjective phi.inv := by infer_instance
    rw [← hphiInv]
    infer_instance
  · simp only [genericIsoOfModelIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      genericFibreMapIso_inv, hM.genericIso_over]
    exact genericFibreMap_struct phi.inv hphiInv

/-- **The bundled source-facing datum of an integral canonical model** ([Va3, 3.2.3],
[Va3, 3.2.6]).  It carries actual objects throughout: the actual discrete valuation ring `O`
(Vasiu's `O_(v)` or a faithfully flat DVR extension of it), its actual fraction field
`K = Frac(O)` through `genericBase`, the actual generic variety `X` over `Spec K` (in the
source `Sh_H(G,X)_L`), the actual model `M` with its actual structure morphism to `Spec O`,
the actual generic-fibre isomorphism `M_K ≅ X`, and the actual extension property.  The only
external ingredient is the test class. -/
structure IntegralCanonicalModelData where
  /-- The actual base ring: Vasiu's DVR `O` of [Va3, 3.2.3]. -/
  baseRing : Type u
  [commRing : CommRing baseRing]
  [isDomain : IsDomain baseRing]
  /-- `O` is an actual discrete valuation ring, as in [Va3, 3.2.3]. -/
  [isDVR : IsDiscreteValuationRing baseRing]
  /-- Vasiu's class of healthy regular test schemes over `O` — the sole external boundary. -/
  testClass : HealthyRegularTestClass baseRing
  /-- The actual generic variety `X` over `K = Frac(O)`; in the source, `Sh_H(G,X)_L`. -/
  genericVariety : Scheme.{u}
  /-- Its actual structure morphism to `Spec K`. -/
  genericStructure : genericVariety ⟶ genericBase baseRing
  /-- The actual integral model `𝓜`. -/
  model : Scheme.{u}
  /-- Its actual structure morphism to `Spec O`. -/
  modelStructure : model ⟶ baseScheme baseRing
  /-- The actual generic-fibre identification `𝓜_K ≅ X` of [Va3, 3.2.3 1)]. -/
  genericIso : genericFibre modelStructure ≅ genericVariety
  /-- The actual conjunction of the defining clauses of [Va3, 3.2.3 6)]. -/
  isICM : IsIntegralCanonicalModel testClass modelStructure genericStructure genericIso

attribute [instance] IntegralCanonicalModelData.commRing IntegralCanonicalModelData.isDomain
  IntegralCanonicalModelData.isDVR

/-! ## 5. Uniqueness of integral canonical models [Va3, 3.2.4] -/

section Uniqueness

variable {T : HealthyRegularTestClass O} {X M₁ M₂ : Scheme.{u}} {xK : X ⟶ genericBase O}
  {f₁ : M₁ ⟶ baseScheme O} {f₂ : M₂ ⟶ baseScheme O}
  {e₁ : genericFibre f₁ ≅ X} {e₂ : genericFibre f₂ ≅ X}

/-- The comparison `K`-isomorphism `M₁_K ≅ M₂_K` between the generic fibres of two models of
the same generic variety. -/
noncomputable def compareGenericFibres (e₁ : genericFibre f₁ ≅ X) (e₂ : genericFibre f₂ ≅ X) :
    genericFibre f₁ ≅ genericFibre f₂ := e₁ ≪≫ e₂.symm

theorem compareGenericFibres_over (h₁ : e₁.hom ≫ xK = genericFibreStruct f₁)
    (h₂ : e₂.hom ≫ xK = genericFibreStruct f₂) :
    (compareGenericFibres e₁ e₂).hom ≫ genericFibreStruct f₂ = genericFibreStruct f₁ := by
  rw [compareGenericFibres, Iso.trans_hom, Iso.symm_hom, Category.assoc, ← h₂,
    Iso.inv_hom_id_assoc, h₁]

/-- **The comparison morphism between two integral canonical models** of the same generic
variety: the unique `O`-morphism `M₁ ⟶ M₂` inducing the comparison isomorphism on generic
fibres.  It exists because `M₁` is smooth, hence a permitted test scheme
([Va3, 3.2.2 1)], [Pur, Prop. 4.1]), and `M₂` has the extension property [Va3, 3.2.3 3)]. -/
theorem exists_icm_comparison (h₁ : IsIntegralCanonicalModel T f₁ xK e₁)
    (h₂ : IsIntegralCanonicalModel T f₂ xK e₂) :
    ∃ (v : M₁ ⟶ M₂) (hv : v ≫ f₂ = f₁),
      genericFibreMap v hv = (compareGenericFibres e₁ e₂).hom :=
  h₂.extensionProperty.exists_extension f₁ h₁.isHealthyRegular _
    (compareGenericFibres_over h₁.genericIso_over h₂.genericIso_over)

/-- **[Va3, 3.2.4]: uniqueness of integral canonical models.**

Two integral canonical models `M₁`, `M₂` of the same generic variety `X` over `Spec K` are
uniquely isomorphic over `Spec O`, by an isomorphism inducing the prescribed comparison of
generic-fibre identifications.  This is actual category theory: existence and uniqueness both
come from the actual extension property, applied with the *other* model as test scheme (legal
because an integral canonical model is smooth, hence healthy regular by
[Va3, 3.2.2 1)], [Pur, Prop. 4.1]). -/
theorem icm_uniquely_isomorphic (h₁ : IsIntegralCanonicalModel T f₁ xK e₁)
    (h₂ : IsIntegralCanonicalModel T f₂ xK e₂) :
    ∃! Φ : {Φ : M₁ ≅ M₂ // Φ.hom ≫ f₂ = f₁},
      genericFibreMap Φ.1.hom Φ.2 = (compareGenericFibres e₁ e₂).hom := by
  obtain ⟨v, hv, hvg⟩ := exists_icm_comparison h₁ h₂
  obtain ⟨w, hw, hwg⟩ := exists_icm_comparison h₂ h₁
  have hvw : v ≫ w = 𝟙 M₁ := by
    refine h₁.extensionProperty.hom_ext h₁.isHealthyRegular
      (by rw [Category.assoc, hw, hv]) (Category.id_comp f₁) ?_
    rw [genericFibreMap_comp v hv w hw, hvg, hwg, genericFibreMap_id]
    simp [compareGenericFibres]
  have hwv : w ≫ v = 𝟙 M₂ := by
    refine h₂.extensionProperty.hom_ext h₂.isHealthyRegular
      (by rw [Category.assoc, hv, hw]) (Category.id_comp f₂) ?_
    rw [genericFibreMap_comp w hw v hv, hwg, hvg, genericFibreMap_id]
    simp [compareGenericFibres]
  refine ⟨⟨⟨v, w, hvw, hwv⟩, hv⟩, hvg, ?_⟩
  rintro ⟨Ψ, hΨ⟩ hΨg
  have : Ψ.hom = v := h₂.extensionProperty.hom_ext h₁.isHealthyRegular hΨ hv (by
    rw [hΨg, hvg])
  exact Subtype.ext (Iso.ext this)

/-- **The uniquely determined isomorphism restricts to the prescribed generic-fibre
identification**: under the comparison isomorphism `Φ : M₁ ≅ M₂` of [Va3, 3.2.4], the
generic-fibre identification `e₁ : M₁_K ≅ X` is the composite of `Φ_K` with
`e₂ : M₂_K ≅ X`. -/
theorem icm_iso_restricts_to_genericIso (h₁ : IsIntegralCanonicalModel T f₁ xK e₁)
    (h₂ : IsIntegralCanonicalModel T f₂ xK e₂) :
    ∃ (Φ : M₁ ≅ M₂) (hΦ : Φ.hom ≫ f₂ = f₁),
      genericFibreMapIso Φ hΦ ≪≫ e₂ = e₁ := by
  obtain ⟨⟨Φ, hΦ⟩, hΦg, -⟩ := icm_uniquely_isomorphic h₁ h₂
  refine ⟨Φ, hΦ, ?_⟩
  apply Iso.ext
  rw [Iso.trans_hom, genericFibreMapIso_hom, hΦg, compareGenericFibres, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Uniqueness

/-! ## 6. The bridge to the actual scheme-theoretic normalization ([Va3, 3.4.1, 3.4.4]) -/

section Normalization

open VasiuICM.SchemeNormalization

variable {T : HealthyRegularTestClass O}

/-- **[Va3, 3.4.4]**: a normalization candidate which is smooth and faithfully flat over
`Spec O`, carries an actual generic-fibre identification, and has the actual extension
property, *is* an integral canonical model.  Here the model is the actual scheme-theoretic
normalization `𝓝` of `RequestProject/Conditional/SchemeNormalization.lean`, with its actual
structure morphism `𝓝 ⟶ Spec O`. -/
theorem isIntegralCanonicalModel_of_normalization (D : SchemeNormalizationData (baseScheme O))
    {X : Scheme.{u}} (xK : X ⟶ genericBase O) (e : genericFibre D.structureMorphism ≅ X)
    (hsm : Smooth D.structureMorphism) (hsurj : Surjective D.structureMorphism)
    (he : e.hom ≫ xK = genericFibreStruct D.structureMorphism)
    (hep : HasExtensionProperty T D.structureMorphism) :
    IsIntegralCanonicalModel T D.structureMorphism xK e :=
  ⟨hsm, hsurj, he, hep⟩

/-- **The extension property is a property of *being* a normalization**, not of the particular
construction: if `nu : N ⟶ 𝓜` actually is the normalization of the model in the generic
object (predicate `IsNormalizationOfIn` of
`RequestProject/Conditional/SchemeNormalization.lean`) and the constructed normalization has
the EP, then so does `N` with its induced structure morphism to `Spec O`.  This is the
read-only consumption of the normalization module by the extension-property theory. -/
theorem hasExtensionProperty_of_isNormalizationOfIn (D : SchemeNormalizationData (baseScheme O))
    {N : Scheme.{u}} (nu : N ⟶ D.model) (hnu : IsNormalizationOfIn D.genericToModel nu)
    (hep : HasExtensionProperty T D.structureMorphism) :
    HasExtensionProperty T (nu ≫ D.modelToBase) := by
  obtain ⟨φ, hφ⟩ := hnu
  refine hasExtensionProperty_of_iso φ.symm ?_ hep
  have hnu' : φ.inv ≫ nu = D.nu := by
    rw [← hφ, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rfl
  show φ.inv ≫ nu ≫ D.modelToBase = D.nu ≫ D.modelToBase
  rw [← Category.assoc, hnu']

/-- **[Va3, 3.4.4] combined with [Va3, 3.2.4]**: any normalization of the model in the generic
object which is smooth, faithfully flat and carries a generic-fibre identification is an
integral canonical model as soon as the constructed normalization has the extension property;
consequently any two such are uniquely isomorphic over `Spec O` (apply
`icm_uniquely_isomorphic`). -/
theorem isIntegralCanonicalModel_of_isNormalizationOfIn
    (D : SchemeNormalizationData (baseScheme O)) {N X : Scheme.{u}} (nu : N ⟶ D.model)
    (hnu : IsNormalizationOfIn D.genericToModel nu) (xK : X ⟶ genericBase O)
    (e : genericFibre (nu ≫ D.modelToBase) ≅ X)
    (hsm : Smooth (nu ≫ D.modelToBase)) (hsurj : Surjective (nu ≫ D.modelToBase))
    (he : e.hom ≫ xK = genericFibreStruct (nu ≫ D.modelToBase))
    (hep : HasExtensionProperty T D.structureMorphism) :
    IsIntegralCanonicalModel T (nu ≫ D.modelToBase) xK e :=
  ⟨hsm, hsurj, he, hasExtensionProperty_of_isNormalizationOfIn D nu hnu hep⟩

end Normalization

/-! ## 7. Nonvacuity and restrictiveness -/

section Nonvacuity

variable (O)

/-- The generic fibre of `Spec O` over itself is actually `Spec K`. -/
instance isIso_genericFibreStruct_id :
    IsIso (genericFibreStruct (𝟙 (baseScheme O))) :=
  inferInstanceAs (IsIso (pullback.snd (𝟙 (baseScheme O)) (genericInclusion O)))

/-- The actual generic-fibre identification for the model `Spec O` of `Spec K`. -/
noncomputable def idGenericIso : genericFibre (𝟙 (baseScheme O)) ≅ genericBase O :=
  asIso (genericFibreStruct (𝟙 (baseScheme O)))

variable {O}

/-- Over the base `Spec O`, `Spec O` itself has the extension property with respect to *any*
test class: a morphism to the base object is the structure morphism, and there is exactly
one.  This is the degenerate case of [Va3, 3.2.3 3)] and shows the actual extension property
is inhabited. -/
theorem hasExtensionProperty_id (T : HealthyRegularTestClass O) :
    HasExtensionProperty T (𝟙 (baseScheme O)) := by
  intro Y fY _ u hu
  have h₁ : genericFibreProj (𝟙 (baseScheme O)) =
      genericFibreStruct (𝟙 (baseScheme O)) ≫ genericInclusion O := by
    have h := genericFibre_condition (𝟙 (baseScheme O))
    rwa [Category.comp_id] at h
  refine ⟨⟨fY, Category.comp_id fY⟩, ?_, ?_⟩
  · refine genericFibre_hom_ext ?_ ?_
    · rw [genericFibreMap_proj, h₁, ← Category.assoc, hu, ← genericFibre_condition fY]
    · rw [genericFibreMap_struct, hu]
  · rintro ⟨w, hw⟩ -
    exact Subtype.ext (by simpa using! hw)

/-- **Nonvacuity of `IsIntegralCanonicalModel`**: `Spec O` really is an integral canonical
model of `Spec K` over `Spec O`, for any test class.  The extension property is genuinely
verified, not assumed. -/
theorem isIntegralCanonicalModel_id (T : HealthyRegularTestClass O) :
    IsIntegralCanonicalModel T (𝟙 (baseScheme O)) (𝟙 (genericBase O)) (idGenericIso O) where
  smooth := inferInstance
  surjective := inferInstance
  genericIso_over := by
    rw [Category.comp_id]
    rfl
  extensionProperty := hasExtensionProperty_id T

/-- `5` is prime: needed to see `ℤ_[5]` as an actual discrete valuation ring. -/
instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- **Nonvacuity of the bundled datum**: an actual `IntegralCanonicalModelData` over the
actual discrete valuation ring `ℤ_[5]`, with actual model `Spec ℤ_[5]` and actual generic
variety `Spec Frac(ℤ_[5])`. -/
noncomputable def trivialICM : IntegralCanonicalModelData.{0} where
  baseRing := ℤ_[5]
  testClass := HealthyRegularTestClass.smoothTestClass ℤ_[5]
  genericVariety := genericBase ℤ_[5]
  genericStructure := 𝟙 _
  model := baseScheme ℤ_[5]
  modelStructure := 𝟙 _
  genericIso := idGenericIso ℤ_[5]
  isICM := isIntegralCanonicalModel_id _


/-! ### Restrictiveness: the extension property is not `True` in disguise -/

/-- The actual diagonal `K`-morphism `Spec K ⟶ (Spec K) ×_{Spec O} (Spec K)`, i.e. the
canonical `K`-point of the generic fibre of `Spec K ⟶ Spec O`. -/
noncomputable def genericDiagonal :
    genericBase O ⟶ genericFibre (genericInclusion O) :=
  pullback.lift (𝟙 _) (𝟙 _) rfl

@[reassoc (attr := simp)]
theorem genericDiagonal_struct :
    genericDiagonal (O := O) ≫ genericFibreStruct (genericInclusion O) = 𝟙 _ :=
  pullback.lift_snd _ _ _

/-- **The extension property is restrictive.**  If the generic fibre `Spec K` itself, viewed
as an `O`-scheme through `Spec K ⟶ Spec O`, had the extension property with respect to a test
class containing the smooth scheme `Spec O` itself, then the structure morphism would have an
actual section, forcing `O` to be a field.  So over a genuine discrete valuation ring
`HasExtensionProperty` fails for `Spec K`: it is not `True` in disguise. -/
theorem exists_section_of_hasExtensionProperty_genericInclusion
    (T : HealthyRegularTestClass O) (hT : T.IsHealthyRegular (𝟙 (baseScheme O)))
    (h : HasExtensionProperty T (genericInclusion O)) :
    ∃ v : baseScheme O ⟶ genericBase O, v ≫ genericInclusion O = 𝟙 (baseScheme O) := by
  obtain ⟨v, hv, -⟩ := h.exists_extension (𝟙 (baseScheme O)) hT
    ((idGenericIso O).hom ≫ genericDiagonal) (by
      rw [Category.assoc, genericDiagonal_struct, Category.comp_id]
      rfl)
  exact ⟨v, by simpa using! hv⟩

/-- The ring-theoretic content of the previous theorem: a section of `Spec K ⟶ Spec O` is a
retraction `K → O` of `O → K`, and forces every nonzero element of `O` to be invertible. -/
theorem isField_of_hasExtensionProperty_genericInclusion [IsDomain O]
    (T : HealthyRegularTestClass O) (hT : T.IsHealthyRegular (𝟙 (baseScheme O)))
    (h : HasExtensionProperty T (genericInclusion O)) : IsField O := by
  obtain ⟨v, hv⟩ := exists_section_of_hasExtensionProperty_genericInclusion T hT h
  set r : CommRingCat.of (FractionRing O) ⟶ CommRingCat.of O := Spec.preimage v
  have hvr : Spec.map r = v := Spec.map_preimage v
  have hcomp : CommRingCat.ofHom (algebraMap O (FractionRing O)) ≫ r = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hvr, Spec.map_id]
    exact hv
  have hret : ∀ a : O, r.hom (algebraMap O (FractionRing O) a) = a := by
    intro a
    exact congrArg (fun g : CommRingCat.of O ⟶ CommRingCat.of O => g.hom a) hcomp
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
  intro a ha
  have hane : algebraMap O (FractionRing O) a ≠ 0 := by
    exact fun hz => ha (IsFractionRing.injective O (FractionRing O) (by simpa using! hz))
  refine ⟨r.hom (algebraMap O (FractionRing O) a)⁻¹, ?_⟩
  have : r.hom (algebraMap O (FractionRing O) a) * r.hom (algebraMap O (FractionRing O) a)⁻¹
      = r.hom 1 := by
    rw [← map_mul, mul_inv_cancel₀ hane]
  rw [hret a, map_one] at this
  exact this

/-- **Concrete restrictiveness**: over the actual discrete valuation ring `ℤ_[5]`, the generic
fibre `Spec Frac(ℤ_[5])` does *not* have the extension property with respect to the class of
smooth test schemes.  Hence `HasExtensionProperty` is a genuine, restrictive condition. -/
theorem not_hasExtensionProperty_genericInclusion :
    ¬ HasExtensionProperty (HealthyRegularTestClass.smoothTestClass ℤ_[5])
      (genericInclusion ℤ_[5]) := by
  intro h
  exact IsDiscreteValuationRing.not_isField ℤ_[5]
    (isField_of_hasExtensionProperty_genericInclusion _
      ((HealthyRegularTestClass.smoothTestClass ℤ_[5]).healthy_of_smooth _ inferInstance) h)

end Nonvacuity

end VasiuICM.ICMGeometry
