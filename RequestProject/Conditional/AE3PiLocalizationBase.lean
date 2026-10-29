import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.FieldTheory.IsSepClosed
import RequestProject.Conditional.QuotientBaseGeometry

/-!
# The source-exact `O` / `π`-localization base spine of Vasiu §4.3.4–§4.3.6(3)

This module implements the **base/localization spine** of Vasiu's §4.3.6(3)
situation, in the shape selected by
`ARCHITECTURE_INVERSION_AE3_O_PI_R0_R_SELECTION.md` and probed against the
pinned toolchain in `AE3_O_PI_LOCALIZATION_MATHLIB_AUDIT.md`:

```text
O, π  (a DVR and a uniformizer of it)
 ↓
R₀ ─────→ R₀[1/π]
 ↓          ↓
R  ─────→ R[1/π]
 ↓
R/I_i ──→ (R/I_i)[1/π]
```

## The source layers

Vasiu, *Integral canonical models of Shimura varieties of preabelian type*,
§4.3.4 and §4.3.6(3):

* `O` is a discrete valuation ring and `π ∈ O` a uniformizer of it.  Following
  Mathlib's own convention (`Mathlib/RingTheory/DiscreteValuationRing/Basic.lean`
  states explicitly that it does *not* define `Uniformizer`, because
  `Irreducible` already is that notion), the source's "`π` is a uniformizer" is
  recorded as `Irreducible π`, and the maximal-ideal form is **derived** in
  `maximalIdeal_eq_span_of_irreducible`.  No project-local `IsUniformizer`
  predicate is introduced.
* `R₀ : Type u₀` with `[CommRing R₀] [IsDomain R₀] [IsLocalRing R₀]
  [IsNoetherianRing R₀] [Algebra O R₀]` — a noetherian integral local
  `O`-algebra, an `O`-subalgebra of `R`.  The subalgebra condition is the
  standard proposition `Function.Injective (algebraMap O R₀)`, derived here
  from faithful flatness of the source map `O → R` and the scalar tower
  (`algebraMap_O_R0_injective_of_O_R_faithfullyFlat`); injectivity of
  `R₀ → R` is a field of `StrictHenselianSourceExtension`.
* `R : Type uR` with `[CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  [IsReduced R] [Algebra O R] [Algebra R₀ R] [IsScalarTower O R₀ R]` — a
  noetherian **reduced** local `O`-algebra, faithfully flat over `O`, and the
  strict henselization of `R₀`.  The whole point of this layer is that `R` may
  have several minimal components, so **no** `IsDomain R`, `Field K`,
  `Algebra R K` or `IsFractionRing R K` occurs anywhere in it: the source's
  "generic fibre" at this stage is inversion of `π`, not a fraction field.
* `R₀[1/π]`, `R[1/π]`, `(R/I_i)[1/π]`, `(R/(I_i+I_j))[1/π]` are the
  `π`-localizations, realized as `Localization.Away (algebraMap O · π)`, with
  every transition map **constructed** by `IsLocalization.map` and every
  commuting square **proved** by `IsLocalization.map_comp`.

Each declaration below carries exactly the hypotheses it uses; the layer lists
above are the ambient source context, not a demand that every lemma repeat it.
The `π`-localization spine itself needs no domain, local, noetherian or reduced
hypothesis at all — those are source hypotheses consumed elsewhere.

## What is a genuine construction here and what is an external boundary

* concrete: the `O`/DVR/uniformizer layer, the `R₀` layer, the `R` layer;
* constructed: all `π`-localizations, all transition maps, all commuting
  squares, the derived `Algebra` and `IsScalarTower` instances;
* **unavailable in pinned Mathlib**: the strict henselization itself.  There is
  no `strictHenselization` construction and no strict-henselization universal
  property in the pinned Mathlib tree (`AE3_O_PI_LOCALIZATION_MATHLIB_AUDIT.md`,
  §5.1).  `StrictHenselianSourceExtension R₀ R` therefore packages only *fixed
  standard consequences* of the source's hypothesis "`R` is the strict
  henselization of `R₀`" — injectivity, locality and faithful flatness of the
  actual `algebraMap R₀ R` — and is an explicitly declared **Target-O external
  construction boundary**, not a definition of strict henselization and not a
  caller-selectable predicate.

No affine group is migrated in this module, and no Moonen/Vasiu endpoint is
strengthened by it.  See `AE3_O_PI_LOCALIZATION_IMPLEMENTATION_REPORT.md`.
-/

namespace VasiuICM

universe u u₀ uR v

namespace PiLocalizationBase

/-! ## 1. The `O` layer: a DVR and its uniformizer

Vasiu §4.3.4: "let `O` be a discrete valuation ring … and let `π` be a
uniformizer of it".  The DVR is Mathlib's `IsDiscreteValuationRing`; the
uniformizer is `Irreducible π`.
-/

section DVR

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- **Vasiu §4.3.4, uniformizer.**  The standard maximal-ideal characterisation
of a uniformizer of a discrete valuation ring, derived from the pinned Mathlib
theorem `IsDiscreteValuationRing.irreducible_iff_uniformizer`, whose actual
signature is `Irreducible ϖ ↔ IsLocalRing.maximalIdeal R = Ideal.span {ϖ}`.

This is the reason no project-local `IsUniformizer : O → Prop` is introduced:
`Irreducible π` *is* the uniformizer condition. -/
theorem maximalIdeal_eq_span_of_irreducible {π : O} (hπ : Irreducible π) :
    IsLocalRing.maximalIdeal O = Ideal.span {π} :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ

/-- Converse direction of `maximalIdeal_eq_span_of_irreducible`: a generator of
the maximal ideal of a DVR is a uniformizer in the sense of Vasiu §4.3.4. -/
theorem irreducible_of_maximalIdeal_eq_span {π : O}
    (h : IsLocalRing.maximalIdeal O = Ideal.span {π}) : Irreducible π :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mpr h

end DVR

section UniformizerBasics

variable {O : Type u} [CommRing O]

/-- A uniformizer is nonzero (Vasiu §4.3.4 inverts `π`, so this is the minimal
sanity consequence of the selected representation `Irreducible π`). -/
theorem uniformizer_ne_zero {π : O} (hπ : Irreducible π) : π ≠ 0 :=
  hπ.ne_zero

/-- A uniformizer is not a unit, so `B[1/π]` is a genuine localization and not a
triviality. -/
theorem uniformizer_not_isUnit {π : O} (hπ : Irreducible π) : ¬ IsUnit π :=
  hπ.not_isUnit

end UniformizerBasics

/-! ## 2. The generic `π`-localization construction

For any `O`-algebra `B`, `B[1/π]` is `Localization.Away (algebraMap O B π)`:
the source inverts the image of the *base* uniformizer, and this is recorded
literally.
-/

/-- **`B[1/π]` for an `O`-algebra `B`** (Vasiu §4.3.4–§4.3.6(3): the "generic
fibre" in the sense of inverting `π`).  This is `Localization.Away` applied to
the image of the uniformizer, so it is never a fraction field. -/
abbrev PiLocalization (O : Type u) [CommRing O] (π : O) (B : Type v) [CommRing B]
    [Algebra O B] : Type v :=
  Localization.Away (algebraMap O B π)

section GenericMap

variable {O : Type u} [CommRing O] (π : O)
variable {A : Type*} [CommRing A] [Algebra O A]
variable {B : Type*} [CommRing B] [Algebra O B]

/-- **The canonical map `A[1/π] → B[1/π]`** induced by an `O`-algebra map
`f : A →+* B` (given as a ring map together with its `O`-compatibility, so that
the compatibility never becomes a structure field).

Constructed with `IsLocalization.map`.  `IsLocalization.Away.map` cannot be used
here: it demands an `IsLocalization.Away (f (algebraMap O A π))` instance, while
the source's `B[1/π]` inverts the syntactically different element
`algebraMap O B π`; the two agree only propositionally.  See
`AE3_O_PI_LOCALIZATION_MATHLIB_AUDIT.md` §2.2 for the recorded failing probe. -/
noncomputable def piLocalizationMap (f : A →+* B)
    (hf : ∀ x : O, f (algebraMap O A x) = algebraMap O B x) :
    PiLocalization O π A →+* PiLocalization O π B :=
  IsLocalization.map (M := Submonoid.powers (algebraMap O A π))
    (T := Submonoid.powers (algebraMap O B π)) _ f
    (by
      rintro x ⟨n, rfl⟩
      exact ⟨n, by simp [map_pow, hf]⟩)

/-- **The localization square of `piLocalizationMap` is a theorem**, proved by
`IsLocalization.map_comp`, never a compatibility field:

```text
A ───────→ B
│          │
▼          ▼
A[1/π] ──→ B[1/π]
```
-/
theorem piLocalizationMap_comp (f : A →+* B)
    (hf : ∀ x : O, f (algebraMap O A x) = algebraMap O B x) :
    (piLocalizationMap π f hf).comp (algebraMap A (PiLocalization O π A))
      = (algebraMap B (PiLocalization O π B)).comp f :=
  IsLocalization.map_comp _

/-- Pointwise form of `piLocalizationMap_comp`. -/
theorem piLocalizationMap_apply_algebraMap (f : A →+* B)
    (hf : ∀ x : O, f (algebraMap O A x) = algebraMap O B x) (a : A) :
    piLocalizationMap π f hf (algebraMap A (PiLocalization O π A) a)
      = algebraMap B (PiLocalization O π B) (f a) :=
  IsLocalization.map_eq _ _

/-- The canonical map of `π`-localizations is `O`-compatible: it sends the image
of `x : O` in `A[1/π]` to its image in `B[1/π]`.  This is what makes the derived
`Algebra`/`IsScalarTower` instances below canonical. -/
theorem piLocalizationMap_algebraMap_base (f : A →+* B)
    (hf : ∀ x : O, f (algebraMap O A x) = algebraMap O B x) (x : O) :
    piLocalizationMap π f hf (algebraMap O (PiLocalization O π A) x)
      = algebraMap O (PiLocalization O π B) x := by
  rw [IsScalarTower.algebraMap_apply O A (PiLocalization O π A),
    piLocalizationMap_apply_algebraMap, hf,
    ← IsScalarTower.algebraMap_apply O B (PiLocalization O π B)]

end GenericMap

/-- `O`-compatibility of an algebra map in a scalar tower, in the exact shape
consumed by `piLocalizationMap`. -/
theorem algebraMap_comp_of_tower (O : Type u) [CommRing O] (A : Type*) [CommRing A]
    (B : Type*) [CommRing B] [Algebra O A] [Algebra O B] [Algebra A B] [IsScalarTower O A B]
    (x : O) : algebraMap A B (algebraMap O A x) = algebraMap O B x :=
  (IsScalarTower.algebraMap_apply O A B x).symm

/-! ## 3. The `R₀` layer

Vasiu §4.3.6(3): `R₀` is a noetherian integral local `O`-subalgebra of `R`.
-/

section R0

variable (O : Type u) [CommRing O] (π : O)
variable (R₀ : Type u₀) [CommRing R₀] [Algebra O R₀]

/-- **`R₀[1/π]` of Vasiu §4.3.6(3)**: the `π`-localization of the noetherian
integral local `O`-algebra `R₀`, over which the source's `H₀'` lives.  This is
*not* `Frac(R₀)`: the fraction field of `R₀` belongs to the separate §4.3.7(3)
layer and is deliberately absent from this module. -/
noncomputable abbrev R0PiLocalization : Type u₀ := PiLocalization O π R₀

/-- The noetherian hypothesis on `R₀` propagates to `R₀[1/π]`. -/
theorem isNoetherianRing_R0PiLocalization [IsNoetherianRing R₀] :
    IsNoetherianRing (R0PiLocalization O π R₀) := inferInstance

/-- **The integrality of the `R₀` layer propagates to `R₀[1/π]`** as soon as the
uniformizer has nonzero image, which is the *only* place in this module where a
domain hypothesis is used.  The contrast with the `R` layer — where no analogous
statement exists and none may be added — is the source's distinction between the
integral base `R₀` and the merely reduced strict henselization `R`. -/
theorem isDomain_R0PiLocalization [IsDomain R₀] (h : algebraMap O R₀ π ≠ 0) :
    IsDomain (R0PiLocalization O π R₀) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (R0PiLocalization O π R₀)
    (powers_le_nonZeroDivisors_of_noZeroDivisors h)

end R0

/-! ## 4. The `R` layer

Vasiu §4.3.6(3): `R` is a noetherian reduced local `O`-algebra, faithfully flat
over `O`, and the strict henselization of `R₀`.

**Hard prohibition** (documented design invariant; the former regression guard in
`RequestProject/Audit/GateTests.lean` was retired with the audit subsystem):
this layer never carries `IsDomain R`,
`Field K`, `Algebra R K` or `IsFractionRing R K`.  `R` may have several minimal
components — that is exactly what the chart ideals `I_i` of §4.3.6(3) describe.
-/

section RLayer

variable (O : Type u) [CommRing O] (π : O)
variable (R : Type uR) [CommRing R] [Algebra O R]

/-- **`R[1/π]` of Vasiu §4.3.6(3)**: the `π`-localization of the noetherian
reduced local `O`-algebra `R`.  No fraction field of `R` exists in this layer,
and `R` is not assumed to be a domain. -/
noncomputable abbrev RPiLocalization : Type uR := PiLocalization O π R

/-- **The reducedness of the source's `R` propagates to `R[1/π]`**, which is
what makes the reduced-overlap step of §4.3.6(3) meaningful.  Reducedness — not
integrality — is the correct hypothesis on this layer. -/
theorem isReduced_RPiLocalization [IsReduced R] : IsReduced (RPiLocalization O π R) :=
  inferInstance

/-- The noetherian hypothesis on `R` propagates to `R[1/π]`. -/
theorem isNoetherianRing_RPiLocalization [IsNoetherianRing R] :
    IsNoetherianRing (RPiLocalization O π R) := inferInstance

/-- **Derived injectivity for the faithfully flat `O`-algebra `R`** (Vasiu
§4.3.6(3): `R` is a faithfully flat `O`-algebra).  This is a *different*
faithful flatness from the `R₀ → R` one carried by
`StrictHenselianSourceExtension`, and neither is inferred from the other. -/
theorem algebraMap_O_R_injective_of_faithfullyFlat [Module.FaithfullyFlat O R] :
    Function.Injective (algebraMap O R) :=
  FaithfulSMul.algebraMap_injective O R

end RLayer

section FlatUniformizer

variable {O : Type u} [CommRing O] [IsDomain O] {π : O}

/-- **A nonzero uniformizer remains a non-zero-divisor after flat base
change.**  This is the source-exact reason that the map `R → R[1/π]` used in
§4.3.6(3) is injective: the source assumes that `R` is flat over the discrete
valuation ring `O`, so regularity of `π` is derived rather than supplied as an
additional hypothesis. -/
theorem pi_mem_nonZeroDivisors_of_flat (hπ : π ≠ 0)
    (B : Type v) [CommRing B] [Algebra O B] [Module.Flat O B] :
    algebraMap O B π ∈ nonZeroDivisors B := by
  have hreg : IsSMulRegular B π :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hπ)
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun z hz => hreg ?_, fun z hz => hreg ?_⟩
  · show π • z = π • 0
    rw [smul_zero, Algebra.smul_def]
    exact hz
  · show π • z = π • 0
    rw [smul_zero, Algebra.smul_def, mul_comm]
    exact hz

end FlatUniformizer

section R0Inclusion

variable (O : Type u) [CommRing O]
variable (R₀ : Type u₀) [CommRing R₀] [Algebra O R₀]
variable (R : Type uR) [CommRing R] [Algebra O R] [Algebra R₀ R]
variable [IsScalarTower O R₀ R]

/-- **The source inclusion `O ↪ R₀`, derived without a third faithful-flatness
hypothesis.**  Vasiu §4.3.6(3) assumes faithful flatness for `O → R`, not for
`O → R₀`.  Since `O → R` factors through `R₀` in the scalar tower, injectivity
of the composite forces the actual `algebraMap O R₀` to be injective.

This keeps the source's two faithful-flatness relations distinct: `O → R` here,
and `R₀ → R` in `StrictHenselianSourceExtension`. -/
theorem algebraMap_O_R0_injective_of_O_R_faithfullyFlat
    [Module.FaithfullyFlat O R] : Function.Injective (algebraMap O R₀) := by
  intro x y hxy
  apply algebraMap_O_R_injective_of_faithfullyFlat O R
  rw [IsScalarTower.algebraMap_apply O R₀ R x,
    IsScalarTower.algebraMap_apply O R₀ R y, hxy]

end R0Inclusion

/-! ## 5. The strict-henselization external boundary -/

/-- **Target-O external construction boundary: the strict henselization of
Vasiu §4.3.6(3).**

Pinned Mathlib contains **no** strict-henselization construction and no
strict-henselization universal property (full-tree probe recorded in
`AE3_O_PI_LOCALIZATION_MATHLIB_AUDIT.md` §5.1: no `strictHenselization`, no
`StrictHenselian*`).  The source hypothesis "`R` is the strict henselization of
the noetherian integral local subalgebra `R₀ ⊆ R`" can therefore *not* be stated
in its actual mathematical form in this toolchain.

What this structure does instead is package *fixed standard consequences* of
that hypothesis for the **actual** `algebraMap R₀ R`:

* `algebraMap_injective` — `R₀` is a subalgebra of `R` (source wording);
* `isLocalHom` — the strict henselization is a local homomorphism of local
  rings;
* `faithfullyFlat` — the strict henselization is a faithfully flat extension,
  which is what the later descent step of §4.3.6(3) consumes.

The two remaining standard consequences, `HenselianLocalRing R` and
`IsSepClosed (IsLocalRing.ResidueField R)`, are represented by Mathlib's actual
classes; they are properties of `R` alone and are collected in
`StrictHenselianRLayer`, so that instance search can consume them directly.

Deliberate design constraints, in the sense of the project's semantic gates:

* the map is **not** a field of the structure — it *is* `algebraMap R₀ R`;
* there is no `provenance`/`hypothesisName` string field: source provenance
  lives in docstrings, `SOURCE_LEDGER.md` and `GLOBAL_SOURCE_TYPE_CENSUS.md`,
  never in proof-relevant mathematical data;
* this is **not** a caller-selectable `IsStrictHenselization` predicate whose
  meaning is supplied by the endpoint caller: every field is a fixed standard
  mathematical property of a fixed map.

Limitation, stated exactly: an inhabitant of this structure is strictly weaker
than "`R` is the strict henselization of `R₀`", and nothing downstream may
pretend otherwise. -/
structure StrictHenselianSourceExtension (R₀ : Type u₀) (R : Type uR) [CommRing R₀] [CommRing R]
    [Algebra R₀ R] : Prop where
  /-- `R₀ ⊆ R` (Vasiu §4.3.6(3): `R₀` is a subalgebra of `R`). -/
  algebraMap_injective : Function.Injective (algebraMap R₀ R)
  /-- The strict henselization is a local homomorphism. -/
  isLocalHom : IsLocalHom (algebraMap R₀ R)
  /-- The strict henselization is faithfully flat; this is what the descent step
  of Vasiu §4.3.6(3) consumes.  It is *not* inferred from, and does not imply,
  faithful flatness of `O → R`. -/
  faithfullyFlat : Module.FaithfullyFlat R₀ R

namespace StrictHenselianSourceExtension

variable {R₀ : Type u₀} {R : Type uR} [CommRing R₀] [CommRing R] [Algebra R₀ R]

/-- **Derived injectivity for the faithfully flat map `R₀ → R`.**  Recomputed
from `Module.FaithfullyFlat` rather than read off the corresponding field, so
that the two facts are known to be consistent.  This is the `R₀ → R` companion
of `algebraMap_O_R_injective_of_faithfullyFlat`. -/
theorem algebraMap_injective_of_faithfullyFlat (h : StrictHenselianSourceExtension R₀ R) :
    Function.Injective (algebraMap R₀ R) :=
  have := h.faithfullyFlat
  FaithfulSMul.algebraMap_injective R₀ R

/-- The two injectivity statements agree: the recorded field and the one derived
from faithful flatness. -/
theorem algebraMap_injective_eq (h : StrictHenselianSourceExtension R₀ R) :
    h.algebraMap_injective = h.algebraMap_injective_of_faithfullyFlat := rfl

end StrictHenselianSourceExtension

/-- **The residual strict-henselian consequences on `R`.**  `HenselianLocalRing`
and separable-closedness of the residue field are Mathlib's actual classes; they
are bundled here only so that the boundary can be referred to as one object.  As
with `StrictHenselianSourceExtension`, this is *not* a definition of strict
henselization: it is the enumerated list of consumed consequences, and pinned
Mathlib supplies no construction producing them. -/
structure StrictHenselianRLayer (R : Type uR) [CommRing R] [IsLocalRing R] : Prop where
  /-- `R` is a henselian local ring. -/
  henselian : HenselianLocalRing R
  /-- The residue field of `R` is separably closed (`R` is *strictly*
  henselian). -/
  sepClosed : IsSepClosed (IsLocalRing.ResidueField R)

/-! ## 6. The spine `R₀ → R`, `R₀[1/π] → R[1/π]` -/

section Spine

variable (O : Type u) [CommRing O] (π : O)
variable (R₀ : Type u₀) [CommRing R₀] [Algebra O R₀]
variable (R : Type uR) [CommRing R] [Algebra O R] [Algebra R₀ R] [IsScalarTower O R₀ R]

/-- **The canonical map `R₀[1/π] → R[1/π]`**, constructed (not postulated) from
the `O`-algebra inclusion `R₀ ⊆ R` of Vasiu §4.3.6(3). -/
noncomputable def r0ToRPiLocalization :
    R0PiLocalization O π R₀ →+* RPiLocalization O π R :=
  piLocalizationMap π (algebraMap R₀ R) (algebraMap_comp_of_tower O R₀ R)

/-- **`r0_to_r_piLocalization_comm`.**  The square

```text
R₀ ────────→ R
│            │
▼            ▼
R₀[1/π] ──→ R[1/π]
```

commutes, as a theorem obtained from `IsLocalization.map_comp`. -/
theorem r0_to_r_piLocalization_comm :
    (r0ToRPiLocalization O π R₀ R).comp (algebraMap R₀ (R0PiLocalization O π R₀))
      = (algebraMap R (RPiLocalization O π R)).comp (algebraMap R₀ R) :=
  piLocalizationMap_comp _ _ _

/-- Pointwise form of `r0_to_r_piLocalization_comm`. -/
theorem r0ToRPiLocalization_algebraMap (x : R₀) :
    r0ToRPiLocalization O π R₀ R (algebraMap R₀ (R0PiLocalization O π R₀) x)
      = algebraMap R (RPiLocalization O π R) (algebraMap R₀ R x) :=
  piLocalizationMap_apply_algebraMap _ _ _ _

/-- The canonical map `R₀[1/π] → R[1/π]` is compatible with the structural maps
from `O`. -/
theorem r0ToRPiLocalization_algebraMap_base (x : O) :
    r0ToRPiLocalization O π R₀ R (algebraMap O (R0PiLocalization O π R₀) x)
      = algebraMap O (RPiLocalization O π R) x :=
  piLocalizationMap_algebraMap_base _ _ _ _

/-- The canonical `R₀[1/π]`-algebra structure on `R[1/π]`, derived from the
constructed map `r0ToRPiLocalization`.  This is the algebra structure along
which localized affine groups will later be base changed; it is a construction,
never caller-supplied data. -/
noncomputable scoped instance algebraR0PiRPi :
    Algebra (R0PiLocalization O π R₀) (RPiLocalization O π R) :=
  (r0ToRPiLocalization O π R₀ R).toAlgebra

theorem algebraMap_R0Pi_RPi_eq :
    algebraMap (R0PiLocalization O π R₀) (RPiLocalization O π R)
      = r0ToRPiLocalization O π R₀ R := rfl

/-- The scalar tower `R₀ → R₀[1/π] → R[1/π]`, derived canonically from the
commuting square. -/
scoped instance isScalarTowerR0R0PiRPi :
    IsScalarTower R₀ (R0PiLocalization O π R₀) (RPiLocalization O π R) :=
  IsScalarTower.of_algebraMap_eq (fun x => by
    show algebraMap R₀ (RPiLocalization O π R) x
      = r0ToRPiLocalization O π R₀ R (algebraMap R₀ (R0PiLocalization O π R₀) x)
    rw [r0ToRPiLocalization_algebraMap]
    exact IsScalarTower.algebraMap_apply R₀ R (RPiLocalization O π R) x)

/-- The scalar tower `O → R₀[1/π] → R[1/π]`. -/
scoped instance isScalarTowerOR0PiRPi :
    IsScalarTower O (R0PiLocalization O π R₀) (RPiLocalization O π R) :=
  IsScalarTower.of_algebraMap_eq (fun x => by
    show algebraMap O (RPiLocalization O π R) x
      = r0ToRPiLocalization O π R₀ R (algebraMap O (R0PiLocalization O π R₀) x)
    rw [r0ToRPiLocalization_algebraMap_base])

end Spine

/-! ## 7. Component and overlap `π`-localizations

The chart ideals `I_i ⊂ R` of Vasiu §4.3.6(3) and their quotient bases are
already built in `RequestProject/Conditional/AE3QuotientBase.lean`; this section
only adds their `π`-localizations and the canonical maps out of `R[1/π]`.
No affine group is attached to them.
-/

section Components

open QuotientBaseGeometry

variable (O : Type u) [CommRing O] (π : O)
variable {R : Type uR} [CommRing R] [Algebra O R]
variable {Index : Type v} (I : Index → Ideal R)

/-- **`(R/I_i)[1/π]`**: the `π`-localization of the component base `R/I_i` of
Vasiu §4.3.6(3), built on the already-existing `componentBase` of
`AE3QuotientBase.lean`. -/
noncomputable abbrev componentPiLocalization (i : Index) : Type uR :=
  PiLocalization O π (componentBase I i)

/-- **`(R/(I_i+I_j))[1/π]`**: the `π`-localization of the pairwise overlap base
`R/(I_i+I_j)` of Vasiu §4.3.6(3). -/
noncomputable abbrev overlapPiLocalization (i j : Index) : Type uR :=
  PiLocalization O π (overlapBase I i j)

/-- **The canonical map `R[1/π] → (R/I_i)[1/π]`**, constructed from the quotient
map `R ↠ R/I_i` by `IsLocalization.map`. -/
noncomputable def rToComponentPiLocalization (i : Index) :
    RPiLocalization O π R →+* componentPiLocalization O π I i :=
  piLocalizationMap π (componentQuotient I i)
    (algebraMap_comp_of_tower O R (componentBase I i))

/-- **`r_to_component_piLocalization_comm`.**  The localization square

```text
R ────────→ R/I_i
│             │
▼             ▼
R[1/π] ──→ (R/I_i)[1/π]
```

commutes. -/
theorem r_to_component_piLocalization_comm (i : Index) :
    (rToComponentPiLocalization O π I i).comp (algebraMap R (RPiLocalization O π R))
      = (algebraMap (componentBase I i) (componentPiLocalization O π I i)).comp
          (componentQuotient I i) :=
  piLocalizationMap_comp _ _ _

/-- Pointwise form of `r_to_component_piLocalization_comm`. -/
theorem rToComponentPiLocalization_algebraMap (i : Index) (x : R) :
    rToComponentPiLocalization O π I i (algebraMap R (RPiLocalization O π R) x)
      = algebraMap (componentBase I i) (componentPiLocalization O π I i)
          (componentQuotient I i x) :=
  piLocalizationMap_apply_algebraMap _ _ _ _

/-- The canonical map `R[1/π] → (R/I_i)[1/π]` is compatible with the structural
maps from `O`. -/
theorem rToComponentPiLocalization_algebraMap_base (i : Index) (x : O) :
    rToComponentPiLocalization O π I i (algebraMap O (RPiLocalization O π R) x)
      = algebraMap O (componentPiLocalization O π I i) x :=
  piLocalizationMap_algebraMap_base _ _ _ _

/-- **The canonical map `R[1/π] → (R/(I_i+I_j))[1/π]`**, constructed from the
overlap quotient map `R ↠ R/(I_i+I_j)`.  This is the "essentially free" pairwise
version of `rToComponentPiLocalization`. -/
noncomputable def rToOverlapPiLocalization (i j : Index) :
    RPiLocalization O π R →+* overlapPiLocalization O π I i j :=
  piLocalizationMap π (overlapQuotient I i j)
    (algebraMap_comp_of_tower O R (overlapBase I i j))

/-- **`r_to_overlap_piLocalization_comm`.**  The localization square

```text
R ─────────→ R/(I_i+I_j)
│                │
▼                ▼
R[1/π] ──→ (R/(I_i+I_j))[1/π]
```

commutes. -/
theorem r_to_overlap_piLocalization_comm (i j : Index) :
    (rToOverlapPiLocalization O π I i j).comp (algebraMap R (RPiLocalization O π R))
      = (algebraMap (overlapBase I i j) (overlapPiLocalization O π I i j)).comp
          (overlapQuotient I i j) :=
  piLocalizationMap_comp _ _ _

/-- Pointwise form of `r_to_overlap_piLocalization_comm`. -/
theorem rToOverlapPiLocalization_algebraMap (i j : Index) (x : R) :
    rToOverlapPiLocalization O π I i j (algebraMap R (RPiLocalization O π R) x)
      = algebraMap (overlapBase I i j) (overlapPiLocalization O π I i j)
          (overlapQuotient I i j x) :=
  piLocalizationMap_apply_algebraMap _ _ _ _

/-- The canonical map `R[1/π] → (R/(I_i+I_j))[1/π]` is compatible with the
structural maps from `O`. -/
theorem rToOverlapPiLocalization_algebraMap_base (i j : Index) (x : O) :
    rToOverlapPiLocalization O π I i j (algebraMap O (RPiLocalization O π R) x)
      = algebraMap O (overlapPiLocalization O π I i j) x :=
  piLocalizationMap_algebraMap_base _ _ _ _

/-- **The canonical map `(R/I_i)[1/π] → (R/(I_i+I_j))[1/π]`**, constructed from
the restriction `R/I_i ↠ R/(I_i+I_j)` of `AE3QuotientBase.lean`. -/
noncomputable def componentToOverlapPiLocalization (i j : Index) :
    componentPiLocalization O π I i →+* overlapPiLocalization O π I i j :=
  piLocalizationMap π (componentToOverlapLeft I i j).toRingHom
    (fun x => by
      rw [IsScalarTower.algebraMap_apply O R (componentBase I i),
        IsScalarTower.algebraMap_apply O R (overlapBase I i j)]
      rfl)

/-- The localization square of `componentToOverlapPiLocalization`:

```text
R/I_i ──────────→ R/(I_i+I_j)
│                      │
▼                      ▼
(R/I_i)[1/π] ──→ (R/(I_i+I_j))[1/π]
```
-/
theorem component_to_overlap_piLocalization_comm (i j : Index) :
    (componentToOverlapPiLocalization O π I i j).comp
        (algebraMap (componentBase I i) (componentPiLocalization O π I i))
      = (algebraMap (overlapBase I i j) (overlapPiLocalization O π I i j)).comp
          (componentToOverlapLeft I i j).toRingHom :=
  piLocalizationMap_comp _ _ _

/-- The three localization squares compose: going `R[1/π] → (R/I_i)[1/π] →
(R/(I_i+I_j))[1/π]` agrees with the direct map `R[1/π] → (R/(I_i+I_j))[1/π]`.
This is the compatibility that later base changes of affine groups consume, and
it is a theorem, not a compatibility field. -/
theorem componentToOverlapPiLocalization_comp_rToComponent (i j : Index) :
    (componentToOverlapPiLocalization O π I i j).comp (rToComponentPiLocalization O π I i)
      = rToOverlapPiLocalization O π I i j := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (algebraMap O R π)) ?_
  ext x
  simp only [RingHom.comp_apply, rToComponentPiLocalization_algebraMap,
    rToOverlapPiLocalization_algebraMap]
  rw [componentToOverlapPiLocalization, piLocalizationMap_apply_algebraMap]
  rfl

end Components

end PiLocalizationBase

end VasiuICM
