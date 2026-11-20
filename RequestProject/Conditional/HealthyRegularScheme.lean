import RequestProject.Conditional.IntegralCanonicalModelGeometry
import RequestProject.Crystalline.AbelianSchemeCore
import RequestProject.Foundations.RegularLocalRing

/-!
# Healthy regular schemes [Va3, 3.2.1 1), 2)]

This file gives an actual definition of Vasiu's *healthy regular schemes* over the arithmetic
base `Spec O` of `RequestProject/Conditional/IntegralCanonicalModelGeometry.lean`, using the
repository's actual abelian schemes `VasiuICM.AbelianSchemeCore`
(`RequestProject/Crystalline/AbelianSchemeCore.lean`: smooth proper commutative group schemes
with geometrically connected fibres), and packages it as an inhabitant
`healthyRegularTestClass` of the general interface `HealthyRegularTestClass`.

## Source definitions [Va3, 3.2.1]

> 1) A pair `(Y,U)`, with `Y` a flat scheme over `Spec ℤ` and with `U` an open subscheme of `Y`
> containing the generic fibre `Y_ℚ` of `Y` and such that the complement of `U` in `Y` is of
> codimension in `Y` at least 2, is called an extensible pair. [...]
> A normal scheme `Y` flat over `Spec ℤ` is called
> 2) healthy if for any extensible pair `(Y,U)`, every abelian scheme over `U` extends to an
> abelian scheme over `Y`.

A healthy regular scheme is a regular healthy (normal) scheme.

## Encoding choices

* **Base.**  Everything is stated over the actual base `baseScheme O = Spec O`, with the actual
  structure morphism `fY : Y ⟶ Spec O`, as in `HasExtensionProperty`.  The source's `Y_ℚ` is
  encoded as the actual generic fibre `Y_K = Y ×_{Spec O} Spec K` (`genericFibre fY`); `U`
  contains `Y_K` means that the image of the actual projection `genericFibreProj fY` lies in
  `U`.  For `O` a DVR of mixed characteristic `(0,p)` (the source's situation), `O[1/p] = K`, so
  `Y_ℚ = Y_K` and this is literally the source condition.
* **Codimension.**  `codim(Y \ U, Y) ≥ 2` is encoded as: every point `y ∉ U` has local ring
  `𝒪_{Y,y}` of Krull dimension `≥ 2` (`ringKrullDim` of the actual stalk).  This is the standard
  equivalent: the codimension of a closed subset `Z` is the infimum over the irreducible closed
  subsets `{z}⁻ ⊆ Z` of `codim({z}⁻, Y) = dim 𝒪_{Y,z}` (EGA 0_IV 14.2.1, Stacks Tag 02IZ), and
  every irreducible closed subset of a scheme has a generic point.
* **Normal.**  Every stalk is an integrally closed domain (Stacks Tag 033H).
* **Regular.**  `Y` is locally noetherian and every stalk is a regular local ring in the sense
  of `VasiuICM.Foundations.IsRegularLocalRing` (Krull dimension = embedding dimension;
  noetherianity of the stalk is part of the condition, so no stalk instance is needed).
* **Flat.**  Mathlib's actual `Flat fY`.
* **Extension of abelian schemes.**  An abelian scheme `A` over `U` extends to `Y` if there is an
  abelian scheme `A'` over `Y` whose actual base change `A' ×_Y U` along the actual open
  immersion `U.ι` is isomorphic to `A` as a group object of `Over U` (an isomorphism in
  `Over U` which is a monoid homomorphism, `IsMonHom`).

## Faltings' theorem

The only external input is Faltings' theorem [Fa4], [Va3, 3.2.2 1), 3.2.17], [Pur, Prop. 4.1],
recorded as the `Prop`-valued hypothesis `FaltingsHealthyTheorem O p e`, *restricted to its
scope*: it is an implication whose premise `IsFaltingsBase O p e` says that `O` is a DVR of
mixed characteristic `(0,p)` with absolute ramification index `e` and `e + 1 < p`.  We state it
for regular `Y` whose structure morphism is (discretely, ring-theoretically) formally smooth on
affine opens; this is a sub-case of the source's "formally smooth" (discrete formal smoothness
implies formal smoothness for any linear topology).  The second input,
`SmoothRegularityTheorem O`, is the standard fact that a smooth scheme over a DVR is regular
(Stacks Tag 07NF / 036D, together with local noetherianity of schemes locally of finite
presentation over a noetherian base); it is stated only for DVRs `O`.

Neither theorem is proved here.

## Main declarations

* `IsExtensibleOpen`, `IsNormalScheme`, `IsRegularScheme`, `AbelianSchemeCore.ExtendsTo`,
  `IsHealthy`, `IsHealthyRegular` — the source notions.
* `IsFaltingsBase`, `FaltingsHealthyTheorem`, `SmoothRegularityTheorem` — the scoped inputs.
* `healthyRegularTestClass` — the test class whose predicate is `IsHealthyRegular`.
* `HealthyRegularTestClass.Subclass`, `HasExtensionProperty.mono`,
  `smoothTestClass_subclass_healthyRegularTestClass`,
  `hasExtensionProperty_smooth_of_healthy` — comparison with `smoothTestClass`.
-/

namespace VasiuICM.ICMGeometry

open AlgebraicGeometry CategoryTheory Limits

universe u

/-! ## 1. Local notions: codimension, normality, regularity -/

/-- **The complement of `U` has codimension `≥ 2` in `Y`**: every point `y ∉ U` has local ring
of Krull dimension at least two.  (Equivalent to the usual definition via irreducible closed
subsets, see the module docstring.) -/
def HasCodimAtLeastTwoComplement {Y : Scheme.{u}} (U : Y.Opens) : Prop :=
  ∀ y : Y, y ∉ U → (2 : WithBot ℕ∞) ≤ ringKrullDim (Y.presheaf.stalk y)

/-- **A normal scheme** (Stacks Tag 033H): every local ring is an integrally closed domain. -/
def IsNormalScheme (Y : Scheme.{u}) : Prop :=
  ∀ y : Y, IsDomain (Y.presheaf.stalk y) ∧ IsIntegrallyClosed (Y.presheaf.stalk y)

/-- **A regular scheme**: locally noetherian, with every local ring a (noetherian) regular local
ring in the sense of `VasiuICM.Foundations.IsRegularLocalRing`. -/
def IsRegularScheme (Y : Scheme.{u}) : Prop :=
  IsLocallyNoetherian Y ∧
    ∀ y : Y, ∃ _ : IsNoetherianRing (Y.presheaf.stalk y),
      VasiuICM.Foundations.IsRegularLocalRing (Y.presheaf.stalk y)

/-! ## 2. Extensible pairs and healthy schemes -/

variable {O : Type u} [CommRing O]

/-- **`(Y, U)` is an extensible pair [Va3, 3.2.1 1)]** (flatness of `Y` being imposed in
`IsHealthy`): `U` contains the actual generic fibre `Y_K` and its complement has codimension
`≥ 2`. -/
def IsExtensibleOpen {Y : Scheme.{u}} (fY : Y ⟶ baseScheme O) (U : Y.Opens) : Prop :=
  Set.range (genericFibreProj fY).base ⊆ (U : Set Y) ∧ HasCodimAtLeastTwoComplement U

/-- **`A'` over `Y` extends `A` over `U`**: the actual base change `A' ×_Y U` along the actual
open immersion `U.ι` is isomorphic to `A` as a group scheme over `U`. -/
def AbelianSchemeCore.ExtendsTo {Y : Scheme.{u}} {U : Y.Opens}
    (A : VasiuICM.AbelianSchemeCore U.toScheme) (A' : VasiuICM.AbelianSchemeCore Y) : Prop :=
  ∃ e : A.toCommGroupSchemeOver.overObj ≅ (A'.toCommGroupSchemeOver.baseChange U.ι).overObj,
    IsMonHom e.hom

/-- **A healthy scheme over `O` [Va3, 3.2.1 2)]**: `Y` is normal and flat over `O`, and for every
extensible pair `(Y, U)` every abelian scheme over `U` extends to an abelian scheme over `Y`. -/
def IsHealthy {Y : Scheme.{u}} (fY : Y ⟶ baseScheme O) : Prop :=
  IsNormalScheme Y ∧ Flat fY ∧
    ∀ U : Y.Opens, IsExtensibleOpen fY U →
      ∀ A : VasiuICM.AbelianSchemeCore U.toScheme,
        ∃ A' : VasiuICM.AbelianSchemeCore Y, AbelianSchemeCore.ExtendsTo A A'

/-- **A healthy regular scheme over `O` [Va3, 3.2.1 2)]**: a regular healthy scheme. -/
def IsHealthyRegular {Y : Scheme.{u}} (fY : Y ⟶ baseScheme O) : Prop :=
  IsRegularScheme Y ∧ IsHealthy fY

/-! ## 3. The scoped external inputs -/

/-- **(Discrete) formal smoothness of `fY` on affine opens**: for all affine opens
`U ⊆ Spec O`, `V ⊆ fY⁻¹ U`, the actual ring map `Γ(Spec O, U) → Γ(Y, V)` is formally smooth.
(Same shape as Mathlib's definition of `Smooth`, without finite presentation.) -/
def IsFormallySmoothOver {Y : Scheme.{u}} (fY : Y ⟶ baseScheme O) : Prop :=
  ∀ {U : (baseScheme O).Opens} (_ : IsAffineOpen U) {V : Y.Opens} (_ : IsAffineOpen V)
    (e : V ≤ fY ⁻¹ᵁ U), (fY.appLE U V e).hom.FormallySmooth

/-- A smooth morphism is formally smooth on affine opens. -/
theorem isFormallySmoothOver_of_smooth {Y : Scheme.{u}} (fY : Y ⟶ baseScheme O)
    (h : Smooth fY) : IsFormallySmoothOver fY := fun hU _ hV e =>
  (RingHom.smooth_def.mp (h.smooth_appLE hU hV e)).1

/-- **The scope of Faltings' theorem**: `O` is a DVR of mixed characteristic `(0, p)`, with
absolute ramification index `e` (`𝔪^e = (p)`), and `e + 1 < p`.  For the source's
`O = O_(v)` (unramified, `p ≥ 3`) one has `e = 1`. -/
def IsFaltingsBase (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (p e : ℕ) : Prop :=
  p.Prime ∧ CharZero O ∧ CharP (IsLocalRing.ResidueField O) p ∧
    IsLocalRing.maximalIdeal O ^ e = Ideal.span {(p : O)} ∧ e + 1 < p

/-- **Faltings' theorem** [Fa4], [Va3, 3.2.2 1), 3.2.17], [Pur, Prop. 4.1], restricted to its
scope: over a DVR `O` of mixed characteristic `(0,p)` with ramification index `e`, `e + 1 < p`,
every regular scheme formally smooth over `O` is healthy.  Not proved here; a `Prop`, to be
supplied as a hypothesis. -/
def FaltingsHealthyTheorem (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (p e : ℕ) : Prop :=
  IsFaltingsBase O p e →
    ∀ ⦃Y : Scheme.{u}⦄ (fY : Y ⟶ baseScheme O), IsRegularScheme Y → IsFormallySmoothOver fY →
      IsHealthy fY

/-- **Smooth schemes over a DVR are regular** (Stacks Tags 07NF, 036D).  Standard; not proved
here; a `Prop`, to be supplied as a hypothesis. -/
def SmoothRegularityTheorem (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] :
    Prop :=
  ∀ ⦃Y : Scheme.{u}⦄ (fY : Y ⟶ baseScheme O), Smooth fY → IsRegularScheme Y

/-! ## 4. The healthy regular test class -/

section TestClass

variable [IsDomain O] [IsDiscreteValuationRing O] {p e : ℕ}

/-- **Vasiu's healthy regular test class**, whose predicate is the actual definition
`IsHealthyRegular`; the Faltings constraint `healthy_of_smooth` is discharged from the scoped
hypotheses. -/
def healthyRegularTestClass (hbase : IsFaltingsBase O p e) (hF : FaltingsHealthyTheorem O p e)
    (hreg : SmoothRegularityTheorem O) : HealthyRegularTestClass O where
  IsHealthyRegular := fun fY => IsHealthyRegular fY
  healthy_of_smooth := fun fY hs =>
    ⟨hreg fY hs, hF hbase fY (hreg fY hs) (isFormallySmoothOver_of_smooth fY hs)⟩

@[simp]
theorem healthyRegularTestClass_isHealthyRegular (hbase : IsFaltingsBase O p e)
    (hF : FaltingsHealthyTheorem O p e) (hreg : SmoothRegularityTheorem O) {Y : Scheme.{u}}
    (fY : Y ⟶ baseScheme O) :
    (healthyRegularTestClass hbase hF hreg).IsHealthyRegular fY ↔ IsHealthyRegular fY :=
  Iff.rfl

end TestClass

/-! ## 5. Comparison with the smooth test class -/

namespace HealthyRegularTestClass

/-- `T` is a subclass of `T'`: every `T`-test scheme is a `T'`-test scheme. -/
def Subclass (T T' : HealthyRegularTestClass O) : Prop :=
  ∀ ⦃Y : Scheme.{u}⦄ (fY : Y ⟶ baseScheme O), T.IsHealthyRegular fY → T'.IsHealthyRegular fY

/-- The smooth test class is the smallest admissible test class. -/
theorem smoothTestClass_subclass (T : HealthyRegularTestClass O) :
    Subclass (smoothTestClass O) T := fun _ fY h => T.healthy_of_smooth fY h

end HealthyRegularTestClass

/-- **EP is antitone in the test class**: the EP for a larger class implies it for a smaller
one. -/
theorem HasExtensionProperty.mono {T T' : HealthyRegularTestClass O}
    (hT : HealthyRegularTestClass.Subclass T T') {M : Scheme.{u}} {f : M ⟶ baseScheme O}
    (h : HasExtensionProperty T' f) : HasExtensionProperty T f :=
  fun _ fY hY => h fY (hT fY hY)

section Comparison

variable [IsDomain O] [IsDiscreteValuationRing O] {p e : ℕ}

/-- **`smoothTestClass ≤ healthyRegularTestClass`** under the scoped Faltings and regularity
hypotheses: every smooth `O`-scheme is a healthy regular scheme. -/
theorem smoothTestClass_subclass_healthyRegularTestClass (hbase : IsFaltingsBase O p e)
    (hF : FaltingsHealthyTheorem O p e) (hreg : SmoothRegularityTheorem O) :
    HealthyRegularTestClass.Subclass (HealthyRegularTestClass.smoothTestClass O)
      (healthyRegularTestClass hbase hF hreg) :=
  HealthyRegularTestClass.smoothTestClass_subclass _

/-- Pointwise form: a smooth `O`-scheme is healthy regular. -/
theorem isHealthyRegular_of_smooth (hbase : IsFaltingsBase O p e)
    (hF : FaltingsHealthyTheorem O p e) (hreg : SmoothRegularityTheorem O) {Y : Scheme.{u}}
    (fY : Y ⟶ baseScheme O) (hs : Smooth fY) : IsHealthyRegular fY :=
  (healthyRegularTestClass hbase hF hreg).healthy_of_smooth fY hs

/-- **EP for healthy regular tests implies EP for smooth tests.** -/
theorem hasExtensionProperty_smooth_of_healthy (hbase : IsFaltingsBase O p e)
    (hF : FaltingsHealthyTheorem O p e) (hreg : SmoothRegularityTheorem O) {M : Scheme.{u}}
    {f : M ⟶ baseScheme O} (h : HasExtensionProperty (healthyRegularTestClass hbase hF hreg) f) :
    HasExtensionProperty (HealthyRegularTestClass.smoothTestClass O) f :=
  h.mono (smoothTestClass_subclass_healthyRegularTestClass hbase hF hreg)

end Comparison

end VasiuICM.ICMGeometry
