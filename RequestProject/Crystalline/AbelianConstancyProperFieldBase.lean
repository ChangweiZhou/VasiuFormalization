import RequestProject.Crystalline.AbelianConstancyStructureSheaf
import RequestProject.Crystalline.AbelianSchemeCore
import RequestProject.Crystalline.AbelianBaseChange
import RequestProject.Crystalline.AbelianExtVecH1ProjectiveModule
import RequestProject.Verified.SmoothOverFieldReduced
import RequestProject.Verified.ConnectedReducedGlobalSectionsField
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# `Γ(A, O_A) = K` for a proper integral group scheme over a field, and constancy

Informal source references.

* B. Mazur and W. Messing, *Universal extensions and one dimensional crystalline
  cohomology*, LNM 370, Ch. I: the exact sequence of the universal extension
  begins with `Hom(A, V) = 0` for an abelian scheme `A` and a vector group `V`.
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264, Ch. I:
  the same rigidity statement.
* Mumford, *Abelian Varieties*, §II.4 (and EGA III 7.8 in the relative case):
  for an abelian variety `A` over a field `K` one has `Γ(A, O_A) = K`, whence
  every morphism from `A` to an affine `K`-scheme is constant.

## What this file does (round M-CRYS 6I, field base — the input becomes a theorem)

`RequestProject/Crystalline/AbelianConstancyAffineBase.lean` proved

```text
IsIso (A.hom.appTop)  ⟹  ProperConstancyIntoVectorGroups A          (affine base)
```

but left the global-sections hypothesis `Γ(S, O_S) ≅ Γ(A, O_A)` — the elementary
avatar of `f_*O_A = O_S` — as an unproved classical input.  Over a **field**
base that hypothesis is here *proved*, from properness alone:

* `Γ(A, O_A)` is a field, because `A` is integral and universally closed over
  `Spec K` (Mathlib's `AlgebraicGeometry.isField_of_universallyClosed`);
* the identity section of the group scheme splits `Γ(Spec K) → Γ(A, O_A)`, and a
  ring homomorphism out of a field is injective, so the splitting forces the
  structure map on global sections to be bijective.

No algebraic closedness, no finite type and no coherent-cohomology input is
needed; in particular the argument covers an abelian variety over an arbitrary
field.  Consequently, over a field base, `Hom(A, V) = 0` and (given the
representability boundary) Messing's universal vector extension are unconditional.

## Main declarations

* `AlgebraicGeometry.Scheme.isIso_appTop_of_section_of_isField` — a section plus
  `Γ(X, O_X)` a field forces `Γ(Z, O_Z) ≅ Γ(X, O_X)`.
* `AlgebraicGeometry.Scheme.isIso_appTop_of_universallyClosed_of_section` —
  `Γ(A, O_A) = K` for an integral scheme universally closed over `Spec K` with a
  `K`-rational point.
* `VasiuICM.CommGroupSchemeOver.isIso_appTop_of_universallyClosed` — the same for
  a group scheme, where the `K`-point is the identity section.
* `Va3.Dieudonne.Messing.properConstancyIntoVectorGroups_of_universallyClosed` —
  the constancy statement over a field base, with **no** geometric input beyond
  integrality and properness of `A`.
* `Va3.Dieudonne.Messing.abelianToLocallyFreeVectorGroupHomZero_of_universallyClosed`,
  `Va3.Dieudonne.Messing.isUniversal_of_extVecRepresentationLocallyFree_of_universallyClosed`,
  `Va3.Dieudonne.Messing.messingUniversalVectorExtensionExists_of_representability_over_field`
  — the payoffs.
* `Va3.Dieudonne.Messing.structureSheafConstancy_of_universallyClosed` — over a
  field base the general-base formulation `f_*O_A = O_S` of round 6I is a
  theorem too.
* `VasiuICM.AbelianSchemeCore.structureSheafConstancy_over_field`,
  `VasiuICM.AbelianSchemeCore.properConstancyIntoVectorGroups_over_field` —
  `f_*O_A = O_S` and its constancy consequence for the project's actual
  abelian-scheme carrier over a field base.
* `Va3.Dieudonne.Messing.properConstancyIntoVectorGroups_trivial_over_field` —
  non-vacuity: the hypotheses are satisfied by the trivial group scheme.

No `sorry`, no new axiom.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry VasiuICM MonoidalCategory
  CartesianMonoidalCategory
open scoped MonObj

noncomputable section

/-! ## 0. An integral normal-domain descent lemma -/

/-- An integral ring extension contained in the fraction field of an
integrally closed domain is the domain itself.

The square says that `B` embeds in a ring `C` which is identified with
`FractionRing R`, compatibly with `R`.  Integrality then puts every element of
`B` back in the image of `R`.  This is the algebraic core of the
normal-domain global-sections theorem below. -/
theorem RingHom.bijective_of_isIntegral_of_fraction_square
    {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
    [IsDomain R] [IsIntegrallyClosed R]
    (f : R →+* B) (q : B →+* C) (g : FractionRing R →+* C)
    (hf : f.IsIntegral) (hq : Function.Injective q)
    (hg : Function.Bijective g)
    (hsquare : q.comp f = g.comp (algebraMap R (FractionRing R))) :
    Function.Bijective f := by
  have hinj : Function.Injective f := by
    intro x y hxy
    apply IsFractionRing.injective R (FractionRing R)
    apply hg.1
    calc
      g (algebraMap R (FractionRing R) x) = q (f x) :=
        (congrArg (fun h : R →+* C ↦ h x) hsquare).symm
      _ = q (f y) := congrArg q hxy
      _ = g (algebraMap R (FractionRing R) y) :=
        congrArg (fun h : R →+* C ↦ h y) hsquare
  refine ⟨hinj, fun b ↦ ?_⟩
  obtain ⟨k, hk⟩ := hg.2 (q b)
  letI : Algebra R B := f.toAlgebra
  letI : Algebra B C := q.toAlgebra
  letI : Algebra R C := (q.comp f).toAlgebra
  letI : Algebra (FractionRing R) C := g.toAlgebra
  haveI : IsScalarTower R B C := by
    apply IsScalarTower.of_algebraMap_eq'
    rfl
  haveI : IsScalarTower R (FractionRing R) C := by
    apply IsScalarTower.of_algebraMap_eq'
    change q.comp f = g.comp (algebraMap R (FractionRing R))
    exact hsquare
  have hkc : _root_.IsIntegral R k := by
    apply _root_.IsIntegral.tower_bot hg.1
    rw [show algebraMap (FractionRing R) C k = q b from hk]
    have hb : _root_.IsIntegral R b := hf b
    exact hb.algebraMap
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hkc
  refine ⟨r, hq ?_⟩
  rw [← RingHom.comp_apply, hsquare, RingHom.comp_apply, hr, hk]

/-! ## 1. The global-sections isomorphism -/

namespace AlgebraicGeometry
namespace Scheme

/-- **A section plus a field of global sections forces `Γ(Z, O_Z) ≅ Γ(X, O_X)`.**

Let `f : X ⟶ Z` admit a section `e : Z ⟶ X` and suppose `Γ(X, O_X)` is a field
while `Γ(Z, O_Z)` is nonzero.  Then `f.appTop : Γ(Z, O_Z) ⟶ Γ(X, O_X)` is an
isomorphism, with inverse `e.appTop`.

Indeed `f.appTop ≫ e.appTop = 𝟙` because `e ≫ f = 𝟙`, and `e.appTop` is
injective, being a ring homomorphism out of a field into a nonzero ring; an
injective map with a right inverse is a two-sided inverse.

This is the elementary mechanism behind `Γ(A, O_A) = K` for an abelian variety
`A` over `K` (Mumford, *Abelian Varieties*, §II.4): the identity section
provides `e`, and properness provides the field. -/
theorem isIso_appTop_of_section_of_isField {X Z : Scheme.{u}} (f : X ⟶ Z) (e : Z ⟶ X)
    (he : e ≫ f = 𝟙 Z) (hfield : IsField Γ(X, ⊤)) [Nontrivial Γ(Z, ⊤)] :
    IsIso f.appTop := by
  letI : Field Γ(X, ⊤) := hfield.toField
  have h1 : f.appTop ≫ e.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, he]; simp
  have hinj : Function.Injective e.appTop.hom := e.appTop.hom.injective
  have h2 : e.appTop ≫ f.appTop = 𝟙 _ := by
    ext x
    apply hinj
    have := congrArg (fun g => (CommRingCat.Hom.hom g) (e.appTop.hom x)) h1
    simpa using! this
  exact ⟨e.appTop, h1, h2⟩

/-- **`Γ(X, O_X) = K` for an integral scheme universally closed over `Spec K`
with a `K`-rational point.**

If `X` is an integral scheme, `f : X ⟶ Spec K` is universally closed (in
particular if it is proper) and `e` is a section of `f`, then `f.appTop` is an
isomorphism `Γ(Spec K, O) ≅ Γ(X, O_X)`.

The field structure on `Γ(X, O_X)` is Mathlib's
`AlgebraicGeometry.isField_of_universallyClosed`; the section then forces
bijectivity by `isIso_appTop_of_section_of_isField`.  For `X` an abelian variety
over `K` (proper, integral, with the identity section) this is the classical
statement `Γ(A, O_A) = K`. -/
theorem isIso_appTop_of_universallyClosed_of_section (K : Type u) [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of K)) (e : Spec (CommRingCat.of K) ⟶ X) (he : e ≫ f = 𝟙 _)
    [IsIntegral X] [UniversallyClosed f] : IsIso f.appTop := by
  haveI : Nontrivial Γ(Spec (CommRingCat.of K), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  exact isIso_appTop_of_section_of_isField f e he (isField_of_universallyClosed K f)

/-- **Normal-domain `H⁰` descent from the generic fibre.**

Let `R` be an integrally closed domain and let `f : X ⟶ Spec R` be flat and
universally closed.  If the generic fibre has no new global functions, then
neither does `X`:

`Gamma(X_K, O) = Frac(R)  ==>  Gamma(X, O) = R`.

Indeed the generic inclusion is scheme-theoretically dominant.  Its pullback
to `X` remains so because `f` is flat, hence restriction
`Gamma(X,O) → Gamma(X_K,O)` is injective.  Universal closedness makes
`R → Gamma(X,O)` integral.  Thus the preceding algebra lemma identifies
`Gamma(X,O)` with the only integral `R`-subalgebra of `Frac(R)`, namely `R`.
This is the precise relative `H⁰` argument needed for an abelian scheme over
the Target-M local normal domain; no proper-pushforward coherence theorem is
required. -/
theorem isIso_appTop_of_universallyClosed_of_flat_of_generic
    (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [UniversallyClosed f] [Flat f]
    (hgeneric : IsIso
      ((pullback.snd f
        (Spec.map (CommRingCat.ofHom
          (algebraMap R (FractionRing R))))).appTop)) :
    IsIso f.appTop := by
  let j : Spec (CommRingCat.of (FractionRing R)) ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))
  haveI : QuasiCompact j := by
    dsimp [j]
    infer_instance
  haveI : IsDominant j := by
    constructor
    change DenseRange
      (PrimeSpectrum.comap (algebraMap R (FractionRing R)))
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
    intro x hx
    have hx0 : x = 0 :=
      (IsFractionRing.injective R (FractionRing R)) (by simpa using! hx)
    simpa [hx0]
  haveI : IsSchemeTheoreticallyDominant j :=
    IsSchemeTheoreticallyDominant.of_isDominant j
  let q : pullback f j ⟶ X := pullback.fst f j
  let s : pullback f j ⟶ Spec (CommRingCat.of (FractionRing R)) :=
    pullback.snd f j
  haveI : IsSchemeTheoreticallyDominant q := by
    dsimp [q]
    infer_instance
  haveI : QuasiCompact q := by
    dsimp [q]
    infer_instance
  haveI : IsIso s.appTop := by
    simpa [s, j] using! hgeneric
  let fR : CommRingCat.of R ⟶ Γ(X, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appTop
  let qR : Γ(X, ⊤) ⟶ Γ(pullback f j, ⊤) := q.appTop
  let gR : CommRingCat.of (FractionRing R) ⟶ Γ(pullback f j, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (FractionRing R))).inv ≫ s.appTop
  have hqR : Function.Injective qR.hom := by
    simpa [qR, Scheme.Hom.appTop] using! q.app_injective ⊤
  have hgR : Function.Bijective gR.hom :=
    (ConcreteCategory.isIso_iff_bijective gR).1 inferInstance
  have hfR : fR.hom.IsIntegral := by
    have h₁ : ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).IsIntegral :=
      RingHom.isIntegral_of_surjective _
        ((ConcreteCategory.isIso_iff_bijective
          (Scheme.ΓSpecIso (CommRingCat.of R)).inv).1 inferInstance).2
    have h₂ : f.appTop.hom.IsIntegral :=
      isIntegral_appTop_of_universallyClosed f
    exact RingHom.IsIntegral.trans _ _ h₁ h₂
  have hsquare : qR.hom.comp fR.hom =
      gR.hom.comp (algebraMap R (FractionRing R)) := by
    have hsquareCat : fR ≫ qR =
        CommRingCat.ofHom (algebraMap R (FractionRing R)) ≫ gR := by
      calc
        fR ≫ qR =
            (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
              (f.appTop ≫ q.appTop) := by simp [fR, qR]
        _ = (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
              (q ≫ f).appTop := by rw [Scheme.Hom.comp_appTop]
        _ = (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
              (s ≫ j).appTop := by rw [pullback.condition]
        _ = (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
              (j.appTop ≫ s.appTop) := by rw [Scheme.Hom.comp_appTop]
        _ = ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ j.appTop) ≫
              s.appTop := by simp
        _ = (CommRingCat.ofHom (algebraMap R (FractionRing R)) ≫
              (Scheme.ΓSpecIso (CommRingCat.of (FractionRing R))).inv) ≫
              s.appTop := by rw [Scheme.ΓSpecIso_inv_naturality]
        _ = CommRingCat.ofHom (algebraMap R (FractionRing R)) ≫ gR := by
              simp [gR]
    apply RingHom.ext
    intro x
    exact congrArg
      (fun h : CommRingCat.of R ⟶ Γ(pullback f j, ⊤) ↦ h.hom x)
      hsquareCat
  have hbij : Function.Bijective fR.hom :=
    RingHom.bijective_of_isIntegral_of_fraction_square
      fR.hom qR.hom gR.hom hfR hqR hgR hsquare
  haveI : IsIso fR := (ConcreteCategory.isIso_iff_bijective fR).2 hbij
  exact IsIso.of_isIso_comp_left
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv f.appTop

end Scheme
end AlgebraicGeometry

/-! ## 2. Group schemes: the identity section is the required rational point -/

namespace VasiuICM
namespace CommGroupSchemeOver

/-- **`Γ(A, O_A) = K` for an integral, universally closed group scheme over a
field.**

A group scheme carries its identity section `A.one : Spec K ⟶ A`, which is
exactly the `K`-rational point required by
`AlgebraicGeometry.Scheme.isIso_appTop_of_universallyClosed_of_section`.  Hence
for an integral group scheme `A` over `Spec K` whose structure morphism is
universally closed (e.g. proper: an abelian variety) the structure morphism
induces an isomorphism on global sections. -/
theorem isIso_appTop_of_universallyClosed {K : Type u} [Field K]
    (A : CommGroupSchemeOver (Spec (CommRingCat.of K))) [IsIntegral A.carrier]
    [UniversallyClosed A.hom] : IsIso (A.hom.appTop) :=
  Scheme.isIso_appTop_of_universallyClosed_of_section K A.hom A.one A.one_hom

end CommGroupSchemeOver
end VasiuICM

/-! ## 3. Constancy into vector groups over a field base -/

namespace Va3
namespace Dieudonne
namespace Messing

variable {K : Type u} [Field K]

/-- **Constancy of morphisms into vector groups over a field base** (round 6I,
field slice — the classical input is here a theorem).

For an integral commutative group scheme `A` over `Spec K` whose structure
morphism is universally closed — in particular for an abelian variety over `K` —
every morphism of `K`-schemes from `A` into a finite locally free vector group
factors through the base.

This discharges `ProperConstancyIntoVectorGroups A`, the group-free geometric
input isolated in `RequestProject/Crystalline/AbelianHomVectorGroupZero.lean`,
without assuming `f_*O_A = O_S`: over a field base that statement is proved from
properness and the identity section. -/
theorem properConstancyIntoVectorGroups_of_universallyClosed
    (A : CommGroupSchemeOver (Spec (CommRingCat.of K))) [IsIntegral A.carrier]
    [UniversallyClosed A.hom] : ProperConstancyIntoVectorGroups A :=
  properConstancyIntoVectorGroups_of_isIso_appTop A.isIso_appTop_of_universallyClosed

/-- **`Hom(A, V) = 0` over a field base** (round 6I, field slice).

The Mazur–Messing rigidity input — every homomorphism of group schemes from `A`
into a finite locally free vector group is zero — for an integral, universally
closed commutative group scheme over a field.  No hypothesis beyond integrality
and properness of `A` is used. -/
theorem abelianToLocallyFreeVectorGroupHomZero_of_universallyClosed
    (A : CommGroupSchemeOver (Spec (CommRingCat.of K))) [IsIntegral A.carrier]
    [UniversallyClosed A.hom] : AbelianToLocallyFreeVectorGroupHomZero A :=
  abelianToLocallyFreeVectorGroupHomZero_of_constancy
    (properConstancyIntoVectorGroups_of_universallyClosed A)

/-- **Messing's universal property from representability alone, over a field
base** (round 6I, field slice): the round-6F forward theorem with its classical
geometric input now discharged by properness. -/
theorem isUniversal_of_extVecRepresentationLocallyFree_of_universallyClosed
    {A : CommGroupSchemeOver (Spec (CommRingCat.of K))} [IsIntegral A.carrier]
    [UniversallyClosed A.hom] {V : LocallyFreeVectorGroup (Spec (CommRingCat.of K))}
    (H : VectorExtensionPushoutRepresentabilityLocallyFree A)
    {U : VectorExtensionByGroup A V} (hrep : ExtVecRepresentationLocallyFree H U) :
    IsUniversalMessingVectorExtension U.toMessingVectorExtension :=
  isUniversal_of_extVecRepresentationLocallyFree_of_constancy H hrep
    (properConstancyIntoVectorGroups_of_universallyClosed A)

/-- **Existence of Messing's universal vector extension over a field base**
(round 6I, field slice): for an integral, universally closed commutative group
scheme over a field, the corrected representability boundary alone yields the
universal vector extension. -/
theorem messingUniversalVectorExtensionExists_of_representability_over_field
    (A : CommGroupSchemeOver (Spec (CommRingCat.of K))) [IsIntegral A.carrier]
    [UniversallyClosed A.hom] (h : MazurMessingRepresentabilityTheoremLocallyFree' A) :
    MessingUniversalVectorExtensionExistsStatement A :=
  messingUniversalVectorExtensionExists_of_representability_of_constancy h
    (properConstancyIntoVectorGroups_of_universallyClosed A)

/-- **`f_*O_A = O_S` over a field base** (round 6M).

Over `Spec K` the round-6I general-base hypothesis `StructureSheafConstancy A`
— the statement that `Γ(U, O_S) → Γ(f⁻¹(U), O_A)` is an isomorphism for every
affine open `U` — is itself a theorem for an integral group scheme with
universally closed structure morphism.  Indeed `Spec K` has exactly one point,
so its only opens are `⊥` and `⊤`: over `⊤` the assertion is the global-sections
isomorphism proved above, and over `⊥` both sides are the zero ring.

This records that the two formulations of the geometric input used in round 6I
are both discharged over a field base. -/
theorem structureSheafConstancy_of_universallyClosed
    (A : CommGroupSchemeOver (Spec (CommRingCat.of K))) [IsIntegral A.carrier]
    [UniversallyClosed A.hom] : StructureSheafConstancy A := by
  intro U _
  rcases (show U = ⊥ ∨ U = ⊤ by
      rcases eq_or_ne U.carrier ∅ with h | h
      · exact Or.inl (TopologicalSpace.Opens.ext (by simpa using! h))
      · right
        obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr h
        refine TopologicalSpace.Opens.ext ?_
        refine Set.eq_univ_of_forall fun x => ?_
        have : x = y := Subsingleton.elim _ _
        subst this
        exact hy) with rfl | rfl
  · haveI : Subsingleton Γ(A.carrier, A.hom ⁻¹ᵁ (⊥ : (Spec (CommRingCat.of K)).Opens)) := by
      rw [show A.hom ⁻¹ᵁ (⊥ : (Spec (CommRingCat.of K)).Opens) = ⊥ by simp]
      infer_instance
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun a b _ => ?_, fun y => ⟨0, ?_⟩⟩
    · exact Subsingleton.elim a b
    · exact Subsingleton.elim _ _
  · simpa [Scheme.Hom.appLE, Scheme.Hom.appTop] using!
      A.isIso_appTop_of_universallyClosed

/-! ### Non-vacuity -/

/-- **Non-vacuity of the hypotheses**: the trivial group scheme over `Spec K` is
integral with universally closed (indeed identity) structure morphism, so it
satisfies the hypotheses of
`properConstancyIntoVectorGroups_of_universallyClosed`, whose conclusion it
therefore enjoys.

(Of course the trivial group scheme is not an abelian variety; this only records
that the hypotheses are consistent, so the theorems above are not vacuous.) -/
theorem properConstancyIntoVectorGroups_trivial_over_field (K : Type u) [Field K] :
    ProperConstancyIntoVectorGroups
      (CommGroupSchemeOver.trivial (Spec (CommRingCat.of K))) := by
  haveI : IsIntegral (CommGroupSchemeOver.trivial (Spec (CommRingCat.of K))).carrier := by
    dsimp [CommGroupSchemeOver.trivial]
    infer_instance
  haveI : UniversallyClosed (CommGroupSchemeOver.trivial (Spec (CommRingCat.of K))).hom := by
    rw [CommGroupSchemeOver.trivial_hom]
    exact MorphismProperty.of_isIso _ _
  exact properConstancyIntoVectorGroups_of_universallyClosed _

end Messing
end Dieudonne
end Va3

/-! ## 4. The abelian-scheme carrier over a field base -/

namespace VasiuICM
namespace AbelianSchemeCore

variable {K : Type u} [Field K]

/-- **The total space of an abelian scheme over a field is reduced** (round
M-CRYS 6R).

This is a consequence of the *actual* field `smooth_hom` of
`VasiuICM.AbelianSchemeCore`, through
`VasiuICM.SmoothReduced.isReduced_of_smooth_over_field`.  It is *not* a
caller-supplied hypothesis.

**Hostile note.**  Reducedness alone does not give irreducibility, and no step of
this file pretends otherwise; see the module docstring of
`RequestProject/Verified/ConnectedReducedGlobalSectionsField.lean`. -/
instance isReduced_carrier (A : AbelianSchemeCore (Spec (CommRingCat.of K))) :
    IsReduced A.carrier :=
  VasiuICM.SmoothReduced.isReduced_of_smooth_over_field A.hom

/-- **The total space of an abelian scheme over a field is connected** (round
M-CRYS 6R).

This is a consequence of the *actual* field `connected_fibres` of
`VasiuICM.AbelianSchemeCore`: over a field base the geometric fibre computed with
an algebraic closure surjects onto the total space. -/
instance connectedSpace_carrier (A : AbelianSchemeCore (Spec (CommRingCat.of K))) :
    ConnectedSpace A.carrier :=
  FieldGlobalSections.connectedSpace_of_connected_geometric_fibre A.hom A.connected_fibres

/-- **`Γ(A, O_A) = K` for an actual abelian scheme over a field, unconditionally**
(round M-CRYS 6R).

No integrality hypothesis is supplied by the caller: properness gives universal
closedness (hence integrality of the ring map `K → Γ(A, O_A)` by
`AlgebraicGeometry.isIntegral_appTop_of_universallyClosed`), smoothness gives
reducedness of `A`, geometric connectedness of the fibres gives connectedness of
`A`, and the identity section `A.one` supplies the inverse. -/
theorem isIso_appTop (A : AbelianSchemeCore (Spec (CommRingCat.of K))) :
    IsIso (A.hom.appTop) := by
  haveI : Nontrivial Γ(Spec (CommRingCat.of K), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  haveI : UniversallyClosed A.hom := inferInstance
  exact AlgebraicGeometry.Scheme.isIso_appTop_of_section_of_isField A.hom A.one A.one_hom
    (FieldGlobalSections.isField_globalSections_of_universallyClosed A.hom)

/-- **`Gamma(A,O_A) = R` for an abelian scheme over a normal domain.**

For an integrally closed domain `R`, the generic fibre of an actual abelian
scheme has global sections `Frac(R)` by `isIso_appTop`.  The structure morphism
is flat and proper, so normal-domain `H⁰` descent applies.  In particular this
proves the theorem over the localization of a reflex number field used by the
Target-M Hodge carrier. -/
theorem isIso_appTop_over_integrallyClosedDomain
    {R : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    (A : AbelianSchemeCore (Spec (CommRingCat.of R))) :
    IsIso A.hom.appTop := by
  apply AlgebraicGeometry.Scheme.isIso_appTop_of_universallyClosed_of_flat_of_generic
    R A.hom
  let j : Spec (CommRingCat.of (FractionRing R)) ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))
  change IsIso ((A.baseChange j).hom.appTop)
  exact isIso_appTop (A.baseChange j)

/-- **`f_* O_A = O_{Spec K}` for an actual abelian scheme over a field.**

This is the affine-open form consumed by the general-base Messing theory.  An
affine open of `Spec K` is either empty or the whole space.  On the whole space
the assertion is `A.isIso_appTop`; on the empty open both section rings are the
zero ring.  Thus smoothness, properness and geometric connectedness of the
actual `AbelianSchemeCore` discharge `StructureSheafConstancy` without an
integrality or rigidity premise from the caller. -/
theorem structureSheafConstancy_over_field
    (A : AbelianSchemeCore (Spec (CommRingCat.of K))) :
    Va3.Dieudonne.Messing.StructureSheafConstancy A.toCommGroupSchemeOver := by
  intro U _
  rcases (show U = ⊥ ∨ U = ⊤ by
      rcases eq_or_ne U.carrier ∅ with h | h
      · exact Or.inl (TopologicalSpace.Opens.ext (by simpa using! h))
      · right
        obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr h
        refine TopologicalSpace.Opens.ext ?_
        refine Set.eq_univ_of_forall fun x => ?_
        have : x = y := Subsingleton.elim _ _
        subst this
        exact hy) with rfl | rfl
  · haveI : Subsingleton
        Γ(A.carrier, A.hom ⁻¹ᵁ (⊥ : (Spec (CommRingCat.of K)).Opens)) := by
      rw [show A.hom ⁻¹ᵁ (⊥ : (Spec (CommRingCat.of K)).Opens) = ⊥ by simp]
      infer_instance
    refine (ConcreteCategory.isIso_iff_bijective _).2
      ⟨fun a b _ => Subsingleton.elim a b, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  · simpa [Scheme.Hom.appLE, Scheme.Hom.appTop] using! A.isIso_appTop

/-- **Constancy into vector groups for the project's abelian-scheme carrier over
a field** (round M-CRYS 6R: unconditional).

An `AbelianSchemeCore (Spec K)` has, by definition, a smooth and proper structure
morphism with geometrically connected fibres.  Every morphism of `K`-schemes from
`A` into a finite locally free vector group factors through the base — the
Mazur–Messing input `Hom(A, V) = 0`.

The hypothesis `[IsIntegral A.carrier]` that this statement carried in round 6M
has been **removed**: it is replaced by the combination "reduced (from
smoothness) + connected (from geometric connectedness of the fibres)", which is
derived from the actual fields of `AbelianSchemeCore`. -/
theorem properConstancyIntoVectorGroups_over_field
    (A : AbelianSchemeCore (Spec (CommRingCat.of K))) :
    Va3.Dieudonne.Messing.ProperConstancyIntoVectorGroups A.toCommGroupSchemeOver :=
  Va3.Dieudonne.Messing.properConstancyIntoVectorGroups_of_isIso_appTop A.isIso_appTop

/-- **`Hom(A, V) = 0` for the project's abelian-scheme carrier over a field**
(round M-CRYS 6R: unconditional): every homomorphism of group schemes from an
abelian scheme over `Spec K` into a finite locally free vector group is zero, with
no integrality hypothesis supplied by the caller. -/
theorem abelianToLocallyFreeVectorGroupHomZero_over_field
    (A : AbelianSchemeCore (Spec (CommRingCat.of K))) :
    Va3.Dieudonne.Messing.AbelianToLocallyFreeVectorGroupHomZero A.toCommGroupSchemeOver :=
  Va3.Dieudonne.Messing.abelianToLocallyFreeVectorGroupHomZero_of_constancy
    (properConstancyIntoVectorGroups_over_field A)

end AbelianSchemeCore
end VasiuICM

/-! ## 5. The universal vector extension of an abelian scheme over a field -/

namespace Va3
namespace Dieudonne
namespace Messing

/-- **Existence of the universal vector extension of an abelian scheme over a
field, from the `H¹` datum alone.**

`abelianSchemeUniversalVectorExtensionExists_of_h1ProjectiveModule` derives
Messing's universal vector extension `E(A)` from the relative-`H¹`
representability datum together with the classical rigidity input
`Hom(A, V) = 0`.  Over a field base the latter is a theorem
(`VasiuICM.AbelianSchemeCore.abelianToLocallyFreeVectorGroupHomZero_over_field`),
so for an abelian scheme over `Spec K` the `H¹` datum alone suffices: after round
M-CRYS 6R neither `ContractedProductQuotients` nor `IsIntegral A.carrier` is a
caller-facing hypothesis any more.

This is the Mazur–Messing existence statement (LNM 370, Ch. I §§1–2) with its
rigidity hypothesis discharged. -/
theorem abelianSchemeUniversalVectorExtensionExists_of_h1ProjectiveModule_over_field
    {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (CommRingCat.of K)))
    (D : RelativeH1ProjectiveModuleDatum A.toCommGroupSchemeOver) :
    AbelianSchemeUniversalVectorExtensionExists A :=
  abelianSchemeUniversalVectorExtensionExists_of_h1ProjectiveModule A D
    (VasiuICM.AbelianSchemeCore.abelianToLocallyFreeVectorGroupHomZero_over_field A)

end Messing
end Dieudonne
end Va3

end
