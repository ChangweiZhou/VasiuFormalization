import RequestProject.Crystalline.VectorExtensionDifferenceDescent
import RequestProject.Crystalline.VectorExtensionContractedProductDescent
import RequestProject.Crystalline.AbelianVectorExtensionRepresentability

/-!
# From a natural classification of vector extensions to an actual representing extension

Informal source references.

* B. Mazur and W. Messing, *Universal extensions and one dimensional
  crystalline cohomology*, LNM 370, Ch. I §§1–2: the classifying functor
  `V ↦ Ext(A, V)` of extensions of a commutative group scheme `A/S` by vector
  groups, and the fact that for an abelian scheme `f : A → S` it is
  *represented* by the vector group attached to the finite locally free module
  `(R¹f_*O_A)^∨`.  The universal extension is the extension classified by the
  identity map of the representing object.
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264,
  Ch. IV §1: the universal vector extension `0 → V(K) → E(A) → A → 0`.
* Vasiu, `Va3_src/Va3_2003.tex`, §5.2.2.

## What this file adds (round M-CRYS 6G, §8)

The classical statement produced by coherent cohomology is a *natural family of
bijections*

```text
Θ_V : Hom(K, V) ≃ Ext(A, V),   natural in the locally free vector group V,
```

with `K` the vector group of `(R¹f_*O_A)^∨`.  A natural family of bijections is
**not** by itself an extension: the brief of round M-CRYS 6G insists that the
output must be an *actual* `VectorExtensionByGroup A K`, not merely the
existence of a class.

This file performs exactly that step, and nothing else:

1. `ExtVecNaturalRepresentationLF` — the narrow interface: a natural family of
   bijections `Hom(K, −) ≃ ExtVecClassLF A (−)` for the project's **actual**
   classifier `ExtVecClassLF` (the quotient of actual Messing vector extensions
   by actual isomorphism of extensions).  No abstract `ExtensionClass` type is
   introduced.
2. `ExtVecNaturalRepresentationLF.universalExtension` — the actual extension
   representing the identity class `Θ_K(id_K)`, obtained from the actual
   quotient by choosing an actual representative.
3. `ExtVecNaturalRepresentationLF.classify_eq` (Yoneda) — the classifying map of
   that actual extension *is* the given family `Θ`, and consequently
   `ExtVecRepresentationLocallyFree H U` holds
   (`extVecRepresentationLocallyFree_universalExtension`).
4. The consequences: the round-6F boundary
   `MazurMessingRepresentabilityTheoremLocallyFree'`, and — with the round-6E
   contracted-product input and the round-6F input `Hom(A, V) = 0` — the
   source-facing abelian statement
   `AbelianSchemeUniversalVectorExtensionExists`.

Nothing here assumes `LocallyFreeVectorGroupsAreFree`, a dual abelian scheme, a
`Hom`-into-Witt candidate, an arbitrary extension-class type, or a
universal-extension hypothesis.  The coherent-cohomology input itself (existence
and finite local freeness of `R¹f_*O_A`, and the classification
`Ext(A, V(N)) ≃ Hom((R¹f_*O_A)^∨, N)`) is *not* proved here; it is audited in
`ABELIAN_VECTOR_EXTENSION_H1_SOURCE_AUDIT.md` and enters only through the
interface of §1.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry VasiuICM
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne
namespace Messing

variable {S : Scheme.{u}} {A : CommGroupSchemeOver S}

/-! ## 1. The narrow classification interface

The datum below is the *exact* shape of the classical output of coherent
cohomology, expressed in the project's actual classifier: for every finite
locally free vector group `V` over `S` a bijection between the linear maps
`K → V` and the actual isomorphism classes of actual Messing vector extensions
of `A` by `V`, compatible with pushout along linear maps.

Naturality is stated in the covariant variable only, which is the only
functoriality the classification has: `ExtVecClassLF A (−)` is covariant through
`extVecMapLF` (pushout), and `Hom(K, −)` is covariant through composition. -/

/-- **A natural representation of the classifying functor `V ↦ Ext(A, V)` by the
locally free vector group `K`** (Mazur–Messing I §2: for `A/S` an abelian scheme
the functor of vector extensions is represented by `V((R¹f_*O_A)^∨)`).

The datum is a family of bijections `Θ_V : Hom(K, V) ≃ Ext(A, V)`, natural in
`V` with respect to composition on the left-hand side and pushout on the
right-hand side.  It refers only to the actual classifier `ExtVecClassLF`, i.e.
to actual Messing vector extensions modulo actual isomorphism of extensions. -/
structure ExtVecNaturalRepresentationLF (A : CommGroupSchemeOver S)
    (H : VectorExtensionPushoutRepresentabilityLocallyFree A)
    (K : LocallyFreeVectorGroup S) where
  /-- The classifying bijection at the locally free vector group `V`. -/
  classify : ∀ V : LocallyFreeVectorGroup S,
    LocallyFreeVectorGroupHom K V ≃ ExtVecClassLF A V
  /-- Naturality: the classification intertwines composition of linear maps with
  the pushout action on extension classes. -/
  natural : ∀ (V L : LocallyFreeVectorGroup S) (φ : LocallyFreeVectorGroupHom K V)
    (ψ : LocallyFreeVectorGroupHom V L),
    classify L (φ.comp ψ) = extVecMapLF H ψ (classify V φ)

namespace ExtVecNaturalRepresentationLF

variable {H : VectorExtensionPushoutRepresentabilityLocallyFree A}
  {K : LocallyFreeVectorGroup S} (Θ : ExtVecNaturalRepresentationLF A H K)

/-- **The universal class** (Mazur–Messing I §2): the class of extensions of `A`
by `K` corresponding to the identity linear map `id_K` under the representing
bijection. -/
def universalClass : ExtVecClassLF A K := Θ.classify K K.idHom

/-- **The actual universal extension** (round M-CRYS 6G §8): an actual
`VectorExtensionByGroup A K`, i.e. an actual Messing vector extension of `A`
together with an actual identification of its kernel with `K`, representing the
universal class.

This is the point at which the classification stops being a statement about
classes and becomes an actual extension: `ExtVecClassLF` is an actual quotient
of the actual groupoid of extensions, so a class has actual representatives. -/
def universalExtension : VectorExtensionByGroup A K := Θ.universalClass.out

/-- The chosen representative really represents the universal class. -/
@[simp] theorem extClassLF_universalExtension :
    extClassLF Θ.universalExtension = Θ.universalClass :=
  Quotient.out_eq _

/-- **Yoneda for the classifying functor** (proved): the classification `Θ` is
computed by pushing the actual universal extension forward.  This is the precise
form of "the universal extension classifies every extension": for every locally
free vector group `V` and every linear map `φ : K → V`, the class `Θ_V(φ)` is
the pushout class `φ_*[U]`. -/
theorem classify_eq (V : LocallyFreeVectorGroup S) (φ : LocallyFreeVectorGroupHom K V) :
    Θ.classify V φ = extVecMapLF H φ (extClassLF Θ.universalExtension) := by
  have h := Θ.natural K V K.idHom φ
  rw [GroupSchemeHomOver.id_comp] at h
  rw [h, extClassLF_universalExtension, universalClass]

/-- **The actual universal extension represents the classifying functor**
(proved), in the sense of round M-CRYS 6D/6F: pushing `U` forward along linear
maps `K → V` is a bijection onto `Ext(A, V)`, for every finite locally free
vector group `V`. -/
theorem extVecRepresentationLocallyFree_universalExtension :
    ExtVecRepresentationLocallyFree H Θ.universalExtension := by
  intro V
  have : (fun φ : LocallyFreeVectorGroupHom K V =>
      extVecMapLF H φ (extClassLF Θ.universalExtension)) = Θ.classify V := by
    funext φ
    exact (Θ.classify_eq V φ).symm
  rw [this]
  exact (Θ.classify V).bijective

/-- **The classification is exactly the one carried by the actual extension**
(proved): the representing bijection of the interface agrees, as a function,
with the classifying map of `U`. -/
theorem classify_eq_extVecMapLF (V : LocallyFreeVectorGroup S) :
    ⇑(Θ.classify V) = fun φ : LocallyFreeVectorGroupHom K V =>
      extVecMapLF H φ (extClassLF Θ.universalExtension) :=
  funext (Θ.classify_eq V)

end ExtVecNaturalRepresentationLF

/-- **Converse** (proved): an actual representing extension gives back a natural
classification.  So the interface of §1 is not stronger than the notion of
representability already used in rounds 6D–6F; it is the same statement in
"functor of points" form. -/
def ExtVecNaturalRepresentationLF.ofRepresentation
    (H : VectorExtensionPushoutRepresentabilityLocallyFree A)
    {K : LocallyFreeVectorGroup S} {U : VectorExtensionByGroup A K}
    (hU : ExtVecRepresentationLocallyFree H U) :
    ExtVecNaturalRepresentationLF A H K where
  classify V := Equiv.ofBijective _ (hU V)
  natural V L φ ψ := by
    show extVecMapLF H (φ.comp ψ) (extClassLF U)
      = extVecMapLF H ψ (extVecMapLF H φ (extClassLF U))
    rw [extVecMapLF_comp]

/-! ## 2. The relative-`H¹` datum and the corrected Mazur–Messing boundary

The datum below packages the classical coherent-cohomological output for one
group scheme `A/S`: a finite locally free vector group `K` — classically
`V((R¹f_*O_A)^∨)` — together with the natural classification of §1.  The
identity of `K` with the dual of `R¹f_*O_A`, and the identity of that dual with
`ω_{A^∨}`, are *not* part of this datum; see
`ABELIAN_VECTOR_EXTENSION_H1_SOURCE_AUDIT.md`. -/

/-- **The relative-`H¹` classification datum for `A`** (Mazur–Messing I §2).

It consists of the pushout structure of round 6E, an actual finite locally free
vector group `K` over the base, and the natural classification
`Hom(K, V) ≃ Ext(A, V)`. -/
structure RelativeH1ExtVecDatum (A : CommGroupSchemeOver S) where
  /-- Pushouts of vector extensions along linear maps exist (round 6E). -/
  pushouts : VectorExtensionPushoutRepresentabilityLocallyFree A
  /-- The representing finite locally free vector group. -/
  K : LocallyFreeVectorGroup S
  /-- The natural classification of vector extensions by `K`. -/
  representation : ExtVecNaturalRepresentationLF A pushouts K

namespace RelativeH1ExtVecDatum

/-- The actual universal extension attached to the datum. -/
def universalExtension (D : RelativeH1ExtVecDatum A) : VectorExtensionByGroup A D.K :=
  D.representation.universalExtension

/-- The actual universal extension of the datum represents the classifying
functor (proved). -/
theorem extVecRepresentationLocallyFree (D : RelativeH1ExtVecDatum A) :
    ExtVecRepresentationLocallyFree D.pushouts D.universalExtension :=
  D.representation.extVecRepresentationLocallyFree_universalExtension

/-- **The round-6F boundary is discharged by the datum** (proved): a natural
classification of vector extensions by a finite locally free vector group is
precisely the corrected Mazur–Messing representability theorem. -/
theorem mazurMessingRepresentabilityTheoremLocallyFree' (D : RelativeH1ExtVecDatum A) :
    MazurMessingRepresentabilityTheoremLocallyFree' A :=
  ⟨D.pushouts, D.K, D.universalExtension, D.extVecRepresentationLocallyFree⟩

/-- **Universality of the constructed extension** (proved, round 6G §9): given
the round-6F input `Hom(A, V) = 0`, the *actual* extension produced from the
universal class is a universal Messing vector extension.  No new uniqueness
argument is used: this is the round-6F theorem applied to the constructed
representing extension. -/
theorem isUniversal_universalExtension (D : RelativeH1ExtVecDatum A)
    (hAV : AbelianToLocallyFreeVectorGroupHomZero A) :
    IsUniversalMessingVectorExtension D.universalExtension.toMessingVectorExtension :=
  isUniversal_of_extVecRepresentationLocallyFree' D.pushouts
    D.extVecRepresentationLocallyFree hAV

/-- **Existence of a universal Messing vector extension** (proved) from the
datum and `Hom(A, V) = 0`. -/
theorem messingUniversalVectorExtensionExists (D : RelativeH1ExtVecDatum A)
    (hAV : AbelianToLocallyFreeVectorGroupHomZero A) :
    MessingUniversalVectorExtensionExistsStatement A :=
  ⟨D.universalExtension.toMessingVectorExtension, D.isUniversal_universalExtension hAV⟩

end RelativeH1ExtVecDatum

/-! ## 3. The abelian bridge

The final statement of the round: for an actual abelian scheme over an affine
base, the relative-`H¹` classification datum and the two remaining geometric
inputs of rounds 6E and 6F give the source-facing existence statement.  The
hypotheses mention no global-freeness bridge, no dual abelian scheme, no
`Hom`-into-Witt candidate, no `ω_{A^∨}` and no caller-selected extension-class
type. -/

variable {R : CommRingCat.{u}}

/-- **The abelian-scheme existence boundary, from the relative-`H¹`
classification** (proved, round M-CRYS 6G §10).

For an actual abelian scheme `A` over `Spec R`:

```text
relative H¹ classification datum   (K and Hom(K, −) ≃ Ext(A, −))
+ Hom(A, V) = 0 for locally free vector groups V
⟹ AbelianSchemeUniversalVectorExtensionExists A.
```

The universal extension produced is the actual extension representing the
universal class `Θ_K(id_K)`. -/
theorem abelianSchemeUniversalVectorExtensionExists_of_relativeH1Datum
    (A : AbelianSchemeCore (Spec R))
    (D : RelativeH1ExtVecDatum A.toCommGroupSchemeOver)
    (hAV : AbelianToLocallyFreeVectorGroupHomZero A.toCommGroupSchemeOver) :
    AbelianSchemeUniversalVectorExtensionExists A :=
  D.messingUniversalVectorExtensionExists hAV

/-- **The same statement with the round-6E input in place of the pushout
structure** (proved): the contracted-product quotients of round 6E supply the
pushouts, so the classification datum only has to provide `K` and the natural
bijections. -/
theorem abelianSchemeUniversalVectorExtensionExists_of_h1Classification
    (A : AbelianSchemeCore (Spec R))
    (hQ : ContractedProductQuotients A.toCommGroupSchemeOver)
    (K : LocallyFreeVectorGroup (Spec R))
    (Θ : ExtVecNaturalRepresentationLF A.toCommGroupSchemeOver
      (vectorExtensionPushoutRepresentabilityLocallyFree hQ) K)
    (hAV : AbelianToLocallyFreeVectorGroupHomZero A.toCommGroupSchemeOver) :
    AbelianSchemeUniversalVectorExtensionExists A :=
  abelianSchemeUniversalVectorExtensionExists_of_relativeH1Datum A
    ⟨vectorExtensionPushoutRepresentabilityLocallyFree hQ, K, Θ⟩ hAV

end Messing
end Dieudonne
end Va3

end
