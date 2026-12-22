import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.EpiMono

/-!
# Generic fibres as base changes, and the comparison of two quotients

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.2.3 1): the generic fibre `𝓜_L` of an integral
  model is the actual base change `𝓜 ×_{Spec O} Spec L`.
* `Va3_src/Va3_2003.tex`, §3.2.7 2) and §3.4.5: the adjoint replacement is a
  quotient of the Hodge cover by a finite group; two objects which coequalize
  the same finite action and have the corresponding universal properties are
  canonically isomorphic.

## What is proved here

One entirely general principle, used to identify the abstract descended
compact-level quotient with the concrete adjoint object.

* `QuotientComparison.IsQuotientBy` — the universal property of the quotient by
  a single endomorphism, with its behaviour under isomorphisms.
* `QuotientComparison.isIso_of_quotient_of_epi` — the uniqueness principle: if
  `q : X ⟶ A` has the universal property of the quotient by an endomorphism
  `τ` (every `τ`-invariant morphism factors uniquely through it), if
  `π : X ⟶ B` is `τ`-invariant and an epimorphism, and if `g : B ⟶ A`
  satisfies `π ≫ g = q`, then `g` is an isomorphism: the two comparison maps
  produced by the two universal properties are mutually inverse.
-/

noncomputable section

namespace VasiuICM

open CategoryTheory

namespace QuotientComparison

open CategoryTheory

universe u

variable {C : Type*} [Category C]

/-- **The universal property of the quotient by a single endomorphism.**

`IsQuotientBy tau q` says that every morphism out of the source which
coequalizes `tau` factors uniquely through `q`.  In the application `tau` is
the order-two deck involution of [Va3, §3.2.7 2)] and `q` is the
cover-to-adjoint morphism. -/
def IsQuotientBy {X A : C} (tau : X ⟶ X) (q : X ⟶ A) : Prop :=
  ∀ (Z : C) (h : X ⟶ Z), tau ≫ h = h → ∃! k : A ⟶ Z, q ≫ k = h

namespace IsQuotientBy

/-- **Postcomposition with an isomorphism preserves the quotient property.** -/
theorem comp_iso {X A A' : C} {tau : X ⟶ X} {q : X ⟶ A} (hq : IsQuotientBy tau q)
    (i : A ≅ A') : IsQuotientBy tau (q ≫ i.hom) := by
  intro Z h hh
  obtain ⟨k, hk, huniq⟩ := hq Z h hh
  refine ⟨i.inv ≫ k, ?_, ?_⟩
  · show (q ≫ i.hom) ≫ i.inv ≫ k = h
    rw [Category.assoc, Iso.hom_inv_id_assoc, hk]
  · intro l hl
    have hcomp : q ≫ (i.hom ≫ l) = h := by
      rw [← Category.assoc]
      exact hl
    rw [← huniq _ hcomp, Iso.inv_hom_id_assoc]

/-- **Precomposition with an isomorphism preserves the quotient property**, the
involution being conjugated accordingly. -/
theorem iso_comp {X X' A : C} {tau : X ⟶ X} {q : X ⟶ A} (hq : IsQuotientBy tau q)
    (i : X' ≅ X) : IsQuotientBy (i.hom ≫ tau ≫ i.inv) (i.hom ≫ q) := by
  intro Z h hh
  have hinv : tau ≫ (i.inv ≫ h) = i.inv ≫ h := by
    have := congrArg (fun z => i.inv ≫ z) hh
    simpa [Category.assoc] using! this
  obtain ⟨k, hk, huniq⟩ := hq Z (i.inv ≫ h) hinv
  refine ⟨k, ?_, ?_⟩
  · show (i.hom ≫ q) ≫ k = h
    rw [Category.assoc, hk, Iso.hom_inv_id_assoc]
  · intro l hl
    refine huniq _ ?_
    show q ≫ l = i.inv ≫ h
    rw [← hl]
    simp

/-- **The quotient property transported along an equality of morphisms.** -/
theorem congr_hom {X A : C} {tau : X ⟶ X} {q q' : X ⟶ A} (hq : IsQuotientBy tau q)
    (h : q = q') : IsQuotientBy tau q' := h ▸ hq

end IsQuotientBy

/-- **Two quotients of the same invariant datum agree.**

Let `τ : X ⟶ X` be an endomorphism (in the application: the order-two deck
involution), let `q : X ⟶ A` have the universal property of the quotient of
`X` by `τ` — every `τ`-invariant morphism out of `X` factors uniquely through
`q` — and let `π : X ⟶ B` be a `τ`-invariant epimorphism.  Then any
`g : B ⟶ A` with `π ≫ g = q` is an isomorphism.

This is the categorical form of the comparison used for Va3 §3.2.7 2): the
abstract compact-level quotient and the concrete adjoint object both receive
the Hodge-cover component, both coequalize the deck involution, and the two
comparison morphisms are mutually inverse by the two universal properties. -/
theorem isIso_of_quotient_of_epi {X A B : C} {tau : X ⟶ X} {q : X ⟶ A} {pi : X ⟶ B}
    (huniv : IsQuotientBy tau q)
    (hinv : tau ≫ pi = pi) [Epi pi] {g : B ⟶ A} (hg : pi ≫ g = q) : IsIso g := by
  obtain ⟨alpha, halpha, huniqalpha⟩ := huniv B pi hinv
  have hqinv : tau ≫ q = q := by rw [← hg, ← Category.assoc, hinv]
  have halphag : alpha ≫ g = 𝟙 A := by
    obtain ⟨_, _, huniq⟩ := huniv A q hqinv
    have h1 : q ≫ (alpha ≫ g) = q := by rw [← Category.assoc, halpha, hg]
    have h2 : q ≫ 𝟙 A = q := Category.comp_id q
    rw [huniq _ h1, huniq _ h2]
  have hgalpha : g ≫ alpha = 𝟙 B := by
    refine (cancel_epi pi).mp ?_
    rw [← Category.assoc, hg, halpha, Category.comp_id]
  exact ⟨alpha, hgalpha, halphag⟩

end QuotientComparison

end VasiuICM
