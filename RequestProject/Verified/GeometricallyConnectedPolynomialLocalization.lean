import Mathlib

-- Mathlib v4.34: with the project-wide `respectTransparency := false`, instance search
-- here runs away; this file uses the Lean default.
set_option backward.isDefEq.respectTransparency true

/-!
# Geometric connectedness of a component presented as a localization of the affine line

Informal source references.

* `Vasiu_integral_models_streamlined.tex`, §8.1, proof of
  Proposition `prop:tame-going-up` (*Tame going-up criterion*): the argument
  needs that a connected component of the relevant fibre stays connected after
  every extension of the base field ("a connected component of a smooth special
  fibre over an algebraically closed field is irreducible").
* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: the clause *"each connected component of
  `Sh_{H₁}(G₁,X₁)_{E(G₂,X₂)} K₀` is geometrically connected over `K₀`"*, which is
  recorded in this repository as the field
  `VasiuICM.Va3GenericComponentComparison.coverComponentOverK0_geometricallyConnected`
  (`RequestProject/Conditional/CorrectedPreabelianTransferSourceData.lean`).

The concrete components of the standard modular fine level-three example are
constructed in this repository as *localizations of a polynomial ring away from
one nonzero polynomial* (see `CurveRing := Localization.Away denom` in
`RequestProject/Vasiu/StandardModularFineLevelThreeComponentCurve.lean`).  This
module proves, for such a presentation, exactly the geometric-connectedness
statement demanded above:

* `VasiuICM.geometrically_connectedSpace_Spec_of_forall_tensorProduct_isDomain` —
  the general criterion: if `A ⊗_K L` is a domain for every field extension
  `L/K`, then `Spec A → Spec K` is geometrically connected;
* `VasiuICM.isDomain_tensorProduct_of_isLocalizationAway_polynomial` — the base
  change `A ⊗_K L` of a localization `A = K[X]_f` (`f ≠ 0`) is a domain;
* `VasiuICM.geometrically_connectedSpace_Spec_polynomialLocalization` — hence
  `Spec (K[X]_f) → Spec K` is geometrically connected;
* `VasiuICM.geometrically_connectedSpace_Spec_affineLine` — the affine line
  itself is geometrically connected over `K`.

Nothing here is specific to the cyclotomic components: the statements are about
an arbitrary field `K` and an arbitrary nonzero `f ∈ K[X]`, so they apply to
either component of a split base, including the scalar-twisted one.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits Polynomial
open scoped TensorProduct

noncomputable section

namespace VasiuICM

/-- **Geometric connectedness from geometric integrality of the coordinate ring.**

Informal source: the geometric-connectedness clause used in the proof of
`prop:tame-going-up` (§8.1 of `Vasiu_integral_models_streamlined.tex`) and in
Va3 6.2.3.  Formally: if the base change `A ⊗_K L` of a `K`-algebra `A` is a
domain for every field extension `L/K`, then the structure morphism
`Spec A → Spec K` satisfies Mathlib's `geometrically ConnectedSpace`, i.e. the
fibre product with `Spec L` is a connected scheme for every field `L` over
`K`. -/
theorem geometrically_connectedSpace_Spec_of_forall_tensorProduct_isDomain
    (K A : Type u) [Field K] [CommRing A] [Algebra K A]
    (h : ∀ (L : Type u) [Field L] [Algebra K L], IsDomain (A ⊗[K] L)) :
    geometrically (fun X : Scheme.{u} => ConnectedSpace X)
      (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
  intro L _ y Z fst snd hp
  obtain ⟨φ, rfl⟩ : ∃ φ : K →+* L, y = Spec.map (CommRingCat.ofHom φ) :=
    ⟨(Spec.preimage y).hom, by simp⟩
  letI : Algebra K L := φ.toAlgebra
  haveI := h L
  have e : Z ≅ Spec (CommRingCat.of (A ⊗[K] L)) :=
    hp.isoPullback ≪≫ pullbackSpecIso K A L
  exact (Scheme.Hom.homeomorph e.inv).surjective.connectedSpace
    (Scheme.Hom.homeomorph e.inv).continuous

/-- **The base change of a localized polynomial ring is a domain.**

Informal source: the polynomial-localization presentation of the fine
level-three components (`CurveRing = Localization.Away denom` in
`RequestProject/Vasiu/StandardModularFineLevelThreeComponentCurve.lean`),
used for the geometric-connectedness clause of Va3 6.2.3.

Formally: if `A` is a localization of `K[X]` away from a nonzero polynomial `f`
and `L/K` is any field extension, then `A ⊗_K L` is a domain.  Indeed
`K[X] ⊗_K L ≅ L[X]` is a domain, and `A ⊗_K L` is its localization away from the
image of `f`, which is nonzero. -/
theorem isDomain_tensorProduct_of_isLocalizationAway_polynomial
    (K L : Type u) [Field K] [Field L] [Algebra K L]
    (f : K[X]) (hf : f ≠ 0) (A : Type u) [CommRing A] [Algebra K[X] A]
    [IsLocalization.Away f A] [Algebra K A] [IsScalarTower K K[X] A] :
    IsDomain (A ⊗[K] L) := by
  -- `K[X] ⊗[K] L ≅ L[X]`, so the base change of the affine line is a domain.
  let e : (K[X] ⊗[K] L) ≃ₐ[K] L[X] :=
    (Algebra.TensorProduct.comm K K[X] L).trans (polyEquivTensor K L).symm
  haveI : IsDomain (K[X] ⊗[K] L) := MulEquiv.isDomain (L[X]) e.toRingEquiv.toMulEquiv
  -- the image of `f` in `K[X] ⊗[K] L` is nonzero
  have hfS : algebraMap K[X] (K[X] ⊗[K] L) f ≠ 0 := by
    intro h
    have h2 : e (algebraMap K[X] (K[X] ⊗[K] L) f) = 0 := by rw [h, map_zero]
    have h3 : e (algebraMap K[X] (K[X] ⊗[K] L) f) = f.map (algebraMap K L) := by
      simp [e, Algebra.TensorProduct.algebraMap_apply]
    rw [h3] at h2
    exact hf ((Polynomial.map_eq_zero_iff (algebraMap K L).injective).mp h2)
  -- `(K[X] ⊗[K] L) ⊗_{K[X]} A` is the localization of the domain `K[X] ⊗[K] L`
  -- away from that nonzero element, hence a domain
  haveI : IsDomain ((K[X] ⊗[K] L) ⊗[K[X]] A) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors
      ((K[X] ⊗[K] L) ⊗[K[X]] A)
      (M := Submonoid.powers (algebraMap K[X] (K[X] ⊗[K] L) f))
      (powers_le_nonZeroDivisors_of_noZeroDivisors hfS)
  -- and it is `A ⊗[K] L`
  let e2 : ((K[X] ⊗[K] L) ⊗[K[X]] A) ≃ₐ[K[X]] A ⊗[K] L :=
    (Algebra.TensorProduct.comm _ _ _).trans
      (Algebra.TensorProduct.cancelBaseChange K K[X] K[X] A L)
  -- Mathlib Dec 2026: the target ring is named so its semiring is found by instance search.
  exact MulEquiv.isDomain ((K[X] ⊗[K] L) ⊗[K[X]] A) e2.symm.toRingEquiv.toMulEquiv

/-- **A component presented as `Spec K[X]_f` is geometrically connected over `K`.**

Informal source: the geometric-connectedness clause of Va3 6.2.3 (and of the
proof of `prop:tame-going-up`, §8.1 of
`Vasiu_integral_models_streamlined.tex`), applied to a component given by a
polynomial localization presentation such as
`CurveRing = Localization.Away denom`.

Formally: for a nonzero `f ∈ K[X]` and any localization `A` of `K[X]` away from
`f`, the morphism `Spec A → Spec K` satisfies `geometrically ConnectedSpace`. -/
theorem geometrically_connectedSpace_Spec_polynomialLocalization
    (K : Type u) [Field K] (f : K[X]) (hf : f ≠ 0)
    (A : Type u) [CommRing A] [Algebra K[X] A] [IsLocalization.Away f A]
    [Algebra K A] [IsScalarTower K K[X] A] :
    geometrically (fun X : Scheme.{u} => ConnectedSpace X)
      (Spec.map (CommRingCat.ofHom (algebraMap K A))) :=
  geometrically_connectedSpace_Spec_of_forall_tensorProduct_isDomain K A
    fun L _ _ => isDomain_tensorProduct_of_isLocalizationAway_polynomial K L f hf A

/-- **The standard localization `Localization.Away f` presents a geometrically
connected component.**

Informal source: same as
`geometrically_connectedSpace_Spec_polynomialLocalization`; this is the form
directly applicable to the components of this repository, which are literally
defined as `Localization.Away` of a nonzero polynomial. -/
theorem geometrically_connectedSpace_Spec_localizationAway
    (K : Type u) [Field K] (f : K[X]) (hf : f ≠ 0) :
    geometrically (fun X : Scheme.{u} => ConnectedSpace X)
      (Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away f)))) :=
  geometrically_connectedSpace_Spec_polynomialLocalization K f hf (Localization.Away f)

/-- **The affine line is geometrically connected over its base field.**

Informal source: the special case `f = 1` of the presentations used for the
components in §8.1 of `Vasiu_integral_models_streamlined.tex`; recorded
separately because it is the statement `𝔸¹_K` is geometrically connected. -/
theorem geometrically_connectedSpace_Spec_affineLine (K : Type u) [Field K] :
    geometrically (fun X : Scheme.{u} => ConnectedSpace X)
      (Spec.map (CommRingCat.ofHom (algebraMap K K[X]))) :=
  geometrically_connectedSpace_Spec_of_forall_tensorProduct_isDomain K K[X]
    fun L _ _ =>
      MulEquiv.isDomain (L[X])
        ((Algebra.TensorProduct.comm K K[X] L).trans
          (polyEquivTensor K L).symm).toRingEquiv.toMulEquiv

/-- **Geometric connectedness only depends on the component up to isomorphism
over the base.**

Informal source: in §8.1 of `Vasiu_integral_models_streamlined.tex` and in
Va3 6.2.3 the component is given abstractly and only *presented* by a
localization; this adapter transports the conclusion along any isomorphism of
schemes commuting with the structure morphisms. -/
theorem geometrically_connectedSpace_of_iso_over_base
    {X Y S : Scheme.{u}} (e : X ≅ Y) {g : X ⟶ S} {f : Y ⟶ S}
    (h : e.hom ≫ f = g)
    (hf : geometrically (fun Z : Scheme.{u} => ConnectedSpace Z) f) :
    geometrically (fun Z : Scheme.{u} => ConnectedSpace Z) g := by
  subst h
  exact MorphismProperty.RespectsIso.precomp
    (geometrically (fun Z : Scheme.{u} => ConnectedSpace Z)) e.hom f hf

/-- **A component whose coordinate ring is only isomorphic to a polynomial
localization is still geometrically connected.**

Informal source: the two cyclotomic components of the fine level-three base of
this project are identified with polynomial localizations by explicit algebra
isomorphisms (the second one after a scalar twist).  This statement is the form
in which such an identification can be used directly. -/
theorem geometrically_connectedSpace_Spec_of_algEquiv_polynomialLocalization
    (K : Type u) [Field K] (f : K[X]) (hf : f ≠ 0)
    (A : Type u) [CommRing A] [Algebra K A]
    (B : Type u) [CommRing B] [Algebra K[X] B] [IsLocalization.Away f B]
    [Algebra K B] [IsScalarTower K K[X] B]
    (e : A ≃ₐ[K] B) :
    geometrically (fun Z : Scheme.{u} => ConnectedSpace Z)
      (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
  refine geometrically_connectedSpace_Spec_of_forall_tensorProduct_isDomain K A
    fun L _ _ => ?_
  haveI := isDomain_tensorProduct_of_isLocalizationAway_polynomial K L f hf B
  exact MulEquiv.isDomain _
    (Algebra.TensorProduct.congr e (AlgEquiv.refl (R := K) (A₁ := L))).toRingEquiv.toMulEquiv

/-- **Geometric connectedness of a component is inherited by every larger base
field.**

Informal source: Va3 6.2.3 compares components after extending the base from
the reflex-generated field to the common comparison base `K₀`; §8.1 of
`Vasiu_integral_models_streamlined.tex` likewise passes to a finite unramified
extension before applying Kummer theory.  Formally: if `A ⊗_K L` is a domain for
every field extension `L/K`, then the base-changed algebra `K' ⊗_K A` has the
same property over any intermediate field `K'`. -/
theorem isDomain_tensorProduct_baseChange_of_forall_tensorProduct_isDomain
    (K A K' L' : Type u) [Field K] [CommRing A] [Algebra K A] [Field K'] [Algebra K K']
    [Field L'] [Algebra K' L'] [Algebra K L'] [IsScalarTower K K' L']
    (h : ∀ (L : Type u) [Field L] [Algebra K L], IsDomain (A ⊗[K] L)) :
    IsDomain ((K' ⊗[K] A) ⊗[K'] L') := by
  haveI := h L'
  let e : ((K' ⊗[K] A) ⊗[K'] L') ≃+* (A ⊗[K] L') :=
    (Algebra.TensorProduct.comm K' (K' ⊗[K] A) L').toRingEquiv.trans
      ((Algebra.TensorProduct.cancelBaseChange K K' K' L' A).toRingEquiv.trans
        (Algebra.TensorProduct.comm K L' A).toRingEquiv)
  exact MulEquiv.isDomain _ e.toMulEquiv

/-- **The base change of a geometrically connected affine component stays
geometrically connected.**

Informal source: the passage to the comparison base `K₀` in Va3 6.2.3 (see
`isDomain_tensorProduct_baseChange_of_forall_tensorProduct_isDomain`).
Formally: if `A ⊗_K L` is a domain for every field extension `L/K`, then
`Spec (K' ⊗_K A) → Spec K'` is geometrically connected for every field extension
`K'/K`. -/
theorem geometrically_connectedSpace_Spec_baseChange
    (K A K' : Type u) [Field K] [CommRing A] [Algebra K A] [Field K'] [Algebra K K']
    (h : ∀ (L : Type u) [Field L] [Algebra K L], IsDomain (A ⊗[K] L)) :
    geometrically (fun Z : Scheme.{u} => ConnectedSpace Z)
      (Spec.map (CommRingCat.ofHom (algebraMap K' (K' ⊗[K] A)))) :=
  geometrically_connectedSpace_Spec_of_forall_tensorProduct_isDomain K' (K' ⊗[K] A)
    fun L' _ _ => by
      letI : Algebra K L' := ((algebraMap K' L').comp (algebraMap K K')).toAlgebra
      haveI : IsScalarTower K K' L' := IsScalarTower.of_algebraMap_eq fun _ => rfl
      exact isDomain_tensorProduct_baseChange_of_forall_tensorProduct_isDomain K A K' L' h

end VasiuICM

end
