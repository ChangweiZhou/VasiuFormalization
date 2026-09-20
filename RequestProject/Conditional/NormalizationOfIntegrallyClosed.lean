import RequestProject.Conditional.SchemeNormalization
import RequestProject.Conditional.VasiuProEtaleCover

/-!
# Normalizing an already integrally closed affine model changes nothing

## The source clauses

[Va3, 6.1.2] builds the Hodge-cover integral model as *the normalization of
`𝓜_{O_(v₁)}` in the ring of fractions of `Sh_{H₁}(G₁,X₁)`*, and asserts
moreover that the resulting morphism `ν : 𝓜₁ → 𝓜_{O_(v₁)}` is *a pro-étale
cover of an open closed subscheme of* `𝓜_{O_(v₁)}`; [Va3, 3.2.15] performs the
same normalization for the base model.

`RequestProject/Conditional/SchemeNormalization.lean` constructs that
normalization (Mathlib's Stacks 035H relative normalization) and identifies it,
in the affine case, with the integral closure `A^nor = ringNormalizationIn A L`
of `RequestProject/Concrete/AffineNormalization.lean`.  This module supplies the
remaining step needed to *evaluate* the source's construction whenever the model
is already integrally closed in the specified generic object:

* `algebraMap_ringNormalizationIn_bijective` — if `A → L` is injective and `A`
  is integrally closed in `L`, then `A → A^nor` is bijective;
* `isIso_normalizationMorphism`, `isIso_nu`, `isIso_fromNormalization` — hence
  the affine normalization morphism, the normalization morphism `ν` of the
  affine normalization datum, and Mathlib's `fromNormalization` for the induced
  morphism `Spec L → Spec A` are all isomorphisms;
* `isVasiuProEtaleCover_fromNormalization` — hence [Va3, 6.1.2]'s pro-étale
  clause holds for that normalization morphism, in the concrete sense of
  `RequestProject/Conditional/VasiuProEtaleCover.lean` (an isomorphism is a
  one-stage finite étale cover);
* `isNormalizationOfIn_id` — and the model itself, with the identity morphism,
  *is* the normalization of the model in the generic object.

Nothing here assumes that `A` is a domain or that `L` is its fraction field:
the hypothesis is exactly the source's, namely that the model is already
normal in the specified generic object.
-/

noncomputable section

universe u

namespace VasiuICM
namespace NormalizationOfIntegrallyClosed

open AlgebraicGeometry CategoryTheory VasiuICM.AffineNormalization VasiuICM.SchemeNormalization

variable (A L : Type u) [CommRing A] [CommRing L] [Algebra A L]

/-- **If `A` is integrally closed in `L` then `A → A^nor` is bijective.**

Injectivity is injectivity of `A → L`, and surjectivity is the hypothesis that
every element of `L` integral over `A` already comes from `A`. -/
theorem algebraMap_ringNormalizationIn_bijective
    (hinj : Function.Injective (algebraMap A L)) (h : ringNormalizationIn A L = ⊥) :
    Function.Bijective (algebraMap A (ringNormalizationIn A L)) := by
  constructor
  · intro x y hxy
    exact hinj (congrArg Subtype.val hxy)
  · intro x
    have hx : (x : L) ∈ (⊥ : Subalgebra A L) := by rw [← h]; exact x.2
    obtain ⟨a, ha⟩ := Algebra.mem_bot.mp hx
    exact ⟨a, Subtype.ext ha⟩

/-- **The affine normalization morphism of an already integrally closed model
is an isomorphism**: normalizing `Spec A` in `Spec L` returns `Spec A`. -/
theorem isIso_normalizationMorphism
    (hinj : Function.Injective (algebraMap A L)) (h : ringNormalizationIn A L = ⊥) :
    IsIso (normalizationMorphism A L) := by
  haveI : IsIso (CommRingCat.ofHom (algebraMap A (ringNormalizationIn A L))) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact algebraMap_ringNormalizationIn_bijective A L hinj h
  rw [normalizationMorphism]
  infer_instance

/-- **The normalization morphism `ν` of the affine normalization datum is an
isomorphism** when the model is already integrally closed in the generic
object.  This is [Va3, 6.1.2]'s morphism `𝓜₁ → 𝓜_{O_(v₁)}` in the situation
where the source's normalization operation is trivial. -/
theorem isIso_nu (hinj : Function.Injective (algebraMap A L))
    (h : ringNormalizationIn A L = ⊥) : IsIso (affineData A L).nu := by
  haveI := isIso_normalizationMorphism A L hinj h
  haveI : IsIso ((affineNormalizationIso A L).hom ≫ normalizationMorphism A L) :=
    inferInstance
  rw [← affineNormalizationIso_hom_normalizationMorphism A L]
  infer_instance

/-- The same statement for Mathlib's relative normalization of `Spec A` in
`Spec L`: `fromNormalization` is an isomorphism. -/
theorem isIso_fromNormalization (hinj : Function.Injective (algebraMap A L))
    (h : ringNormalizationIn A L = ⊥) :
    IsIso (specGenericMorphism A L).fromNormalization :=
  isIso_nu A L hinj h

/-- **[Va3, 6.1.2]'s pro-étale clause for a trivial normalization.**

If the affine model is already integrally closed in the specified generic
object, the normalization morphism is an isomorphism, hence a Vasiu pro-étale
cover (a one-stage finite étale cover) of the model itself. -/
theorem isVasiuProEtaleCover_fromNormalization
    (hinj : Function.Injective (algebraMap A L)) (h : ringNormalizationIn A L = ⊥) :
    ProEtale.IsVasiuProEtaleCover (specGenericMorphism A L).fromNormalization := by
  haveI := isIso_fromNormalization A L hinj h
  exact ProEtale.isVasiuProEtaleCover_of_etale_surjective _ inferInstance inferInstance

/-- **The model is its own normalization in the generic object.**

With the identity morphism, `Spec A` satisfies the predicate
`SchemeNormalization.IsNormalizationOfIn` for the morphism `Spec L → Spec A`,
i.e. it *is* the normalization of `[Va3, 6.1.2]`. -/
theorem isNormalizationOfIn_id (hinj : Function.Injective (algebraMap A L))
    (h : ringNormalizationIn A L = ⊥) :
    IsNormalizationOfIn (specGenericMorphism A L) (𝟙 (Spec (CommRingCat.of A))) := by
  haveI := isIso_fromNormalization A L hinj h
  refine ⟨(asIso (specGenericMorphism A L).fromNormalization).symm, ?_⟩
  simp

end NormalizationOfIntegrallyClosed
end VasiuICM
