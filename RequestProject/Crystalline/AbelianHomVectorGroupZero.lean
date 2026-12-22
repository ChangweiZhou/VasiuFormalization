import RequestProject.Crystalline.VectorExtensionDifferenceDescent

/-!
# `Hom(A, V) = 0`: reduction to a group-free geometric constancy statement

Informal source references.

* B. Mazur and W. Messing, *Universal extensions and one dimensional crystalline
  cohomology*, LNM 370, Ch. I: the exact sequence
  `0 → Hom(A, V) → Hom(E, V) → Hom(K, V) → Ext(A, V)` begins with `Hom(A, V) = 0`
  for an abelian scheme `A` and a vector group `V`.
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264, Ch. I:
  the same rigidity statement.

## What this file does (round M-CRYS 6F, §7)

`RequestProject/Crystalline/VectorExtensionDifferenceDescent.lean` isolates

```text
AbelianToLocallyFreeVectorGroupHomZero A :
  every homomorphism of group schemes A → V into a locally free vector group is zero
```

as the single remaining classical input of the forward direction.  This file shows that
even the *group-theoretic* content of that statement is already formalized: the only
genuinely geometric fact needed is the constancy statement

```text
ProperConstancyIntoVectorGroups A :
  every morphism of S-schemes A → V factors through the base S,
```

i.e. proper-with-geometrically-connected-fibres source into affine-over-`S` target
implies constant.  The step "constant + identity section ⇒ zero" is proved here, so the
residual boundary carries **no group structure at all** and is exactly the classical
theorem `f_*O_A = O_S` in disguise.  See `ABELIAN_TO_VECTOR_GROUP_HOM_ZERO_AUDIT.md`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry VasiuICM MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne
namespace Messing

variable {S : Scheme.{u}} {A : CommGroupSchemeOver S}

/-- **Constancy of morphisms from `A` into locally free vector groups** (round 6F, §7,
Route A of the audit).

Every morphism of `S`-schemes from the total space of `A` to the total space of a finite
locally free vector group `V` factors through the base, i.e. equals
`toUnit ≫ σ` for a section `σ` of `V` over `S`.

This is the group-free geometric content of `Hom(A, V) = 0`: for `A` proper, flat, with
geometrically connected fibres and a section, and `V` affine over `S`, the classical
theorem `f_*O_A = O_S` says that every such morphism is constant.  No group structure of
`A` intervenes in this statement. -/
def ProperConstancyIntoVectorGroups (A : CommGroupSchemeOver S) : Prop :=
  ∀ (V : LocallyFreeVectorGroup S) (h : A.overObj ⟶ V.toGroup.overObj),
    ∃ σ : (𝟙_ (Over S)) ⟶ V.toGroup.overObj, h = toUnit A.overObj ≫ σ

/-- **Constancy plus the identity section gives `Hom(A, V) = 0`** (proved, round 6F, §7).

If every morphism `A → V` of `S`-schemes is constant, then every *homomorphism* of group
schemes `A → V` is zero: composing with the identity section `η : S → A` computes the
constant, and a homomorphism sends the identity section to the zero section.

Consequently the residual classical boundary of the forward direction can be taken to be
the purely geometric statement `ProperConstancyIntoVectorGroups A`. -/
theorem abelianToLocallyFreeVectorGroupHomZero_of_constancy
    (hc : ProperConstancyIntoVectorGroups A) :
    AbelianToLocallyFreeVectorGroupHomZero A := by
  intro V h hmon
  haveI := hmon
  obtain ⟨σ, hσ⟩ := hc V h
  have hunit : η[A.overObj] ≫ h = η[V.toGroup.overObj] := IsMonHom.one_hom h
  have hσ' : σ = η[V.toGroup.overObj] := by
    have : η[A.overObj] ≫ toUnit A.overObj ≫ σ = η[V.toGroup.overObj] := by
      rw [← hσ]; exact hunit
    simpa using! this
  rw [hσ, hσ', Hom.one_def]

variable {K : LocallyFreeVectorGroup S}

/-- **The round-6D blanket rigidity hypothesis implies the round-6F input** (proved).

If `Hom(E, V) = 0` for the total space of an extension `U` of `A`, then
`Hom(A, V) = 0`: composing with the fppf projection `E → A`, which is an epimorphism,
is injective on homomorphisms.  Together with §8 of the round this shows that the
hypothesis eliminated in round 6F was genuinely stronger than what is needed. -/
theorem abelianToLocallyFreeVectorGroupHomZero_of_rigidityLF
    {U : VectorExtensionByGroup A K}
    (hR : VectorExtensionHomRigidityLocallyFree U.toMessingVectorExtension) :
    AbelianToLocallyFreeVectorGroupHomZero A := by
  intro V a hmon
  haveI := hmon
  haveI : Epi U.proj := (VectorExtensionByGroup.isOverCoverFppf_proj U).epi
  have h0 : U.proj ≫ a = 1 := hR V _ inferInstance
  rw [show (1 : U.E.overObj ⟶ V.toGroup.overObj) = U.proj ≫ 1 from (MonObj.comp_one _).symm]
    at h0
  exact (cancel_epi U.proj).mp h0

/-- **Universality from representability and geometric constancy alone** (proved).

The round-6F forward theorem `isUniversal_of_extVecRepresentationLocallyFree'`, with its
remaining classical input replaced by the group-free statement
`ProperConstancyIntoVectorGroups A`. -/
theorem isUniversal_of_extVecRepresentationLocallyFree_of_constancy
    (H : VectorExtensionPushoutRepresentabilityLocallyFree A)
    {U : VectorExtensionByGroup A K} (hrep : ExtVecRepresentationLocallyFree H U)
    (hc : ProperConstancyIntoVectorGroups A) :
    IsUniversalMessingVectorExtension U.toMessingVectorExtension :=
  isUniversal_of_extVecRepresentationLocallyFree' H hrep
    (abelianToLocallyFreeVectorGroupHomZero_of_constancy hc)

/-- **The payoff in its weakest form** (proved): the corrected representability boundary
together with geometric constancy of morphisms `A → V` gives the existence of a
universal Messing vector extension of `A`. -/
theorem messingUniversalVectorExtensionExists_of_representability_of_constancy
    (h : MazurMessingRepresentabilityTheoremLocallyFree' A)
    (hc : ProperConstancyIntoVectorGroups A) :
    MessingUniversalVectorExtensionExistsStatement A :=
  messingUniversalVectorExtensionExists_of_representabilityLocallyFree' h
    (abelianToLocallyFreeVectorGroupHomZero_of_constancy hc)

end Messing
end Dieudonne
end Va3

end
