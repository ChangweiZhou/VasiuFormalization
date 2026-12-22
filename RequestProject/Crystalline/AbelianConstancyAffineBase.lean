import RequestProject.Crystalline.AbelianHomVectorGroupZero

/-!
# Constancy of morphisms into vector groups over an affine base

Informal source references.

* B. Mazur and W. Messing, *Universal extensions and one dimensional crystalline
  cohomology*, LNM 370, Ch. I: the exact sequence
  `0 → Hom(A, V) → Hom(E, V) → Hom(K, V) → Ext(A, V)` starts with
  `Hom(A, V) = 0`, which for an abelian scheme `f : A → S` is the classical
  consequence of `f_*O_A = O_S`.
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264, Ch. I.

## What this file does (round M-CRYS 6I, affine-base slice)

`RequestProject/Crystalline/AbelianHomVectorGroupZero.lean` reduced the classical
input `Hom(A, V) = 0` to the group-free geometric statement

```text
ProperConstancyIntoVectorGroups A :
  every morphism of S-schemes A → V into a finite locally free vector group
  factors through the base.
```

`ABELIAN_TO_VECTOR_GROUP_HOM_ZERO_AUDIT.md` records that the pinned Mathlib has
no direct images of quasi-coherent sheaves, so `f_*O_A = O_S` cannot be *stated*
there in sheaf-theoretic form.  Over an **affine** base, however, that theorem
has an elementary equivalent formulation which the pinned library *can* state:
the structure morphism induces an isomorphism on global sections,

```text
IsIso (A.hom.appTop) :  Γ(S, O_S) ≅ Γ(A, O_A).
```

This file proves, from that hypothesis alone, the constancy statement — and
hence `Hom(A, V) = 0` and Messing's universal property.  Nothing is assumed
about `Ext`, about extensions, or about the group structure of `A` beyond the
identity section, which every group scheme carries.

## Main declarations

* `VasiuICM.IsVectorGroup.isAffineHom`, `VasiuICM.IsVectorGroupLocally.isAffineHom` —
  a (locally) vectorial group scheme is affine over the base.
* `VasiuICM.LocallyFreeVectorGroup.isAffine_carrier` — over an affine base, the
  total space of a finite locally free vector group is an affine scheme.
* `AlgebraicGeometry.Scheme.eq_comp_of_isIso_appTop` — the key elementary lemma:
  if `f : X ⟶ Z` admits a section `e` and is an isomorphism on global sections,
  then every morphism `h : X ⟶ Y` into an **affine** scheme `Y` factors as
  `h = f ≫ (e ≫ h)`.
* `Va3.Dieudonne.Messing.properConstancyIntoVectorGroups_of_isIso_appTop` — the
  constancy statement over an affine base.
* `Va3.Dieudonne.Messing.abelianToLocallyFreeVectorGroupHomZero_of_isIso_appTop`,
  `Va3.Dieudonne.Messing.messingUniversalVectorExtensionExists_of_representability_of_isIso_appTop`
  — the payoffs: `Hom(A, V) = 0` and the existence of the universal vector
  extension, with the geometric input replaced by the global-sections
  hypothesis.

No `sorry`, no new axiom.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry VasiuICM MonoidalCategory
  CartesianMonoidalCategory
open scoped MonObj

noncomputable section

/-! ## 1. Vector groups are affine over the base -/

namespace VasiuICM

variable {S : Scheme.{u}}

/-- **A vector group is affine over its base.**

`IsVectorGroup G` means that `G` is isomorphic, as a group scheme over `S`, to
the affine space group `𝔸(n; S) = V(O_S^n)`; the structure morphism of the
latter is affine, and affineness is invariant under composing with an
isomorphism. -/
theorem IsVectorGroup.isAffineHom {G : CommGroupSchemeOver S} (hG : IsVectorGroup G) :
    IsAffineHom G.hom := by
  obtain ⟨n, _, ⟨φ⟩⟩ := hG
  have h : G.hom = φ.toHom ≫ VectorGroup.proj n S := φ.hom_over.symm
  rw [h]
  infer_instance

/-- **A Zariski-locally vectorial group scheme is affine over its base.**

Affineness of a morphism is Zariski-local on the target, and by definition
`IsVectorGroupLocally G` provides an open cover of `S` over whose members the
base changes of `G` are vector groups; these base changes are exactly the
pullbacks `𝒰.pullbackHom G.hom i`. -/
theorem IsVectorGroupLocally.isAffineHom {G : CommGroupSchemeOver S}
    (hG : IsVectorGroupLocally G) : IsAffineHom G.hom := by
  obtain ⟨𝒰, h⟩ := hG
  refine IsZariskiLocalAtTarget.of_openCover (P := @IsAffineHom) 𝒰 fun i => ?_
  simpa [Scheme.Cover.pullbackHom] using! (h i).isAffineHom

end VasiuICM

namespace Va3
namespace Dieudonne
namespace Messing

variable {S : Scheme.{u}}

/-- **Over an affine base the total space of a finite locally free vector group
is an affine scheme.**  This is the form in which the vector group enters the
constancy argument below. -/
theorem LocallyFreeVectorGroup.isAffine_carrier [IsAffine S] (V : LocallyFreeVectorGroup S) :
    IsAffine V.toGroup.carrier :=
  haveI := V.isVectorGroupLocally.isAffineHom
  isAffine_of_isAffineHom V.toGroup.hom

end Messing
end Dieudonne
end Va3

/-! ## 2. The elementary constancy lemma -/

namespace AlgebraicGeometry
namespace Scheme

/-- **Morphisms into an affine scheme are constant along a global-sections
isomorphism.**

Let `f : X ⟶ Z` be a morphism admitting a section `e : Z ⟶ X` (`e ≫ f = 𝟙 Z`)
and inducing an isomorphism `Γ(Z, O_Z) ≅ Γ(X, O_X)` on global sections.  Then
every morphism `h : X ⟶ Y` into an affine scheme `Y` is the composite of `f`
with the morphism `e ≫ h : Z ⟶ Y`, i.e. `h` is "constant along the fibres of
`f`".

This is the elementary avatar, available over an affine base, of the classical
statement that `f_*O_A = O_S` forces every morphism from `A` into a scheme
affine over `S` to factor through `S`. -/
theorem eq_comp_of_isIso_appTop {X Z Y : Scheme.{u}} [IsAffine Y]
    (f : X ⟶ Z) (e : Z ⟶ X) (he : e ≫ f = 𝟙 Z) (hf : IsIso f.appTop) (h : X ⟶ Y) :
    h = f ≫ e ≫ h := by
  have h1 : f.appTop ≫ e.appTop = 𝟙 _ := by
    have := congrArg (fun u : Z ⟶ Z => u.appTop) he
    simpa using! this
  have h2 : e.appTop ≫ f.appTop = 𝟙 _ := by
    rw [← IsIso.inv_eq_of_hom_inv_id h1, IsIso.inv_hom_id]
  have happ : (f ≫ e ≫ h).appTop = h.appTop := by simp [h2]
  rw [← cancel_mono Y.toSpecΓ, Scheme.toSpecΓ_naturality, Scheme.toSpecΓ_naturality, happ]

end Scheme
end AlgebraicGeometry

/-! ## 3. The constancy statement over an affine base -/

namespace Va3
namespace Dieudonne
namespace Messing

variable {S : Scheme.{u}} {A : CommGroupSchemeOver S}

/-- **Constancy of morphisms into vector groups, over an affine base**
(round 6I, affine slice).

If the base `S` is affine and the structure morphism of `A` induces an
isomorphism `Γ(S, O_S) ≅ Γ(A, O_A)` on global sections — the affine-base form of
the classical theorem `f_*O_A = O_S` for an abelian scheme — then every morphism
of `S`-schemes from `A` to a finite locally free vector group factors through the
base, i.e. `ProperConstancyIntoVectorGroups A` holds.

The factoring section is canonical: it is the composite of the identity section
of `A` with the given morphism. -/
theorem properConstancyIntoVectorGroups_of_isIso_appTop [IsAffine S]
    (hA : IsIso (A.hom.appTop)) : ProperConstancyIntoVectorGroups A := by
  intro V h
  haveI : IsAffine V.toGroup.carrier := V.isAffine_carrier
  refine ⟨η[A.overObj] ≫ h, ?_⟩
  apply Over.OverMorphism.ext
  have hsec : A.one ≫ A.hom = 𝟙 S := A.one_hom
  have := Scheme.eq_comp_of_isIso_appTop (Y := V.toGroup.carrier) A.hom A.one hsec hA h.left
  simpa using! this

/-- **`Hom(A, V) = 0` over an affine base** (round 6I, affine slice).

Combining the constancy statement above with the proved step "constant plus the
identity section gives zero" (`abelianToLocallyFreeVectorGroupHomZero_of_constancy`),
the Mazur–Messing rigidity input `Hom(A, V) = 0` follows over an affine base from
the single hypothesis that `Γ(S, O_S) → Γ(A, O_A)` is an isomorphism. -/
theorem abelianToLocallyFreeVectorGroupHomZero_of_isIso_appTop [IsAffine S]
    (hA : IsIso (A.hom.appTop)) : AbelianToLocallyFreeVectorGroupHomZero A :=
  abelianToLocallyFreeVectorGroupHomZero_of_constancy
    (properConstancyIntoVectorGroups_of_isIso_appTop hA)

variable {K : LocallyFreeVectorGroup S}

/-- **Messing's universal property from representability alone, over an affine
base** (round 6I, affine slice): the round-6F forward theorem with its remaining
classical geometric input discharged by the global-sections hypothesis. -/
theorem isUniversal_of_extVecRepresentationLocallyFree_of_isIso_appTop [IsAffine S]
    (H : VectorExtensionPushoutRepresentabilityLocallyFree A)
    {U : VectorExtensionByGroup A K} (hrep : ExtVecRepresentationLocallyFree H U)
    (hA : IsIso (A.hom.appTop)) :
    IsUniversalMessingVectorExtension U.toMessingVectorExtension :=
  isUniversal_of_extVecRepresentationLocallyFree_of_constancy H hrep
    (properConstancyIntoVectorGroups_of_isIso_appTop hA)

/-- **Existence of the universal vector extension over an affine base**
(round 6I, affine slice): the corrected representability boundary together with
the global-sections hypothesis gives Messing's universal vector extension. -/
theorem messingUniversalVectorExtensionExists_of_representability_of_isIso_appTop
    [IsAffine S] (h : MazurMessingRepresentabilityTheoremLocallyFree' A)
    (hA : IsIso (A.hom.appTop)) : MessingUniversalVectorExtensionExistsStatement A :=
  messingUniversalVectorExtensionExists_of_representability_of_constancy h
    (properConstancyIntoVectorGroups_of_isIso_appTop hA)

/-! ### Non-vacuity -/

/-- **The global-sections hypothesis is satisfiable.**

The zero vector group `V(O_S^∅) = 𝔸(∅; S)` has an isomorphism as structure
morphism, hence trivially induces an isomorphism on global sections.  (It is of
course not an abelian scheme; this only records that the hypothesis of
`properConstancyIntoVectorGroups_of_isIso_appTop` is not contradictory, so that
the theorem is not vacuous.) -/
theorem isIso_appTop_zeroVectorGroup (S : Scheme.{u}) :
    IsIso ((VectorGroup.affineSpaceGroup (PEmpty.{u + 1}) S).hom.appTop) := by
  have : IsIso ((VectorGroup.affineSpaceGroup (PEmpty.{u + 1}) S).hom) := by
    dsimp [VectorGroup.affineSpaceGroup, VectorGroup.proj]
    infer_instance
  infer_instance

/-- **A non-vacuous instance of the constancy conclusion**: over an affine base,
every morphism of `S`-schemes from the zero vector group into a finite locally
free vector group factors through the base. -/
theorem properConstancyIntoVectorGroups_zeroVectorGroup (S : Scheme.{u}) [IsAffine S] :
    ProperConstancyIntoVectorGroups (VectorGroup.affineSpaceGroup (PEmpty.{u + 1}) S) :=
  properConstancyIntoVectorGroups_of_isIso_appTop (isIso_appTop_zeroVectorGroup S)

end Messing
end Dieudonne
end Va3

end
