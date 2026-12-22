import RequestProject.Crystalline.AbelianConstancyAffineBase

/-!
# `f_*O_A = O_S` over an arbitrary base, and constancy into vector groups

Informal source references.

* B. Mazur and W. Messing, *Universal extensions and one dimensional crystalline
  cohomology*, LNM 370, Ch. I: the exact sequence of the universal extension
  begins with `Hom(A, V) = 0`.
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264, Ch. I.
* EGA III 7.8 / Mumford, *Abelian Varieties* II.4: for an abelian scheme
  `f : A → S` one has `f_*O_A = O_S`, whence every `S`-morphism from `A` to a
  scheme affine over `S` is constant.

## What this file does (round M-CRYS 6I, general base)

`RequestProject/Crystalline/AbelianConstancyAffineBase.lean` proved the
constancy statement `ProperConstancyIntoVectorGroups A` over an **affine** base
from the hypothesis that `Γ(S, O_S) → Γ(A, O_A)` is an isomorphism.  This file
removes the affineness hypothesis on the base.

`ABELIAN_TO_VECTOR_GROUP_HOM_ZERO_AUDIT.md` observes that the pinned Mathlib has
no direct images of quasi-coherent sheaves, so `f_*O_A = O_S` cannot be written
as an equality of sheaves.  It can, however, be written *pointwise on affine
opens*, which is exactly what the sheaf equality means:

```text
StructureSheafConstancy A :
  for every affine open U ⊆ S, the restriction map
  Γ(U, O_S) → Γ(f⁻¹(U), O_A)   (i.e. `A.hom.appLE U (A.hom ⁻¹ᵁ U) le_rfl`)
  is an isomorphism.
```

From this — and nothing else — the constancy statement is proved over an
arbitrary base scheme `S`, hence also `Hom(A, V) = 0` and Messing's universal
property.  The classical geometric input of the Mazur–Messing forward direction
is thereby reduced to the single classical theorem `f_*O_A = O_S`, stated in the
only form the pinned library can express.

## Main declarations

* `Va3.Dieudonne.Messing.StructureSheafConstancy` — `f_*O_A = O_S`, expressed on
  affine opens.
* `Va3.Dieudonne.Messing.properConstancyIntoVectorGroups_of_structureSheafConstancy`
  — the constancy statement over an arbitrary base.
* `Va3.Dieudonne.Messing.abelianToLocallyFreeVectorGroupHomZero_of_structureSheafConstancy`
  — `Hom(A, V) = 0`.
* `Va3.Dieudonne.Messing.isUniversal_of_extVecRepresentationLocallyFree_of_structureSheafConstancy`,
  `Va3.Dieudonne.Messing.messingUniversalVectorExtensionExists_of_representability_of_structureSheafConstancy`
  — the payoffs for Messing's universal vector extension.
* `Va3.Dieudonne.Messing.isIso_appTop_of_structureSheafConstancy` — over an
  affine base the hypothesis of this file implies the hypothesis of the
  affine-base slice, so the two are coherent.
* `Va3.Dieudonne.Messing.structureSheafConstancy_of_isIso_hom` — non-vacuity.

No `sorry`, no new axiom.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry VasiuICM MonoidalCategory
  CartesianMonoidalCategory
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne
namespace Messing

variable {S : Scheme.{u}} {A : CommGroupSchemeOver S}

/-- **`f_*O_A = O_S`, expressed on affine opens.**

For the structure morphism `f = A.hom : A → S`, this says that for every affine
open `U ⊆ S` the comparison map

```text
Γ(U, O_S) → Γ(f⁻¹(U), O_A)
```

is an isomorphism of rings.  Since the affine opens form a basis of `S` and both
sides are the sections of a sheaf on `S`, this is precisely the classical
statement `f_*O_A = O_S` (EGA III 7.8; Mumford, *Abelian Varieties* II.4) for an
abelian scheme `A → S`, written in the only form the pinned Mathlib can state:
the pinned library has no direct images of quasi-coherent sheaves. -/
def StructureSheafConstancy (A : CommGroupSchemeOver S) : Prop :=
  ∀ U : S.Opens, IsAffineOpen U → IsIso (A.hom.appLE U (A.hom ⁻¹ᵁ U) le_rfl)

/-- **Constancy of morphisms into vector groups, over an arbitrary base**
(round 6I).

If `f_*O_A = O_S` in the sense of `StructureSheafConstancy`, then every morphism
of `S`-schemes from `A` into a finite locally free vector group factors through
the base — the statement `ProperConstancyIntoVectorGroups A` isolated in round
6F as the last classical geometric input of the Mazur–Messing forward direction.

The proof is local on the base: over an affine open `U ⊆ S` the vector group `V`
restricts to an affine scheme (a vector group is affine over its base), the
identity section of `A` restricts to a section of `f⁻¹(U) → U`, and
`AlgebraicGeometry.Scheme.eq_comp_of_isIso_appTop` gives the factorisation
locally; the local factorisations agree because the factoring section is
canonically `η ≫ h`. -/
theorem properConstancyIntoVectorGroups_of_structureSheafConstancy
    (hA : StructureSheafConstancy A) : ProperConstancyIntoVectorGroups A := by
  intro V h
  haveI : IsAffineHom V.toGroup.hom := V.isVectorGroupLocally.isAffineHom
  refine ⟨η[A.overObj] ≫ h, ?_⟩
  apply Over.OverMorphism.ext
  have hg : h.left ≫ V.toGroup.hom = A.hom := Over.w h
  show h.left = A.hom ≫ A.one ≫ h.left
  apply Scheme.hom_ext_of_forall
  intro x
  obtain ⟨U, hU, hxU⟩ : ∃ U : S.Opens, IsAffineOpen U ∧ A.hom.base x ∈ U := by
    obtain ⟨U, hU, hxU, -⟩ := (Scheme.isBasis_affineOpens S).exists_subset_of_mem_open
      (Set.mem_univ (A.hom.base x)) isOpen_univ
    obtain ⟨W, hW, rfl⟩ := hU
    exact ⟨W, hW, hxU⟩
  refine ⟨A.hom ⁻¹ᵁ U, hxU, ?_⟩
  have hVU : IsAffineOpen (V.toGroup.hom ⁻¹ᵁ U) := hU.preimage V.toGroup.hom
  haveI : IsAffine (V.toGroup.hom ⁻¹ᵁ U).toScheme := hVU
  have hle_e : U ≤ A.one ⁻¹ᵁ (A.hom ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, A.one_hom]
    simp
  have hle_g : (A.hom ⁻¹ᵁ U) ≤ h.left ⁻¹ᵁ (V.toGroup.hom ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, hg]
  set fU := A.hom.resLE U (A.hom ⁻¹ᵁ U) le_rfl with hfU
  set eU := A.one.resLE (A.hom ⁻¹ᵁ U) U hle_e with heU
  set gU := h.left.resLE (V.toGroup.hom ⁻¹ᵁ U) (A.hom ⁻¹ᵁ U) hle_g with hgU
  have hsec : eU ≫ fU = 𝟙 U.toScheme := by
    rw [heU, hfU, Scheme.Hom.resLE_comp_resLE]
    simp [A.one_hom]
  have happ : IsIso (fU.appTop) :=
    (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms CommRingCat)
      (arrowResLEAppIso A.hom U (A.hom ⁻¹ᵁ U) le_rfl)).mpr (hA U hU)
  have key := Scheme.eq_comp_of_isIso_appTop fU eU hsec happ gU
  have := congrArg (fun t => t ≫ (V.toGroup.hom ⁻¹ᵁ U).ι) key
  simpa [hfU, heU, hgU, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι_assoc] using! this

/-- **`Hom(A, V) = 0` over an arbitrary base** (round 6I).

Combining the constancy theorem with the proved step "constant plus the identity
section gives zero", the Mazur–Messing rigidity input `Hom(A, V) = 0` follows
over an arbitrary base from `f_*O_A = O_S` alone. -/
theorem abelianToLocallyFreeVectorGroupHomZero_of_structureSheafConstancy
    (hA : StructureSheafConstancy A) : AbelianToLocallyFreeVectorGroupHomZero A :=
  abelianToLocallyFreeVectorGroupHomZero_of_constancy
    (properConstancyIntoVectorGroups_of_structureSheafConstancy hA)

variable {K : LocallyFreeVectorGroup S}

/-- **Messing's universal property from representability and `f_*O_A = O_S`**
(round 6I): the round-6F forward theorem with its remaining classical geometric
input discharged by the structure-sheaf hypothesis, over an arbitrary base. -/
theorem isUniversal_of_extVecRepresentationLocallyFree_of_structureSheafConstancy
    (H : VectorExtensionPushoutRepresentabilityLocallyFree A)
    {U : VectorExtensionByGroup A K} (hrep : ExtVecRepresentationLocallyFree H U)
    (hA : StructureSheafConstancy A) :
    IsUniversalMessingVectorExtension U.toMessingVectorExtension :=
  isUniversal_of_extVecRepresentationLocallyFree_of_constancy H hrep
    (properConstancyIntoVectorGroups_of_structureSheafConstancy hA)

/-- **Existence of the universal vector extension over an arbitrary base**
(round 6I): the corrected representability boundary together with `f_*O_A = O_S`
gives Messing's universal vector extension. -/
theorem messingUniversalVectorExtensionExists_of_representability_of_structureSheafConstancy
    (h : MazurMessingRepresentabilityTheoremLocallyFree' A)
    (hA : StructureSheafConstancy A) : MessingUniversalVectorExtensionExistsStatement A :=
  messingUniversalVectorExtensionExists_of_representability_of_constancy h
    (properConstancyIntoVectorGroups_of_structureSheafConstancy hA)

/-! ### Coherence with the affine-base slice, and non-vacuity -/

/-- **Over an affine base, `f_*O_A = O_S` implies the global-sections
hypothesis** of `RequestProject/Crystalline/AbelianConstancyAffineBase.lean`:
take `U = ⊤`, which is an affine open when `S` is affine.  So the two hypotheses
used in round 6I are coherent, the affine-base one being the case `U = ⊤`. -/
theorem isIso_appTop_of_structureSheafConstancy [IsAffine S]
    (hA : StructureSheafConstancy A) : IsIso (A.hom.appTop) := by
  have h := hA ⊤ (isAffineOpen_top S)
  simpa [Scheme.Hom.appLE, Scheme.Hom.appTop] using! h

/-- **Non-vacuity of `StructureSheafConstancy`.**

If the structure morphism of `A` is an isomorphism of schemes — for instance for
the zero vector group `V(O_S^∅) = 𝔸(∅; S)` — then `f_*O_A = O_S` holds in the
sense used here.  (Such an `A` is of course not an abelian scheme; this only
records that the hypothesis is satisfiable, so that the theorems above are not
vacuous.) -/
theorem structureSheafConstancy_of_isIso_hom (hA : IsIso A.hom) :
    StructureSheafConstancy A := by
  intro U _
  have : IsIso (A.hom.app U) := inferInstance
  simpa [Scheme.Hom.appLE] using! this

/-- The zero vector group `𝔸(∅; S)` satisfies `StructureSheafConstancy` over any
base: a witness that the hypothesis of round 6I is satisfiable. -/
theorem structureSheafConstancy_zeroVectorGroup (S : Scheme.{u}) :
    StructureSheafConstancy (VectorGroup.affineSpaceGroup (PEmpty.{u + 1}) S) := by
  refine structureSheafConstancy_of_isIso_hom ?_
  dsimp [VectorGroup.affineSpaceGroup, VectorGroup.proj]
  infer_instance

end Messing
end Dieudonne
end Va3

end
