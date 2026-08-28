# Round M-CRYS 6I — `Hom(A, V) = 0` is no longer an input

This round discharges the last classical *geometric* input of the Mazur–Messing
forward direction, `ProperConstancyIntoVectorGroups A`, from the single
classical theorem `f_*O_A = O_S`, written in the only form the pinned library
can state it.  See `ABELIAN_TO_VECTOR_GROUP_HOM_ZERO_AUDIT.md` for the audit
that isolated the input and for the state of the pinned Mathlib.

## 1. What is new

### 1.1 Vector groups are affine over the base

`RequestProject/Crystalline/AbelianConstancyAffineBase.lean`:

* `VasiuICM.IsVectorGroup.isAffineHom` — a vector group `G ≅ 𝔸(n; S)` has an
  affine structure morphism.
* `VasiuICM.IsVectorGroupLocally.isAffineHom` — the Zariski-local version, by
  locality of affineness on the target: the base changes provided by
  `IsVectorGroupLocally` are exactly the pullbacks `𝒰.pullbackHom G.hom i`.
* `Va3.Dieudonne.Messing.LocallyFreeVectorGroup.isAffine_carrier` — over an
  affine base the total space of a finite locally free vector group is an affine
  scheme.

### 1.2 The elementary constancy lemma

`AlgebraicGeometry.Scheme.eq_comp_of_isIso_appTop`:

```text
f : X ⟶ Z,  e : Z ⟶ X,  e ≫ f = 𝟙 Z,  IsIso f.appTop,  Y affine,  h : X ⟶ Y
⟹  h = f ≫ (e ≫ h)
```

Proof: `f.appTop ≫ e.appTop = 𝟙` because `e` is a section, so with
`IsIso f.appTop` also `e.appTop ≫ f.appTop = 𝟙`; hence `f ≫ e ≫ h` and `h`
have the same map on global sections, and morphisms into an affine scheme are
determined by their map on global sections (`Scheme.toSpecΓ_naturality` plus
`IsIso Y.toSpecΓ`).

No properness, no cohomology and no base-change theorem enters: the section is
supplied by the identity section of the group scheme `A`, and the factoring
morphism is canonically `η ≫ h`, which is why no gluing datum is needed.

### 1.3 Constancy over an affine base

`Va3.Dieudonne.Messing.properConstancyIntoVectorGroups_of_isIso_appTop`: over an
affine base, `IsIso (A.hom.appTop)` — i.e. `Γ(S, O_S) ≅ Γ(A, O_A)` — implies
`ProperConstancyIntoVectorGroups A`.  With the round-6F step "constant plus the
identity section gives zero" this yields
`abelianToLocallyFreeVectorGroupHomZero_of_isIso_appTop`, and hence Messing's
universal property and the existence statement with no geometric input left.

### 1.4 Constancy over an arbitrary base

`RequestProject/Crystalline/AbelianConstancyStructureSheaf.lean` removes the
affineness of the base.  The hypothesis is `f_*O_A = O_S` written on affine
opens — which is exactly what that sheaf equality means, the affine opens being
a basis:

```lean
def StructureSheafConstancy (A : CommGroupSchemeOver S) : Prop :=
  ∀ U : S.Opens, IsAffineOpen U → IsIso (A.hom.appLE U (A.hom ⁻¹ᵁ U) le_rfl)
```

`properConstancyIntoVectorGroups_of_structureSheafConstancy` proves the constancy
statement from it over an arbitrary base scheme.  The argument is local on `S`:
for an affine open `U`, the preimage `V.hom ⁻¹ᵁ U` is affine because the vector
group is affine over the base (§1.1), the identity section restricts to a
section of `f⁻¹(U) → U`, and §1.2 applies to the restricted morphisms
(`Scheme.Hom.resLE`); the local statements are then assembled with
`Scheme.hom_ext_of_forall`, which is legitimate precisely because the candidate
factorisation `A.hom ≫ A.one ≫ h.left` is global from the start.

Payoffs, all over an arbitrary base:

* `abelianToLocallyFreeVectorGroupHomZero_of_structureSheafConstancy` — `Hom(A, V) = 0`;
* `isUniversal_of_extVecRepresentationLocallyFree_of_structureSheafConstancy`;
* `messingUniversalVectorExtensionExists_of_representability_of_structureSheafConstancy`.

### 1.5 Coherence and non-vacuity

* `isIso_appTop_of_structureSheafConstancy` — over an affine base the
  general hypothesis specialises (at `U = ⊤`) to the affine-base one, so the two
  formulations of §1.3 and §1.4 are coherent.
* `structureSheafConstancy_of_isIso_hom`, `structureSheafConstancy_zeroVectorGroup`
  and `properConstancyIntoVectorGroups_zeroVectorGroup` — the hypotheses are
  satisfiable (by the zero vector group `𝔸(∅; S)`), so none of the theorems is
  vacuous.

## 2. Honest scope

* What is proved is the **implication** `f_*O_A = O_S ⟹ Hom(A, V) = 0`, over an
  arbitrary base and with the pinned library's own scheme theory.  The
  cohomological theorem `f_*O_A = O_S` for an abelian scheme (EGA III 7.8;
  Mumford, *Abelian Varieties* II.4) is **not** proved here: it needs direct
  images of quasi-coherent sheaves and cohomology-and-base-change, which the
  pinned Mathlib does not have.  It is carried as the named hypothesis
  `StructureSheafConstancy`, never as an axiom.
* The upstream boundaries of earlier rounds are untouched: the representability
  input `MazurMessingRepresentabilityTheoremLocallyFree'`, the general
  (non-split) effectivity of fppf descent for affine morphisms, and Stacks
  02VL/02VM all remain where round 6H-2 left them.
* Round 6J (the genuine relative-`H¹` classification) is not begun.

## 3. Verification

* `lake build` of the three new modules and of the whole project: clean.
* No `sorry`, no `admit`, no `axiom`, no `native_decide`, no `@[implemented_by]`.
* `#print axioms` on every headline theorem of this round:
  `[propext, Classical.choice, Quot.sound]`.
* `RequestProject/Audit/AbelianConstancyGuards.lean` fails the build if the
  hypothesis becomes conclusion-equivalent, if the cone acquires a forbidden
  dependency, if the proofs stop going through the core lemma and the affineness
  of vector groups, if the non-vacuity witnesses disappear, or if a nonstandard
  axiom appears.
