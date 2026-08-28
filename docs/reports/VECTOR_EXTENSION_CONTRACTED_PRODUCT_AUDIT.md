# Contracted-product pushout: infrastructure audit (M-CRYS 6E)

This file records the audit demanded by §2 of the round-6E brief, carried out
before any new foundational machinery was written.  It answers the four
questions of the brief and then states the implementation route that was
actually followed.

Everything below refers to declarations that exist in this repository at the
time of writing; the names are the fully qualified Lean names.

---

## 1. Existing infrastructure that is directly reusable

### 1.1 Faithfully flat descent of morphisms (fully general target)

`RequestProject/Verified/FpqcMorphismDescent.lean` and
`RequestProject/Verified/FpqcMorphismDescentGeneral.lean`.

* `VasiuICM.FpqcDescent.descendsMorphismsAlong_of_isAffineHom_of_general_target`
  and `VasiuICM.FpqcDescent.exists_descent_of_general_target`:
  for `q : Y' ⟶ Y` affine, flat and surjective, and *arbitrary* target scheme
  `Z`, every `g : Y' ⟶ Z` with
  `pullback.fst q q ≫ g = pullback.snd q q ≫ g` descends uniquely along `q`.

This is a genuine theorem of the repository (no external hypothesis, no
affineness on the target, no separatedness).  It is the workhorse of the whole
round: every morphism out of the contracted product produced in 6E is obtained
from it.

**Reused as such.**  Round 6E only wraps it for the slice category:
`RequestProject/Crystalline/OverSchemeDescent.lean` defines
`VasiuICM.IsOverCover` (a morphism of `Over S` whose underlying scheme morphism
is affine, flat and surjective) and proves

* `IsOverCover.epi`, `IsOverCover.eq_of_comp_eq` — the cover is an epimorphism
  in `Over S`;
* `IsOverCover.descend` — the descent statement above, phrased in `Over S`
  with the *point-wise* cocycle hypothesis actually used downstream;
* `IsOverCover.baseChange`, `.comp`, `.tensor`, `.id` — stability properties,
  needed to descend morphisms out of `Q ⊗ Q` (group law) and out of
  `Q ⊗ Q ⊗ Q`.

### 1.2 Group objects in `Over S` and the extension API

* `VasiuICM.CommGroupSchemeOver`, `VasiuICM.CommGroupSchemeOver.ofOverComm`,
  the `MonObj` / `GrpObj` / `IsCommMonObj` layer and `IsMonHom`;
* the round-6D layer
  `Va3.Dieudonne.Messing.LocallyFreeVectorGroup`,
  `LocallyFreeVectorGroupHom`,
  `VectorExtensionByGroup`, `IsMorphismOverLF`, `ExtVecClassLF`,
  `IsExtensionPushoutLF`, `extVecMapLF`,
  `ExtVecRepresentationLocallyFree`,
  `VectorExtensionPushoutRepresentabilityLocallyFree`;
* `Va3.Dieudonne.Messing.MessingVectorExtension` with its kernel universal
  property, which is exactly the interface the new object has to satisfy.

**Reused as such**: the round produces a `VectorExtensionByGroup A V` and an
`IsExtensionPushoutLF` proof against these unchanged definitions; no public
semantics were touched.

### 1.3 Cartesian/monoidal machinery of `Over S`

`CartesianMonoidalCategory` on `Over S` gives the actual fibre product
`E ×_S V = X.E.overObj ⊗ V.toGroup.overObj` used as the prequotient, together
with `lift`, `fst`, `snd`, `tensorHom` and their extensionality lemmas.  This is
Mathlib infrastructure already used throughout the repository and it is what
makes the "point-wise" formulation (`∀ Z, Z ⟶ –`) of the action, the cocycle
and the group axioms possible without any pointwise scheme-theoretic argument.

---

## 2. Infrastructure that is only for finite constant groups

The following cannot be reused unchanged, because their hypotheses genuinely
require a **finite constant** group (or an affine model with a finite group of
ring automorphisms), whereas `K` here is a locally free vector group, which is
neither finite nor étale:

* `RequestProject/Concrete/AffineFiniteGroupQuotient.lean`
  (`VasiuICM.FiniteGroupQuotient.quotientScheme`, `quotientProj`,
  `IsAffineTargetQuotient`, `isAffineTargetQuotient_quotientProj`, …): the
  quotient is built as `Spec` of the ring of invariants of a **finite** group
  `Γ` acting on an affine model, and the universal property uses finiteness
  (orbit polynomials, `FiniteGroupInvariants.lean`).
* `RequestProject/Concrete/FpqcFiniteGroupTorsor.lean`
  (`IsFpqcFiniteGroupTorsor`, `IsFpqcFreeQuotientAction`, …): the torsor
  condition is stated through the **finite** group `Γ` and yields étaleness /
  formal smoothness statements which are specific to that case.
* `RequestProject/Concrete/GlobalFpqcTorsorQuotient.lean`
  (`IsGlobalFpqcTorsor`, `isFiniteLevelQuotient_of_isGlobalFpqcTorsor`): the
  torsor property is encoded as *joint epimorphicity of the finite family of
  graph sections* `(1, ρ γ) : M ⟶ M ×_Q M`, `γ ∈ H`, `H ≤ Γ` finite.  A vector
  group has no such finite family of sections, so this statement is not
  applicable, even though the *proof pattern* (cocycle + general-target
  descent) is exactly the right one.
* `RequestProject/Concrete/FiniteGroupQuotientTorsor.lean`,
  `FiniteLevelAffineQuotientAdapter.lean`, `FpqcFiniteEtaleTransition.lean`:
  same restriction.

**Conclusion of this item.**  The finite-group quotient layer supplies the
*shape* of the argument but none of its statements.  Round 6E therefore restates
the torsor property in the only form available for a vector group: a
functor-of-points translation clause
(`ContractedProductQuotient.exists_translation`) rather than a finite family of
graph sections.  The hostile-audit guards in
`RequestProject/Audit/VectorExtensionContractedProductGuards.lean` fail the
build if any finite-group torsor/quotient declaration ever enters the dependency
closure of the new construction (guard 3).

---

## 3. The smallest genuinely missing theorem

Mathlib (at the pinned commit) and this repository both descend **morphisms**
along an affine faithfully flat cover, but neither descends **objects**: there
is no effectivity theorem for fpqc/fppf descent data, and no construction of a
quotient of a scheme by a free action of a non-finite flat group scheme.

The smallest input that is genuinely missing, isolated as a structure rather
than as an axiom or as the desired conclusion, is:

```lean
structure ContractedProductQuotient (X : VectorExtensionByGroup A K)
    (φ : LocallyFreeVectorGroupHom K V) where
  Q : Over S                                        -- actual scheme over S
  q : X.prequotient V ⟶ Q                           -- actual morphism
  isCover : IsOverCover q                           -- affine, flat, surjective
  invariant : ∀ {Z} (k : Z ⟶ K.toGroup.overObj) (p : Z ⟶ X.prequotient V),
      X.actPt φ k p ≫ q = p ≫ q
  exists_translation : ∀ {Z} (p₁ p₂ : Z ⟶ X.prequotient V), p₁ ≫ q = p₂ ≫ q →
      ∃ k : Z ⟶ K.toGroup.overObj, X.actPt φ k p₁ = p₂
```

i.e. *the prequotient `E ×_S V` admits an actual quotient scheme by the free
antidiagonal `K`-action, and the quotient map is an fpqc cover*.  This is the
effectivity statement, stated for exactly the one affine torsor needed, and it
exposes the actual cover, the actual object, the actual descent datum
(invariance) and the actual comparison (translation).  It says nothing about
pushouts, extensions, group laws or kernels — guard 2 enforces this at the level
of the elaborated type.

Two auxiliary, purely fppf-theoretic facts are collected in
`ContractedProductQuotient.Inputs` (all of them statements *about the cover*,
none about the pushout):

* `q_lfp`, `V_flat`, `V_lfp`: the cover is locally of finite presentation and
  `V → S` is flat and locally of finite presentation;
* `flatDescent`, `lfpDescent`: flatness (Stacks 02VL) and local finite
  presentation (Stacks 02VM) are fppf-local on the source — general statements,
  absent from the pinned Mathlib, carried as hypotheses.

Everything else in the round is **proved**.

---

## 4. The implementation route chosen

No general quotient-by-group-action framework was built; the audit above shows
that only the single effectivity input of §3 is missing, so the route is:

1. **Torsor difference** (`VectorExtensionContractedProduct.lean`).
   From the extension `0 → K → E → A → 0` construct
   `X.torsorDiff : (E ×_A E) ⟶ K` via the kernel universal property
   (`existsUnique_liftKer`), prove its additivity, and prove the comparison
   isomorphism `E ×_A E ≅ K ×_S E` (`torsorCompare`, `isIso_torsorCompare`).
   This is done with actual group-scheme operations, not a new opaque `Prop`.

2. **`V`-valued cocycle.**  Push the difference through `φ` (`cocycleV`) and
   prove the cocycle identity over `E ×_A E ×_A E` from additivity of
   `torsorDiff` and the homomorphism property of `φ.overHom` only — the cocycle law is proved, not assumed.

3. **Prequotient and antidiagonal action.**  `X.prequotient V = E ×_S V`
   (an actual object of `Over S`) with the actual antidiagonal action
   `actPt φ k (e, v) = (e + i k, v - φ k)`, together with
   `actPt_one`, `actPt_actPt`, `actPt_eq_self_iff` (freeness),
   `actPt_comp_projA`, `actPt_mul`, `actPt_inv`.

4. **Quotient input** (§3 above) and descent of morphisms out of `Q`, `Q ⊗ Q`,
   `Q ⊗ Q ⊗ Q` via `IsOverCover.descend`, `.tensor`, `.baseChange`.

5. **Descended group law** (`VectorExtensionContractedProductDescent.lean`):
   `mulQ`, `oneQ`, `invQ`, then `monObj`, `grpObj`, `isCommMonObj` and
   `group : CommGroupSchemeOver S`.  All group axioms are obtained by descent
   uniqueness (`eq_of_comp_eq` against the cover), never by pointwise
   calculation.

6. **Projection, inclusion, canonical map**: `projQ : Q ⟶ A`,
   `inclV : V ⟶ Q`, `u : E ⟶ Q` (locally `e ↦ [e, 0]`), each a homomorphism,
   with `inclK_comp_u : X.inclK ≫ u = φ.overHom ≫ inclV`.

7. **Kernel identification**: `existsUnique_liftV` proves that `V` is the
   actual categorical kernel of `projQ`, so the object packages as an actual
   `MessingVectorExtension` and then as `VectorExtensionByGroup A V` with
   `ker = V.toGroup` definitionally.

8. **Universal property**: `isExtensionPushoutLF_u` proves
   `IsExtensionPushoutLF φ X (D.extension I) D.u` — the extension-pushout
   universal property of round 6D, not a bare quotient universal property; the
   comparison map into a target extension is obtained by descending the map
   defined on `E ×_S V` and is unique by descent uniqueness.

9. **Boundary discharge**:
   `vectorExtensionPushoutRepresentabilityLocallyFree (hQ : ContractedProductQuotients A) :
   VectorExtensionPushoutRepresentabilityLocallyFree A`, reconnected to
   `extVecMapLF` (`extVecMapLF_extClassLF_contractedProduct`) and to
   `ExtVecRepresentationLocallyFree`
   (`extVecRepresentationLocallyFree_contractedProduct`) with unchanged public
   semantics, and specialized back to the finite-free theory through the
   existing 6D adapter (`vectorExtensionPushoutRepresentability_of_contractedProduct`),
   so that no second geometric construction exists for free vector groups.

### Honest scope statement

The pushout boundary is **reduced, not removed**: after this round the only
remaining input on the locally-free pushout path is the effectivity statement
`ContractedProductQuotients A` of §3 together with the two Stacks
02VL/02VM fppf-local-on-source facts.  Every other ingredient — group law,
projection, inclusion, kernel identification, canonical map, pushout universal
property — is a theorem of the repository, with no `sorry`, no new `axiom`, and
no dependency beyond `propext`, `Classical.choice`, `Quot.sound`.
