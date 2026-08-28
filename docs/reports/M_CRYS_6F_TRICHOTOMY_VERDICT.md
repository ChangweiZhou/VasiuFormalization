# M-CRYS 6F, §9 — the exact final trichotomy

**Verdict: Case B.**

```text
ExtVecRepresentationLocallyFree
+ pushout existence (proved in 6E from the contracted product)
+ Hom(A, V) = 0   — equivalently, geometric constancy of morphisms A → V
⟹ IsUniversalMessingVectorExtension
```

Case A is *not* reached, because the pinned library contains no theorem giving
`f_*O_A = O_S` (or any statement implying that a morphism from a proper scheme with
geometrically connected fibres into an affine-over-the-base scheme is constant).

Case C is **rejected**: no residual rigidity statement about the total space `E` of the
extension is needed.  Everything between representability and universality is formalized.

## What Lean actually proves

| step of the brief | Lean declaration | status |
|---|---|---|
| §2 short five | `Va3.Dieudonne.Messing.extensionShortFiveLemmaLocallyFree` | **proved**, no hypotheses |
| §3 extension morphism ⇒ pushout | `isoByLF_pushout_of_hom`, `extVecMapLF_kerVectorGroupHomLF` | **proved** |
| §4 equality of kernel maps | `kerVectorGroupHomLF_eq_of_extVecRepresentationLocallyFree` | **proved**, from injectivity of the representation |
| §5 difference morphism | `diffHom`, `mul_diffHom_comp_inclK`, `isMonHom_diffHom`, `inclK_comp_diffHom` | **proved** |
| §6 descent through `E → A` | `descendHom_of_trivial_on_kernel`, `descendedHom`, `proj_comp_descendedHom`, `isMonHom_descendedHom` | **proved** |
| §7 `Hom(A, V) = 0` | `AbelianToLocallyFreeVectorGroupHomZero`, `ProperConstancyIntoVectorGroups`, `abelianToLocallyFreeVectorGroupHomZero_of_constancy` | reduced to a **group-free geometric input** (Case B) |
| §8 universality without rigidity | `hom_unique_of_extVecRepresentationLocallyFree`, `isUniversal_of_extVecRepresentationLocallyFree'`, `isUniversal_of_extVecRepresentationLocallyFree_of_constancy` | **proved** |
| §10 corrected boundary | `MazurMessingRepresentabilityTheoremLocallyFree'`, `MazurMessingRepresentabilityTheoremLocallyFree.to_6F`, `messingUniversalVectorExtensionExists_of_representabilityLocallyFree'` | **proved / restated without rigidity** |
| §11 converse | `extVecRepresentationLocallyFree_of_isUniversal'`, `isUniversal_iff_extVecRepresentationLocallyFree` | **proved**, short five discharged |

## The exact residual statement

```lean
def ProperConstancyIntoVectorGroups (A : CommGroupSchemeOver S) : Prop :=
  ∀ (V : LocallyFreeVectorGroup S) (h : A.overObj ⟶ V.toGroup.overObj),
    ∃ σ : (𝟙_ (Over S)) ⟶ V.toGroup.overObj, h = toUnit A.overObj ≫ σ
```

It mentions no extension, no total space, no pushout, no universal property and no group
homomorphism condition.  Its classical justification is recorded in
`ABELIAN_TO_VECTOR_GROUP_HOM_ZERO_AUDIT.md`.

## Why the previous blanket hypothesis is strictly stronger

Round 6D assumed

```lean
VectorExtensionHomRigidityLocallyFree U  :  Hom(U.E, V) = 0 for every locally free V.
```

By §§5–7 of this round,

```text
Hom(A, V) = 0  ⟹  ( d : E → V with d|_K = 0  ⟹  d = 0 )   -- hom_eq_one_of_inclK_comp_eq_one
```

and, in the other direction, the round-6D hypothesis **implies** the round-6F input:
this is the proved
`abelianToLocallyFreeVectorGroupHomZero_of_rigidityLF`, since `E → A` is an fppf cover,
hence an epimorphism, so precomposition `Hom(A, V) → Hom(E, V)` is injective.  The
round-6D hypothesis therefore contains, on top of the round-6F input, the vanishing of
the part of `Hom(E, V)` restricting nontrivially to `K` — which is exactly what §§3–6
now derive instead of assuming.  Hence the elimination is a genuine strengthening of the theorem,
not a renaming.

## Dependency separation of the two directions

* **Forward** (representability ⇒ universality): pushout existence, short five lemma,
  fppf morphism descent, torsor differences, and `Hom(A, V) = 0`.
* **Converse** (universality ⇒ representability): pushout existence and the short five
  lemma only.  It does **not** depend on `Hom(A, V) = 0`.

Both closures are checked mechanically in
`RequestProject/Audit/VectorExtensionDifferenceDescentGuards.lean`; every headline
theorem depends only on `propext`, `Classical.choice`, `Quot.sound`.
