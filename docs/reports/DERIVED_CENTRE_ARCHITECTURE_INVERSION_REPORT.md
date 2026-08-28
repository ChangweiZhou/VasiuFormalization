# Derived-centre architecture inversion (Job A)

Date: 2026-08-15.
Cluster: `VasiuICM.DerivedCentreGeometry` and the Vasiu Lemma 3.1.6 endpoint.
Files touched:

* `RequestProject/Concrete/AffineGroupDirectProduct.lean` (new)
* `RequestProject/Concrete/AffineGroupMorphismProperties.lean` (new)
* `RequestProject/Conditional/DerivedCentreReductivity.lean` (rewritten)
* `RequestProject/Audit/TrivialMoonenModel.lean` (derived-centre section replaced)
* `RequestProject/Audit/Registry.lean`, `RequestProject/Audit/SourceTypeCensus.lean`,
  `GLOBAL_SOURCE_TYPE_CENSUS.md` §11 (classification updated)

Nothing in the AE.3/GL cone was modified.

## 1. The source clause, read from the primary text

`Va3_src/Va3_2003.tex`, Lemma 3.1.6 (and its proof, lines 1291–1300):

> Let `R` be an integral domain, faithfully flat over `ℤ_(p)`.  Let `M` be a
> free `R`-module of finite rank.  Let `G⁰` be a reductive subgroup of the
> generic fibre of `GL(M)` such that the Zariski closures of `G^{0,der}` and of
> the connected component `T` of the origin of `Z(G⁰)` in `GL(M)` are both
> reductive group schemes over `R`.  Then the Zariski closure of `G⁰` in
> `GL(M)` is a reductive group scheme over `R`.

Proof steps actually used by the source:

1. `C := G^{0,der} ∩ T`; its Zariski closure `C_R` is a finite flat subgroup of
   `T_R` and of `G_R^{0,der}` (étale-local argument, split tori, characters of
   `T_R^2 = T_R × T_R^1`, zero-dimensional generic fibres kill the torus part).
2. `G_R^1 := (T_R × G_R^{0,der})/C_R` is reductive, being an extension of
   `T_R/C_R` by `G_R^{0,der}`.
3. The canonical `q : G_R^1 → G_R^0` is proper and fibrewise a closed
   embedding (Vasiu 3.1.2.1 c) and 3.1.2.2 3)), hence — by noetherian
   reduction, finiteness and Nakayama — a closed embedding.
4. By definition of `G_R^0` as a Zariski closure, `q` is an isomorphism; hence
   `G_R^0` is reductive.

Steps 1 (character half), 2, 3 (properness/fibrewise input) are imported
standard results; step 4 is elementary given step 3.

## 2. Clause-by-clause inversion table

| source clause | old semantic field | new actual carrier | status |
| --- | --- | --- | --- |
| `R` integral domain faithfully flat over `ℤ_(p)` | *absent* (no base at all) | `DerivedCentreBase`: `CommRing R`, `IsDomain R`, `Algebra (IntLocalizedAt p hp) R`, `Module.FaithfullyFlat (IntLocalizedAt p hp) R` | constructed, `TYPE_EXACT`; inhabited by `DerivedCentreBase.localizedIntegers` |
| `GL(M)` | `GroupScheme : Type uG` | `ambient : AffineGroupHopf.{u,v} B.R` | actual represented group; the *identification with `GL(M)`* is not claimed |
| `G_R^0`, `G_R^{0,der}`, `T_R` (Zariski closures) | three elements of a bare type | three `ambient.ClosedSubgroup` (actual Hopf ideals of `O(ambient)`) | actual |
| morphisms | `Morphism : GroupScheme → GroupScheme → Type uG` | `AffineGroupHopf.Hom` (actual bialgebra maps of coordinate algebras) | actual |
| `T_R × G_R^{0,der}` | `product : GroupScheme → GroupScheme → GroupScheme` | **constructed** `AffineGroupHopf.directProduct` (coordinate algebra `O(T_R) ⊗ O(G_R^{0,der})`, Hopf structure and finite type proved), with constructed projections and the proved point-level isomorphism `(G × H)(A) ≃* G(A) × H(A)` | constructed |
| `C_R ⊆ T_R × G_R^{0,der}` | `FiniteFlatCentralSubgroup : GroupScheme → GroupScheme → Prop` | `centralKernel : (directProduct …).ClosedSubgroup` | actual |
| `C_R` is central | part of the same detached predicate | `ClosedSubgroup.IsCentral`: for every commutative `R`-algebra `A`, every `A`-point of `C_R` commutes with every `A`-point of the product | **defined**, not assumed vocabulary |
| `C_R` is finite flat | part of the same detached predicate | `Module.Finite R O(C_R)` and `Module.Flat R O(C_R)` | actual Mathlib properties of the actual coordinate algebra |
| kernel | *absent* | constructed `AffineGroupHopf.Hom.kernel` (with the proved point criterion `g ∈ ker φ ↔ φ(g) = 1`) | constructed |
| `(…)/C_R` | `quotient : GroupScheme → GroupScheme → GroupScheme` (a faked quotient) | `IsCentralQuotient N π`: the supplied `π : G → Q` satisfies `Hom.kernel π = N` **and** `O(Q) ↪ O(G)` | actual conditions; existence of the quotient is *not* claimed |
| `q` proper | `Proper` on a bare morphism | `IsProper` on an actual `AffineGroupHopf.Hom` | external boundary, correctly indexed |
| each fibre of `q` a closed embedding | `FibrewiseClosedImmersion` | `IsFibrewiseClosedImmersion` on an actual morphism | external boundary |
| `q` a closed embedding | `FiniteClosedImmersion : Prop` | `Hom.IsClosedImmersion φ := Function.Surjective φ♯` | **defined**; the external theorem now has to *produce* an actual surjection |
| minimality of the schematic closure | `SameGenericImage : Prop` | `Hom.IsSchematicallyDominant φ := Function.Injective φ♯` | **defined** |
| `q` an isomorphism | `Isomorphism : Prop` (did not imply invertibility) | `Hom.IsIsomorphism φ := Function.Bijective φ♯`, with `IsIsomorphism.inv` (an actual inverse morphism, `comp_inv`/`inv_comp` proved) and `IsIsomorphism.pointsMulEquiv` | **defined and proved from the previous two** |
| finite character cokernel ⇒ finite flat kernel | `CharacterKernelIsIntersection` on bare objects | `IsCharacterKernel N F` — actual closed subgroup `N`, actual `SplitTorusCharacterMap F`; the external theorem concludes actual `Module.Finite`/`Module.Flat` | external boundary, correctly indexed |
| reductivity | `Reductive : GroupScheme → Prop` | `IsReductive : AffineGroupHopf B.R → Prop` | external boundary on an actual represented group |
| fppf surjectivity of the quotient map | folded into `IsCentralQuotient` | `IsFppfSurjective` on the actual morphism | external boundary, isolated |
| central isogeny | `IsCentralQuotient` (detached triple) | `DerivedCentreGeometry.IsCentralIsogeny φ := φ.HasCentralFiniteFlatKernel ∧ Γ.IsFppfSurjective φ`, all about the actual `φ` | actual + one external half |

## 3. What is now proved rather than assumed

* `AffineGroupHopf.directProduct` is an actual affine group (Hopf structure from
  Mathlib's tensor-product instance; `Algebra.FiniteType` proved), and
  `pointsDirectProductEquiv` proves it represents the product functor.
* `directProductFst/Snd_coord_injective`: the projections of a product are
  schematically dominant (the retraction is "evaluate the other factor at the
  identity section", i.e. its counit).
* `Hom.isIsomorphism_of_isClosedImmersion_of_isSchematicallyDominant`: **step 4
  of the source proof**.
* `Hom.IsIsomorphism.inv`, `comp_inv`, `inv_comp`, `pointsMulEquiv`: an
  isomorphism is invertible, as a morphism and on `A`-points.
* `Hom.IsClosedImmersion.pointsMap_injective`: a closed immersion is injective
  on `A`-points for every `A`.
* `ClosedSubgroup.trivialSubgroupCoordEquiv`: the coordinate algebra of the
  trivial closed subgroup is the base ring, hence `IsFiniteOverBase` and
  `IsFlatOverBase` hold for it — the finite-flatness conditions are inhabited.
* `Lemma316Data.centralKernel_isFinite` / `_isFlat`: finiteness and flatness of
  `C_R` are *derived* from the verified character-cokernel theorem plus the one
  diagonalizable-kernel interface, not assumed.
* `Lemma316Data.canonicalMap_isClosedImmersion`, `canonicalMap_isIsomorphism`,
  `canonicalMap_pointsMulEquiv`.

## 4. The constructed theorem

```lean
theorem vasiu_lemma_3_1_6 {B : DerivedCentreBase}
    (Γ : DerivedCentreGeometry B)
    (Hdiag : SplitTorusCharacterMap.DiagonalizableKernelTheorem)
    (H : Γ.StandardTheorems Hdiag) (D : Γ.Lemma316Data Hdiag) :
    Γ.IsReductive D.totalClosure.toAffineGroup
```

Its hypotheses genuinely consume represented groups, represented morphisms and
actual closed subgroups.  Classification: **TYPE_FAITHFUL_BLUEPRINT**.  It is
*not* promoted to TYPE_EXACT: reductivity, properness, the fibrewise criterion,
fppf surjectivity, existence of the quotient group scheme, and Vasiu 3.1.2.1 c)
/ 3.1.2.2 3) remain external.

## 5. Negative model / regression

* The former all-`PUnit`/all-`True` model of this cluster no longer exists and
  cannot be rewritten: the fields it selected are gone.  Two checked fixtures in
  `DerivedCentreReductivity.lean` record that
  `VasiuICM.DerivedCentreGeometry.GroupScheme` and
  `VasiuICM.DerivedCentreGeometry.quotient` are unknown constants.
* `RepresentedModel` (same file) instantiates the repaired carrier through
  actual Hopf objects: base `ℤ_(2)`, the trivial affine group `Spec R`, an
  actual closed subgroup, the constructed product, the constructed projection
  (proved to be an actual closed immersion in that model, i.e. a genuine
  surjection of coordinate algebras), the constructed trivial subgroup with its
  proved finite flatness, and the proved dominance of the projection.
* `Moonenv.TrivialModel.trivialModel_derivedCentre_endpoint` now points at that
  represented model; the endpoint stays classified `blueprint`, because
  reductivity is still an interpreted word.

## 6. Remaining boundary (Target M work for this cluster)

1. `GL(M)` for an actual free `R`-module `M`, and the Zariski/schematic closure
   of a generic subgroup inside it, as actual constructions (the ambient group
   and the three closures are currently supplied).
2. Existence of the quotient `G/N` by a finite flat central closed subgroup —
   the missing half of `IsCentralQuotient`, together with `IsFppfSurjective`.
3. Reductivity of affine group schemes, and reductivity of the central quotient
   of `T_R × G_R^{0,der}` (source step 2).
4. Properness and the fibrewise closed-immersion criterion for the canonical
   map (Vasiu 3.1.2.1 c), 3.1.2.2 3)), whose exact statements are still not
   available in the archived sources.
5. The translation from a finite character cokernel to an actual finite flat
   diagonalizable kernel subgroup (`IsCharacterKernel` + the interface in
   `SplitTorusCharacterKernel`).
6. The étale-local reduction of step 1 (passing to a reduced local base and
   splitting the tori).

## 7. Build status at checkpoint A

`lake build` succeeded for
`RequestProject.Concrete.AffineGroupDirectProduct`,
`RequestProject.Concrete.AffineGroupMorphismProperties`,
`RequestProject.Conditional.DerivedCentreReductivity`,
`RequestProject.MoonenDerivedCentreCore`,
`RequestProject.Audit.TrivialMoonenModel`,
`RequestProject.Audit.Registry`, `RequestProject.Audit.SourceTypeCensus` and
`RequestProject.Audit.GateTests`.  No `sorry`, no `axiom`, no
`@[implemented_by]`, no `unsafe` was introduced; the endpoint's axiom set is
`[propext, Classical.choice, Quot.sound]`.
