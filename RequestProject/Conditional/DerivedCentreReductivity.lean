import RequestProject.Verified.SplitTorusCharacterKernel
import RequestProject.Concrete.AffineGroupMorphismProperties
import RequestProject.Concrete.ReductiveGroupScheme
import RequestProject.Concrete.LocalizedIntegers

/-!
# Vasiu Lemma 3.1.6: derived group plus connected centre

## The source clause

Vasiu, *Integral canonical models of Shimura varieties of preabelian type*
(arXiv `math/0307098`), Lemma 3.1.6:

> Let `R` be an integral domain, faithfully flat over `ℤ_(p)`.  Let `M` be a
> free `R`-module of finite rank.  Let `G⁰` be a reductive subgroup of the
> generic fibre of `GL(M)` such that the Zariski closures of `G^{0,der}` and of
> the connected component `T` of the origin of `Z(G⁰)` in `GL(M)` are both
> reductive group schemes over `R`.  Then the Zariski closure of `G⁰` in
> `GL(M)` is a reductive group scheme over `R`.

The proof forms `C_R`, the closure of `C = G^{0,der} ∩ T`, shows it is a finite
flat subgroup (via characters of the split torus `T_R × T_R^1`), forms the
quotient `G_R^1 := (T_R × G_R^{0,der})/C_R`, and identifies the canonical
homomorphism `q : G_R^1 → G_R^0` with an isomorphism using properness, the
fibrewise closed-immersion criterion and minimality of the schematic closure.

## Architecture of this file (2026-08-15 inversion)

The previous version of this file modelled the whole of Vasiu 3.1.6 by an
abstract structure `DerivedCentreGeometry` carrying a bare type `GroupScheme`,
a bare `Morphism` family and caller-chosen predicates `Reductive`,
`FiniteFlatCentralSubgroup`, `Proper`, `Isomorphism`, `IsCentralQuotient`, …,
together with caller-chosen operations `product` and `quotient`.  That was a
detached semantic predicate architecture: nothing in it referred to a group
scheme, and in particular `Isomorphism f` did not imply that `f` is invertible.

Everything that can be an actual object now is one:

| source object | carrier used here |
|---|---|
| the base `R`, faithfully flat over `ℤ_(p)` | `DerivedCentreBase`: an actual `CommRing` + `IsDomain` + `Module.FaithfullyFlat` over `VasiuICM.IntLocalizedAt p` |
| `GL(M)`, `G_R^0`, `G_R^{0,der}`, `T_R` | an actual `VasiuICM.AffineGroupHopf R` and actual `AffineGroupHopf.ClosedSubgroup`s of it |
| `T_R × G_R^{0,der}` | the **constructed** product `AffineGroupHopf.directProduct` |
| `C_R ⊆ T_R × G_R^{0,der}` | an actual closed subgroup, with actual `Module.Finite`/`Module.Flat` coordinate algebra and actual functor-of-points centrality |
| `q`, the quotient map | actual morphisms `AffineGroupHopf.Hom` of represented groups |
| "`q` is a closed immersion" | actual surjectivity of the coordinate map |
| "`q` is an isomorphism" | actual bijectivity of the coordinate map, with the inverse morphism constructed |
| minimality of the schematic closure | actual injectivity of the coordinate map of `q` |
| the character lattice of `T_R × T_R^1` | the verified `SplitTorusCharacterMap` |

What genuinely is not available in the pinned Mathlib, and therefore remains an
explicitly typed external boundary in `DerivedCentreGeometry` below, is:
reductivity, properness, the fibrewise closed-immersion property, fppf
surjectivity, and the translation from a finite character cokernel to finite
flatness of the corresponding kernel subgroup.  Every one of those boundaries
is now *indexed by the actual represented groups, closed subgroups and
morphisms* it speaks about.  The statement `vasiu_lemma_3_1_6` is therefore a
type-faithful blueprint, not a detached predicate calculus; and the last step
of the source proof (schematically dominant closed immersion ⇒ isomorphism) is
now actually proved, as is its consequence for the groups of `A`-points.

The identification of the ambient represented group with `GL(M)` for an actual
free `R`-module `M` is *not* claimed: the ambient group is supplied as an
actual represented affine group.  See
`DERIVED_CENTRE_ARCHITECTURE_INVERSION_REPORT.md`.
-/

namespace VasiuICM

universe u v uX uY

open AffineGroupHopf

/-! ## The base ring of Vasiu Lemma 3.1.6 -/

/-- **The base of Vasiu Lemma 3.1.6**: "let `R` be an integral domain,
faithfully flat over `ℤ_(p)`".

Every field is an actual mathematical object: `p` is an actual prime, the base
is an actual commutative ring which is an actual integral domain, and it is an
actual `Module.FaithfullyFlat` module over the actual localization
`VasiuICM.IntLocalizedAt p` of `ℤ` at `p`.  No caller-chosen predicate
occurs. -/
structure DerivedCentreBase where
  /-- The rational prime `p` of the source clause. -/
  p : ℕ
  /-- `p` is prime. -/
  pPrime : p.Prime
  /-- The base ring `R`. -/
  R : Type u
  /-- `R` is a commutative ring. -/
  commRingR : CommRing R
  /-- `R` is an integral domain, as required by the source clause. -/
  domainR : IsDomain R
  /-- `R` is a `ℤ_(p)`-algebra. -/
  algebraR : Algebra (IntLocalizedAt p pPrime) R
  /-- `R` is faithfully flat over `ℤ_(p)`, as required by the source clause. -/
  faithfullyFlatR : Module.FaithfullyFlat (IntLocalizedAt p pPrime) R

namespace DerivedCentreBase

attribute [instance] commRingR domainR algebraR faithfullyFlatR

/-- **The base of Vasiu Lemma 3.1.6 is inhabited**: `R = ℤ_(p)` itself is an
integral domain faithfully flat over `ℤ_(p)`.  Anti-vacuity witness for
`DerivedCentreBase`. -/
noncomputable def localizedIntegers (p : ℕ) (hp : p.Prime) : DerivedCentreBase.{0} where
  p := p
  pPrime := hp
  R := IntLocalizedAt p hp
  commRingR := inferInstance
  domainR :=
    IsLocalization.isDomain_localization
      (fun _ hx => mem_nonZeroDivisors_of_ne_zero (intPrimeCompl_ne_zero hp hx))
  algebraR := Algebra.id _
  faithfullyFlatR := inferInstance

end DerivedCentreBase

/-! ## The external group-scheme boundary -/

/-- **The external group-scheme vocabulary of Vasiu Lemma 3.1.6.**

These are exactly the notions of the source proof that the pinned Mathlib
cannot express and that this repository has not constructed: reductivity of an
affine group scheme, properness and the fibrewise closed-immersion property of
a morphism, fppf surjectivity, and the passage from a character-lattice
description to a kernel subgroup.

Each of them is a predicate **on actual objects**: on an actual represented
group `VasiuICM.AffineGroupHopf B.R`, on an actual morphism of such groups, or
on an actual closed subgroup together with the actual character map of the
source.  There is no bare type, no bare morphism family and no operation
producing groups out of nothing: products and kernels are constructed, and
closed immersions, dominance and isomorphisms are *defined* in
`RequestProject/Concrete/AffineGroupMorphismProperties.lean` rather than named
here. -/
structure DerivedCentreGeometry (B : DerivedCentreBase.{u}) where
  /-- "`φ` is a proper morphism" for an actual morphism of represented affine
  groups.  In the source this is one of the two conclusions of 3.1.2.1 c) and
  3.1.2.2 3) about the canonical map `q`. -/
  IsProper : {G H : AffineGroupHopf.{u, v} B.R} → AffineGroupHopf.Hom G H → Prop
  /-- "every fibre of `φ` is a closed embedding", for an actual morphism. -/
  IsFibrewiseClosedImmersion :
    {G H : AffineGroupHopf.{u, v} B.R} → AffineGroupHopf.Hom G H → Prop
  /-- "the closed subgroup `N ⊆ G` is the kernel of the diagonalizable
  representation with character map `F`".  Both arguments are actual: `N` is an
  actual closed subgroup of an actual represented group, and `F` is the actual
  character-lattice map of `RequestProject/Verified/SplitTorusCharacterKernel`. -/
  IsCharacterKernel :
    {G : AffineGroupHopf.{u, v} B.R} → G.ClosedSubgroup → SplitTorusCharacterMap.{uX, uY} → Prop

namespace DerivedCentreGeometry

variable {B : DerivedCentreBase.{u}}

/-- **`Q` realizes the quotient of `G` by the closed subgroup `N`, as far as
that is actually expressible.**

Both conditions are actual statements about the actual morphism `π : G → Q`:

* the constructed kernel closed subgroup `Hom.kernel π` *equals* `N`;
* the coordinate map `O(Q) → O(G)` is injective, i.e. `π` is schematically
  dominant — the invariant-functions half of a quotient presentation.

The remaining half of "quotient", namely fppf surjectivity of `π`, is carried
separately by the actual predicate `AffineGroupHopf.Hom.IsFppfSurjective`, again
about the actual `π`.  This structure therefore never fakes a quotient group
scheme: it constrains the supplied `Q` and `π` by actual conditions. -/
abbrev IsCentralQuotient {G Q : AffineGroupHopf.{u, v} B.R}
    (N : G.ClosedSubgroup) (π : AffineGroupHopf.Hom G Q) : Prop :=
  AffineGroupHopf.Hom.IsCentralQuotientPresentation N π

/-! ## The source data -/

/-- **The data of Vasiu Lemma 3.1.6, on actual represented carriers.**

`ambient` plays the role of `GL(M)`; `totalClosure`, `derivedClosure` and
`centreClosure` are the Zariski closures `G_R^0`, `G_R^{0,der}` and `T_R`, as
actual closed subgroups of it.  `productGroup` is *constructed* as the actual
product `T_R × G_R^{0,der}` and is not a field.  `centralKernel` is `C_R`, an
actual closed subgroup of that actual product, whose centrality is the actual
functor-of-points condition.  `quotientGroup`, `quotientMap` and `canonicalMap`
are actual represented groups and actual morphisms, constrained by the actual
conditions of `IsCentralQuotient` and by the two external properties of the
source (properness and the fibrewise closed-immersion property of `q`).

`canonicalSchematicallyDominant` is the actual content of "`G_R^0` is *the
Zariski closure* of `G⁰`, and `q` is an isomorphism over the generic fibre":
minimality of the schematic closure says exactly that no nonzero function on
`G_R^0` pulls back to `0`. -/
structure Lemma316Data (Γ : DerivedCentreGeometry.{u, v} B)
    (Hdiag : SplitTorusCharacterMap.DiagonalizableKernelTheorem) where
  /-- The ambient represented affine group; in the source, `GL(M)`. -/
  ambient : AffineGroupHopf.{u, v} B.R
  /-- `G_R^0`, the Zariski closure of the generic reductive group. -/
  totalClosure : ambient.ClosedSubgroup
  /-- `G_R^{0,der}`, the Zariski closure of the derived group. -/
  derivedClosure : ambient.ClosedSubgroup
  /-- `T_R`, the Zariski closure of the connected centre. -/
  centreClosure : ambient.ClosedSubgroup
  /-- Source hypothesis: the closure of the derived group is reductive (formalized
  as the weak root-generation predicate `IsReductive`). -/
  derivedReductive : AffineGroupHopf.IsReductive derivedClosure.toAffineGroup
  /-- Source hypothesis: the closure of the connected centre is reductive
  (formalized as the weak root-generation predicate `IsReductive`). -/
  centreReductive : AffineGroupHopf.IsReductive centreClosure.toAffineGroup
  /-- `C_R`, an actual closed subgroup of the actual product
  `T_R × G_R^{0,der}`. -/
  centralKernel :
    (AffineGroupHopf.directProduct centreClosure.toAffineGroup
      derivedClosure.toAffineGroup).ClosedSubgroup
  /-- `C_R` is central: the actual functor-of-points condition. -/
  centralKernelCentral : centralKernel.IsCentral
  /-- The character map of the split torus `T_R × T_R^1` of the source proof. -/
  characterMap : SplitTorusCharacterMap
  /-- The rational full-rank condition, from vanishing of the torus part over
  the codimension-zero points. -/
  characterMapFullRank : characterMap.RationallyFullRank
  /-- `C_R` is the kernel described by that character map. -/
  centralKernelIsCharacterKernel : Γ.IsCharacterKernel centralKernel characterMap
  /-- `G_R^1`, an actual represented affine group. -/
  quotientGroup : AffineGroupHopf.{u, v} B.R
  /-- The actual quotient morphism `T_R × G_R^{0,der} → G_R^1`. -/
  quotientMap :
    AffineGroupHopf.Hom
      (AffineGroupHopf.directProduct centreClosure.toAffineGroup
        derivedClosure.toAffineGroup) quotientGroup
  /-- `G_R^1` realizes the quotient by `C_R`: actual kernel equality and actual
  schematic dominance. -/
  quotientIsCentralQuotient : IsCentralQuotient centralKernel quotientMap
  /-- The second half of "quotient": fppf surjectivity of the actual quotient
  morphism, an actual property of its coordinate map. -/
  quotientMapFppfSurjective : quotientMap.IsFppfSurjective
  /-- The canonical homomorphism `q : G_R^1 → G_R^0`, an actual morphism of
  actual represented groups. -/
  canonicalMap : AffineGroupHopf.Hom quotientGroup totalClosure.toAffineGroup
  /-- Vasiu 3.1.2.2 3): `q` is proper. -/
  canonicalProper : Γ.IsProper canonicalMap
  /-- Vasiu 3.1.2.1 c): each fibre of `q` is a closed embedding. -/
  canonicalFibrewiseClosedImmersion : Γ.IsFibrewiseClosedImmersion canonicalMap
  /-- Minimality of the schematic closure, in actual form: the coordinate map
  of `q` is injective. -/
  canonicalSchematicallyDominant : canonicalMap.IsSchematicallyDominant

/-- **The standard group-scheme theorems used by Vasiu Lemma 3.1.6.**

These are the results the source imports and the pinned Mathlib does not have.

Since the `IsReductive` inversion — reductivity is now the actual predicate
`VasiuICM.AffineGroupHopf.IsReductive`, not a caller-selected field — they are
stated **about the actual objects of the given `Lemma316Data`**, and no longer
universally quantified over all represented groups over the base.  The proof of
the lemma uses them only there, so this is the weakest form of the assumption
and the form that an actual model can discharge for actual groups.

The former field `isReductive_of_isIsomorphism` is gone: with reductivity an
actual predicate it is the *proved*
`VasiuICM.AffineGroupHopf.IsReductive.of_isIsomorphism`. -/
structure StandardTheorems (Γ : DerivedCentreGeometry.{u, v} B)
    (Hdiag : SplitTorusCharacterMap.DiagonalizableKernelTheorem)
    (D : Lemma316Data Γ Hdiag) where
  /-- Source step: a diagonalizable kernel with finite character cokernel is a
  finite flat group scheme, for the actual closed subgroup `C_R` of the data. -/
  finiteFlat_of_finite_characterCokernel :
    Γ.IsCharacterKernel D.centralKernel D.characterMap →
      Hdiag.HasFiniteFlatKernel D.characterMap → Finite D.characterMap.characterCokernel →
        D.centralKernel.IsFiniteOverBase ∧ D.centralKernel.IsFlatOverBase
  /-- Source step: `(T_R × G_R^{0,der})/C_R` is reductive, because it is an
  extension of `T_R/C_R` by `G_R^{0,der}`.  Both hypotheses and conclusion are
  the weak (root-generation) predicate `IsReductive`, not SGA 3 reductivity. -/
  quotientReductive :
    AffineGroupHopf.IsReductive D.centreClosure.toAffineGroup →
    AffineGroupHopf.IsReductive D.derivedClosure.toAffineGroup →
    D.centralKernel.IsCentral → D.centralKernel.IsFiniteOverBase →
    D.centralKernel.IsFlatOverBase →
    IsCentralQuotient D.centralKernel D.quotientMap → D.quotientMap.IsFppfSurjective →
      AffineGroupHopf.IsReductive D.quotientGroup
  /-- Source step (noetherian reduction, finiteness, Nakayama): the canonical
  map `q`, being proper and fibrewise a closed embedding, is a closed
  immersion.  The conclusion is the actual surjectivity of its coordinate
  map. -/
  isClosedImmersion_of_isProper_of_isFibrewiseClosedImmersion :
    Γ.IsProper D.canonicalMap → Γ.IsFibrewiseClosedImmersion D.canonicalMap →
      D.canonicalMap.IsClosedImmersion

namespace Lemma316Data

variable {Γ : DerivedCentreGeometry.{u, v} B}
  {Hdiag : SplitTorusCharacterMap.DiagonalizableKernelTheorem}

/-- The actual product group `T_R × G_R^{0,der}` of the source proof,
*constructed* from the two closures rather than supplied. -/
noncomputable def productGroup (D : Lemma316Data Γ Hdiag) : AffineGroupHopf.{u, v} B.R :=
  AffineGroupHopf.directProduct D.centreClosure.toAffineGroup D.derivedClosure.toAffineGroup

/-- **`C_R` is finite over the base.**  Proved, not assumed: rational full rank
gives a finite character cokernel by the verified theorem
`finite_characterCokernel_of_rationallyFullRank`, and the one external
diagonalizable-kernel interface turns that into finiteness of the actual
subgroup `C_R`. -/
theorem centralKernel_isFinite (D : Lemma316Data Γ Hdiag) (H : Γ.StandardTheorems Hdiag D) :
    D.centralKernel.IsFiniteOverBase :=
  (H.finiteFlat_of_finite_characterCokernel
    D.centralKernelIsCharacterKernel
    (D.characterMap.finiteFlatDiagonalizableKernel_of_rationallyFullRank Hdiag
      D.characterMapFullRank)
    (D.characterMap.finite_characterCokernel_of_rationallyFullRank
      D.characterMapFullRank)).1

/-- **`C_R` is flat over the base**, by the same argument as
`centralKernel_isFinite`. -/
theorem centralKernel_isFlat (D : Lemma316Data Γ Hdiag) (H : Γ.StandardTheorems Hdiag D) :
    D.centralKernel.IsFlatOverBase :=
  (H.finiteFlat_of_finite_characterCokernel
    D.centralKernelIsCharacterKernel
    (D.characterMap.finiteFlatDiagonalizableKernel_of_rationallyFullRank Hdiag
      D.characterMapFullRank)
    (D.characterMap.finite_characterCokernel_of_rationallyFullRank
      D.characterMapFullRank)).2

/-- **The canonical map `q : G_R^1 → G_R^0` is a closed immersion.**  This is
the source's "proper + fibrewise closed embedding ⇒ closed embedding" step; the
conclusion is the actual surjectivity of the coordinate map of `q`. -/
theorem canonicalMap_isClosedImmersion (D : Lemma316Data Γ Hdiag)
    (H : Γ.StandardTheorems Hdiag D) : D.canonicalMap.IsClosedImmersion :=
  H.isClosedImmersion_of_isProper_of_isFibrewiseClosedImmersion
    D.canonicalProper D.canonicalFibrewiseClosedImmersion

/-- **The canonical map `q : G_R^1 → G_R^0` is an isomorphism.**

This step of the source proof is *proved* here, not assumed: a closed immersion
whose coordinate map is injective has bijective coordinate map, and
`AffineGroupHopf.Hom.IsIsomorphism.inv` constructs the inverse morphism of
affine groups from that. -/
theorem canonicalMap_isIsomorphism (D : Lemma316Data Γ Hdiag)
    (H : Γ.StandardTheorems Hdiag D) : D.canonicalMap.IsIsomorphism :=
  AffineGroupHopf.Hom.isIsomorphism_of_isClosedImmersion_of_isSchematicallyDominant
    (D.canonicalMap_isClosedImmersion H) D.canonicalSchematicallyDominant

/-- **`G_R^1(A) ≅ G_R^0(A)` for every commutative `R`-algebra `A`.**

The point-level consequence of `canonicalMap_isIsomorphism`; it is proved
mathematics about actual groups of points, and it is what the old caller-chosen
predicate `Isomorphism` could not deliver. -/
noncomputable def canonicalMap_pointsMulEquiv (D : Lemma316Data Γ Hdiag)
    (H : Γ.StandardTheorems Hdiag D) (A : Type v) [CommRing A] [Algebra B.R A] :
    D.quotientGroup.Points A ≃* D.totalClosure.toAffineGroup.Points A :=
  (D.canonicalMap_isIsomorphism H).pointsMulEquiv A

end Lemma316Data

/-- **Vasiu Lemma 3.1.6 (derived group plus connected centre), on represented
carriers.**

If the closures `T_R` and `G_R^{0,der}` of the connected centre and of the
derived group are weakly (root-generation) reductive, then the closure `G_R^0`
of the whole generic reductive group is weakly (root-generation) reductive.
Here "reductive" is the predicate `AffineGroupHopf.IsReductive`, which is only
a weighted root-generation datum, not SGA 3 reductivity.

The proof is the source proof: finiteness and flatness of `C_R` come from the
verified character-cokernel theorem together with the diagonalizable-kernel
interface; the actual product `T_R × G_R^{0,der}` is divided by the actual
central subgroup `C_R`, giving a reductive `G_R^1`; properness and the
fibrewise closed-immersion property make the canonical map a closed immersion;
minimality of the schematic closure makes it *actually* an isomorphism
(`Lemma316Data.canonicalMap_isIsomorphism`, proved here); and reductivity
transports along it.

Classification: TYPE_FAITHFUL_BLUEPRINT.  The groups, subgroups, product,
kernel, closed immersion, dominance and isomorphism are actual; reductivity,
properness, the fibrewise criterion, fppf surjectivity and the
character-kernel translation are external theorems, each indexed by the actual
objects it is about. -/
theorem vasiu_lemma_3_1_6 {B : DerivedCentreBase.{u}}
    (Γ : DerivedCentreGeometry.{u, v} B)
    (Hdiag : SplitTorusCharacterMap.DiagonalizableKernelTheorem)
    (D : Γ.Lemma316Data Hdiag)
    (H : Γ.StandardTheorems Hdiag D) :
    AffineGroupHopf.IsReductive D.totalClosure.toAffineGroup := by
  have hQ : AffineGroupHopf.IsReductive D.quotientGroup :=
    H.quotientReductive D.centreReductive D.derivedReductive
      D.centralKernelCentral (D.centralKernel_isFinite H) (D.centralKernel_isFlat H)
      D.quotientIsCentralQuotient D.quotientMapFppfSurjective
  exact AffineGroupHopf.IsReductive.of_isIsomorphism (D.canonicalMap_isIsomorphism H) hQ

/-! ## A represented model of the repaired carrier

Objective A5 of the inversion: the carrier must be inhabitable through *actual*
Hopf objects, and no longer instantiable by merely selecting predicates on a
`PUnit` "group scheme".  The model below is built from actual represented
groups over the actual base ring `ℤ_(2)`: the trivial affine group `Spec R`,
its closed subgroups, the constructed product, the constructed projection and
the constructed kernel.  The external vocabulary (reductivity, fppf
surjectivity, …) is still interpreted, as it must be for any model of a
blueprint; what has changed is that the geometric carriers can no longer be
faked. -/

namespace RepresentedModel

/-- The base `R = ℤ_(2)`, an actual integral domain faithfully flat over
`ℤ_(2)`. -/
noncomputable def base : DerivedCentreBase.{0} :=
  DerivedCentreBase.localizedIntegers 2 Nat.prime_two

/-- The ambient represented group of the model: the trivial affine group
`Spec R`, an actual `AffineGroupHopf`. -/
noncomputable def ambient : AffineGroupHopf.{0, 0} base.R :=
  AffineGroupHopf.trivial base.R

/-- The closure subgroup used for all three closures of the model: the whole
group, an actual closed subgroup (the zero Hopf ideal). -/
noncomputable def closure : ambient.ClosedSubgroup :=
  AffineGroupHopf.ClosedSubgroup.whole ambient

/-- The represented group underlying that closure. -/
noncomputable def factor : AffineGroupHopf.{0, 0} base.R := closure.toAffineGroup

/-- The actual product `factor × factor`, constructed by
`AffineGroupHopf.directProduct`. -/
noncomputable def productGroup : AffineGroupHopf.{0, 0} base.R :=
  AffineGroupHopf.directProduct factor factor

/-- The first projection of the product, an actual morphism of represented
groups. -/
noncomputable def projection : AffineGroupHopf.Hom productGroup factor :=
  AffineGroupHopf.directProductFst factor factor

theorem algebraMap_factor_surjective :
    Function.Surjective (algebraMap base.R factor.Coord) :=
  AffineGroupHopf.ClosedSubgroup.algebraMap_toAffineGroup_surjective closure
    (fun x => ⟨x, rfl⟩)

theorem subsingleton_productGroup_points (A : Type) [CommRing A] [Algebra base.R A] :
    Subsingleton (productGroup.Points A) :=
  (AffineGroupHopf.pointsDirectProductEquiv (G := factor) (H := factor) (A := A)).toEquiv.subsingleton_congr.mpr
    (by
      have := AffineGroupHopf.ClosedSubgroup.subsingleton_points_of_algebraMap_surjective
        algebraMap_factor_surjective A
      infer_instance)

/-- **The projection is a closed immersion in this model**: since the
coordinate algebra of `factor` is a quotient of the base, the coordinate map
`O(factor) → O(factor) ⊗ O(factor)` is surjective. -/
theorem projection_coord_surjective :
    Function.Surjective (projection : factor.Coord → productGroup.Coord) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul a b =>
      obtain ⟨r, rfl⟩ := algebraMap_factor_surjective a
      obtain ⟨s, rfl⟩ := algebraMap_factor_surjective b
      refine ⟨algebraMap base.R factor.Coord (r * s), ?_⟩
      have hswap : (1 : factor.Coord) ⊗ₜ[base.R] (algebraMap base.R factor.Coord s)
          = (algebraMap base.R factor.Coord s) ⊗ₜ[base.R] (1 : factor.Coord) := by
        rw [Algebra.algebraMap_eq_smul_one s, TensorProduct.tmul_smul,
          ← TensorProduct.smul_tmul']
      calc projection (algebraMap base.R factor.Coord (r * s))
          = (algebraMap base.R factor.Coord (r * s)) ⊗ₜ[base.R] (1 : factor.Coord) :=
            AffineGroupHopf.directProductFst_apply factor factor _
        _ = (algebraMap base.R factor.Coord r * algebraMap base.R factor.Coord s)
              ⊗ₜ[base.R] (1 : factor.Coord) := by rw [map_mul]
        _ = ((algebraMap base.R factor.Coord r) ⊗ₜ[base.R] (1 : factor.Coord))
              * ((algebraMap base.R factor.Coord s) ⊗ₜ[base.R] (1 : factor.Coord)) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        _ = ((algebraMap base.R factor.Coord r) ⊗ₜ[base.R] (1 : factor.Coord))
              * ((1 : factor.Coord) ⊗ₜ[base.R] (algebraMap base.R factor.Coord s)) := by
            rw [hswap]
        _ = (algebraMap base.R factor.Coord r) ⊗ₜ[base.R]
              (algebraMap base.R factor.Coord s) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩

/-- The structure map of the product's coordinate algebra is surjective: both
factors are quotients of the base. -/
theorem algebraMap_productGroup_surjective :
    Function.Surjective (algebraMap base.R productGroup.Coord) := by
  intro x
  obtain ⟨a, rfl⟩ := projection_coord_surjective x
  obtain ⟨r, rfl⟩ := algebraMap_factor_surjective a
  exact ⟨r, (projection : factor.Coord →ₐ[base.R] productGroup.Coord).commutes r⟩

/-- **The model's groups are weakly (root-generation) reductive.**  `factor` is a form of the
trivial group over `R`: its structure map is surjective, so it carries the
rank-zero split reductive datum with an empty root set. -/
theorem factor_isReductive : AffineGroupHopf.IsReductive factor :=
  isReductive_of_algebraMap_surjective algebraMap_factor_surjective

/-- The same for the actual product `factor × factor`. -/
theorem productGroup_isReductive : AffineGroupHopf.IsReductive productGroup :=
  isReductive_of_algebraMap_surjective algebraMap_productGroup_surjective

/-- The trivial closed subgroup of the actual product, an actual closed
subgroup with actual finite flat coordinate algebra. -/
noncomputable def centralKernel : productGroup.ClosedSubgroup :=
  AffineGroupHopf.ClosedSubgroup.trivialSubgroup productGroup

theorem centralKernel_isCentral : centralKernel.IsCentral :=
  AffineGroupHopf.ClosedSubgroup.isCentral_of_subsingleton_points centralKernel
    fun A => subsingleton_productGroup_points A

/-- The rank-zero character map of split tori. -/
def zeroCharacterMap : SplitTorusCharacterMap.{0, 0} where
  source := PUnit
  target := PUnit
  sourceAddCommGroup := inferInstance
  targetAddCommGroup := inferInstance
  sourceFG := inferInstance
  targetFG := inferInstance
  sourceIsFreeAbelian := inferInstance
  targetIsFreeAbelian := inferInstance
  map := 0

theorem zeroCharacterMap_fullRank : zeroCharacterMap.RationallyFullRank :=
  fun _ => ⟨1, Nat.one_pos, ⟨PUnit.unit, rfl⟩⟩

/-- The diagonalizable-kernel interface, interpreted. -/
def diagonalizableKernelTheorem : SplitTorusCharacterMap.DiagonalizableKernelTheorem.{0, 0} where
  HasFiniteFlatKernel := fun _ => True
  finiteFlat_of_finiteCokernel := fun _ _ => trivial

/-- The external group-scheme vocabulary, interpreted on the actual represented
carriers.  Note that `IsProper` cannot be interpreted as `True`: the standard
theorem below has to *produce* an actual closed immersion, i.e. an actual
surjection of coordinate algebras. -/
noncomputable def geometry : DerivedCentreGeometry.{0, 0, 0, 0} base where
  IsProper := fun φ => φ.IsClosedImmersion
  IsFibrewiseClosedImmersion := fun _ => True
  IsCharacterKernel := fun N _ => N.IsFiniteOverBase ∧ N.IsFlatOverBase

/-- The source data of Vasiu 3.1.6, on the actual represented carriers of this
model.  The quotient group is `factor`, the quotient morphism is the actual
projection, its kernel is the actual `centralKernel`, and the canonical map is
the identity of `factor`. -/
noncomputable def data : geometry.Lemma316Data diagonalizableKernelTheorem where
  ambient := ambient
  totalClosure := closure
  derivedClosure := closure
  centreClosure := closure
  derivedReductive := factor_isReductive
  centreReductive := factor_isReductive
  centralKernel := centralKernel
  centralKernelCentral := centralKernel_isCentral
  characterMap := zeroCharacterMap
  characterMapFullRank := zeroCharacterMap_fullRank
  centralKernelIsCharacterKernel :=
    ⟨AffineGroupHopf.ClosedSubgroup.trivialSubgroup_isFiniteOverBase productGroup,
      AffineGroupHopf.ClosedSubgroup.trivialSubgroup_isFlatOverBase productGroup⟩
  quotientGroup := productGroup
  quotientMap := AffineGroupHopf.Hom.id productGroup
  quotientIsCentralQuotient :=
    { kernel_eq := rfl
      dominant := fun _ _ h => h }
  quotientMapFppfSurjective := AffineGroupHopf.Hom.IsFppfSurjective.id productGroup
  canonicalMap := projection
  canonicalProper := projection_coord_surjective
  canonicalFibrewiseClosedImmersion := trivial
  canonicalSchematicallyDominant :=
    AffineGroupHopf.directProductFst_coord_injective factor factor

/-- The standard external theorems, interpreted — now for the actual objects of
`data`.  Two of the three fields are discharged from the model's own data; the
reductivity of the quotient is no longer the word `True` but the actual
reductivity of the actual product group, proved above. -/
noncomputable def theorems : geometry.StandardTheorems diagonalizableKernelTheorem data where
  finiteFlat_of_finite_characterCokernel := fun h _ _ => h
  quotientReductive := fun _ _ _ _ _ _ _ => productGroup_isReductive
  isClosedImmersion_of_isProper_of_isFibrewiseClosedImmersion := fun h _ => h

/-- **The endpoint, evaluated on the represented model.**  Every carrier in
sight is an actual Hopf object, and — since the `IsReductive` inversion — the
conclusion is the actual predicate `IsReductive`, which is only weak
(root-generation) reductivity, not SGA 3 reductivity. -/
theorem endpoint : AffineGroupHopf.IsReductive data.totalClosure.toAffineGroup :=
  vasiu_lemma_3_1_6 geometry diagonalizableKernelTheorem data theorems

end RepresentedModel

/-! ## Regression guards for the inversion

The former architecture allowed a caller to instantiate the whole of Vasiu
3.1.6 by choosing `GroupScheme := PUnit`, `Morphism := fun _ _ => PUnit` and
every geometric predicate to be `True`.  The two fixtures below record, as
checked error messages, that those fields no longer exist: the carrier now
forces actual represented affine groups. -/

section InversionRegression

/--
error: Unknown constant `VasiuICM.DerivedCentreGeometry.GroupScheme`
-/
#guard_msgs in
#check @VasiuICM.DerivedCentreGeometry.GroupScheme

/--
error: Unknown constant `VasiuICM.DerivedCentreGeometry.quotient`
-/
#guard_msgs in
#check @VasiuICM.DerivedCentreGeometry.quotient

end InversionRegression

end DerivedCentreGeometry
end VasiuICM

#print axioms VasiuICM.DerivedCentreGeometry.vasiu_lemma_3_1_6
