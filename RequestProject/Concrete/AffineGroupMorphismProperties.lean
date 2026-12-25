import RequestProject.Concrete.AffineGroupProperties
import RequestProject.Concrete.AffineGroupDirectProduct
import RequestProject.Concrete.AffineGroupTransport

/-!
# Actual properties of morphisms and closed subgroups of represented affine groups

The blueprint layers of this repository used to express the vocabulary of
Vasiu's Lemma 3.1.6 — *closed immersion*, *isomorphism*, *central subgroup*,
*finite flat subgroup*, *isogeny* — by caller-chosen predicates on arbitrary
types.  This file defines those of the notions that are **actually definable**
for the represented carrier `VasiuICM.AffineGroupHopf k`, and proves the facts
about them that the source proof uses.

Under the anti-equivalence "affine group scheme ↔ commutative Hopf algebra",
with a morphism `φ : G → H` given by the coordinate map
`φ♯ : O(H) →ₐc[k] O(G)`:

| geometric notion | actual definition here |
|---|---|
| `φ` is a closed immersion | `φ♯` is surjective |
| `φ` is schematically dominant | `φ♯` is injective |
| `φ` is an isomorphism | `φ♯` is bijective |
| `N ⊆ G` is central | `N(A) ⊆ Z(G(A))` for every `k`-algebra `A` |
| `N ⊆ G` is finite (resp. flat) | `O(N)` is a finite (resp. flat) `k`-module |

None of these is a `Prop` supplied by a caller: each is a statement about the
actual coordinate algebras and the actual functor of points.  What is *not*
definable here (fppf surjectivity, properness, reductivity, existence of
quotients) is left to the explicitly typed external boundaries of the
source-facing files, and never smuggled in here.

Main results:

* `Hom.IsClosedImmersion.pointsMap_injective` — a closed immersion is injective
  on `A`-points for every `A`;
* `ClosedSubgroup.inclusion_isClosedImmersion` — the inclusion of a closed
  subgroup is a closed immersion;
* `Hom.isIsomorphism_of_isClosedImmersion_of_isSchematicallyDominant` — the
  step "proper + fibrewise closed immersion + same generic fibre ⇒ isomorphism"
  of Vasiu 3.1.6, in the form in which it is actually elementary: a
  schematically dominant closed immersion is an isomorphism;
* `Hom.IsIsomorphism.inv`, `Hom.IsIsomorphism.pointsMulEquiv` — an isomorphism
  really is invertible, both as a morphism of affine groups and on `A`-points;
* `ClosedSubgroup.IsCentral`, `Hom.HasCentralFiniteFlatKernel` — actual
  centrality and finite flatness of an actual closed subgroup.
-/

namespace VasiuICM

universe u v w

open TensorProduct

namespace AffineGroupHopf

variable {k : Type u} [CommRing k]

/-! ## Closed immersions -/

namespace Hom

variable {G H K : AffineGroupHopf.{u, v} k}

/-- **A morphism of affine groups is a closed immersion** exactly when its
coordinate map `O(H) → O(G)` is surjective, i.e. when `O(G)` is a quotient Hopf
algebra of `O(H)`.  This is an actual property of the actual coordinate map,
not a caller-chosen predicate. -/
def IsClosedImmersion (φ : AffineGroupHopf.Hom G H) : Prop :=
  Function.Surjective (φ : H.Coord → G.Coord)

/-- **A morphism of affine groups is schematically dominant** exactly when its
coordinate map `O(H) → O(G)` is injective, i.e. when the scheme-theoretic image
of `φ` is all of `H`.  In Vasiu 3.1.6 this is what "`G_R^0` is the schematic
closure of the common generic fibre" provides for the canonical map `q`. -/
def IsSchematicallyDominant (φ : AffineGroupHopf.Hom G H) : Prop :=
  Function.Injective (φ : H.Coord → G.Coord)

/-- **A morphism of affine groups is an isomorphism** exactly when its
coordinate map is bijective.  `IsIsomorphism.inv` below constructs the inverse
morphism, so — unlike the former caller-chosen predicate `Isomorphism` — this
really does imply invertibility. -/
def IsIsomorphism (φ : AffineGroupHopf.Hom G H) : Prop :=
  Function.Bijective (φ : H.Coord → G.Coord)

/-- **A schematically dominant closed immersion is an isomorphism.**

This is the elementary half of the last step of Vasiu Lemma 3.1.6: once the
canonical map `q : G_R^1 → G_R^0` is known to be a closed immersion, minimality
of the schematic closure (i.e. schematic dominance of `q`) makes it an
isomorphism. -/
theorem isIsomorphism_of_isClosedImmersion_of_isSchematicallyDominant
    {φ : AffineGroupHopf.Hom G H} (hclosed : φ.IsClosedImmersion)
    (hdom : φ.IsSchematicallyDominant) : φ.IsIsomorphism :=
  ⟨hdom, hclosed⟩

theorem IsIsomorphism.isClosedImmersion {φ : AffineGroupHopf.Hom G H}
    (h : φ.IsIsomorphism) : φ.IsClosedImmersion := h.2

theorem IsIsomorphism.isSchematicallyDominant {φ : AffineGroupHopf.Hom G H}
    (h : φ.IsIsomorphism) : φ.IsSchematicallyDominant := h.1

/-- Closed immersions of represented affine groups remain closed immersions
after arbitrary scalar extension.  Contravariantly this is surjectivity of
`id ⊗ φ♯`, supplied by right-exactness of tensor product. -/
theorem IsClosedImmersion.baseChange {φ : AffineGroupHopf.Hom G H}
    (hφ : φ.IsClosedImmersion) (S : Type u) [CommRing S] [Algebra k S] :
    (φ.baseChange S).IsClosedImmersion := by
  change Function.Surjective
    (Algebra.TensorProduct.map (AlgHom.id S S)
      (φ : H.Coord →ₐ[k] G.Coord))
  exact Algebra.TensorProduct.map_surjective
    (AlgHom.id S S) (φ : H.Coord →ₐ[k] G.Coord)
      Function.surjective_id hφ

/-- The Hopf kernel of a closed immersion commutes with scalar extension.
Equivalently, the kernel of `id ⊗ φ♯` is the ideal generated by the
image of `ker(φ♯)`.  This is the algebraic generic-fibre calculation used by
uniqueness of flat schematic closure. -/
theorem ker_baseChange_of_isClosedImmersion
    (φ : AffineGroupHopf.Hom G H) (hφ : φ.IsClosedImmersion)
    (S : Type u) [CommRing S] [Algebra k S] :
    RingHom.ker
        ((φ.baseChange S : AffineGroupHopf.Hom (G.baseChange S) (H.baseChange S)) :
          (H.baseChange S).Coord →ₐ[S] (G.baseChange S).Coord).toRingHom =
      Ideal.map (Algebra.TensorProduct.includeRight :
        H.Coord →ₐ[k] S ⊗[k] H.Coord).toRingHom
        (RingHom.ker (φ : H.Coord →ₐ[k] G.Coord).toRingHom) := by
  change RingHom.ker
      (Algebra.TensorProduct.map (AlgHom.id S S)
        (φ : H.Coord →ₐ[k] G.Coord)).toRingHom = _
  exact Algebra.TensorProduct.lTensor_ker
    (A := S) (g := (φ : H.Coord →ₐ[k] G.Coord)) hφ

/-- Compatible closed-subgroup presentations have the same ambient kernel on
the generic fibre.  If `θ : G ≃ H` and `ψ ∘ θ = φ` as morphisms into the
ambient group, injectivity of `θ♯` identifies the two Hopf kernels. -/
theorem ker_eq_of_comp_isomorphism
    {A : AffineGroupHopf.{u, v} k}
    (φ : AffineGroupHopf.Hom G A) (ψ : AffineGroupHopf.Hom H A)
    (θ : AffineGroupHopf.Hom G H) (hθ : θ.IsIsomorphism)
    (hcompat : AffineGroupHopf.Hom.comp ψ θ = φ) :
    RingHom.ker (φ : A.Coord →ₐ[k] G.Coord).toRingHom =
      RingHom.ker (ψ : A.Coord →ₐ[k] H.Coord).toRingHom := by
  ext a
  constructor
  · intro ha
    change φ a = 0 at ha
    change ψ a = 0
    apply hθ.1
    have hc : θ (ψ a) = φ a := by
      change (AffineGroupHopf.Hom.comp ψ θ) a = φ a
      rw [hcompat]
    rw [map_zero, hc, ha]
  · intro ha
    change ψ a = 0 at ha
    change φ a = 0
    have hc : θ (ψ a) = φ a := by
      change (AffineGroupHopf.Hom.comp ψ θ) a = φ a
      rw [hcompat]
    exact hc.symm.trans (by rw [ha, map_zero])

/-- **Two closed subgroup presentations with the same schematic kernel are
canonically isomorphic.**

If `G → A` and `H → A` are closed immersions into the same represented affine
group and their coordinate maps cut out the same Hopf ideal of `O(A)`, then
both coordinate Hopf algebras are the same quotient of `O(A)`.  The resulting
comparison `G → H` is therefore an actual isomorphism.  This is the algebraic
uniqueness step used when two integral models have independently been
identified with the same schematic closure in an ambient `GL`. -/
noncomputable def comparisonOfClosedImmersionsWithSameKernel
    {A : AffineGroupHopf.{u, v} k}
    (φ : AffineGroupHopf.Hom G A) (ψ : AffineGroupHopf.Hom H A)
    (hφ : φ.IsClosedImmersion) (hψ : ψ.IsClosedImmersion)
    (hker : RingHom.ker (φ : A.Coord →ₐ[k] G.Coord).toRingHom =
      RingHom.ker (ψ : A.Coord →ₐ[k] H.Coord).toRingHom) :
    AffineGroupHopf.Hom G H := by
  let Kφ := HopfIdeal.kerOfSurjective φ hφ
  let Kψ := HopfIdeal.kerOfSurjective ψ hψ
  have hK : Kφ = Kψ := by
    apply HopfIdeal.ext
    exact hker
  let e : H.Coord ≃ₐc[k] G.Coord :=
    (HopfIdeal.quotientKerOfSurjectiveBialgEquiv ψ hψ).symm |>.trans
      ((HopfIdeal.quotientCongrBialg hK.symm).trans
        (HopfIdeal.quotientKerOfSurjectiveBialgEquiv φ hφ))
  exact e.toBialgHom

/-- The same-kernel comparison is an isomorphism, with no further geometric
input beyond the two closed immersions and equality of their schematic
closure ideals. -/
theorem comparisonOfClosedImmersionsWithSameKernel_isIsomorphism
    {A : AffineGroupHopf.{u, v} k}
    (φ : AffineGroupHopf.Hom G A) (ψ : AffineGroupHopf.Hom H A)
    (hφ : φ.IsClosedImmersion) (hψ : ψ.IsClosedImmersion)
    (hker : RingHom.ker (φ : A.Coord →ₐ[k] G.Coord).toRingHom =
      RingHom.ker (ψ : A.Coord →ₐ[k] H.Coord).toRingHom) :
    (comparisonOfClosedImmersionsWithSameKernel φ ψ hφ hψ hker).IsIsomorphism := by
  let Kφ := HopfIdeal.kerOfSurjective φ hφ
  let Kψ := HopfIdeal.kerOfSurjective ψ hψ
  have hK : Kφ = Kψ := by
    apply HopfIdeal.ext
    exact hker
  let e : H.Coord ≃ₐc[k] G.Coord :=
    (HopfIdeal.quotientKerOfSurjectiveBialgEquiv ψ hψ).symm |>.trans
      ((HopfIdeal.quotientCongrBialg hK.symm).trans
        (HopfIdeal.quotientKerOfSurjectiveBialgEquiv φ hφ))
  exact e.bijective

/-- The quotient of an ambient coordinate algebra by the Hopf kernel of a
closed immersion is flat whenever the represented closed subgroup is flat.
This is the first isomorphism theorem followed by invariance of module
flatness under linear equivalence. -/
theorem quotientKer_flat_of_closedImmersion
    {A : AffineGroupHopf.{u, v} k}
    (φ : AffineGroupHopf.Hom G A) (hφ : φ.IsClosedImmersion)
    (hG : G.IsFlat) :
    Module.Flat k (A.Coord ⧸ (HopfIdeal.kerOfSurjective φ hφ).toIdeal) := by
  letI : Module.Flat k G.Coord := hG
  exact Module.Flat.of_linearEquiv
    (HopfIdeal.quotientKerOfSurjectiveBialgEquiv φ hφ).toLinearEquiv

/-- The coordinate bialgebra **equivalence** attached to an isomorphism of
affine groups. -/
noncomputable def IsIsomorphism.coordEquiv {φ : AffineGroupHopf.Hom G H}
    (h : φ.IsIsomorphism) : H.Coord ≃ₐc[k] G.Coord :=
  BialgEquiv.ofBijective (φ : H.Coord →ₐc[k] G.Coord) h

/-- The Hopf kernel of a composite with an isomorphism on the source is the
transport of the original kernel along the corresponding coordinate
equivalence. -/
theorem kernel_comp_isomorphism_eq_transport
    {A : AffineGroupHopf.{u, v} k}
    (phi : AffineGroupHopf.Hom H A) (theta : AffineGroupHopf.Hom G H)
    (htheta : theta.IsIsomorphism) :
    AffineGroupHopf.Hom.kernel (AffineGroupHopf.Hom.comp phi theta) =
      AffineGroupHopf.ClosedSubgroup.transport htheta.coordEquiv
        (AffineGroupHopf.Hom.kernel phi) := by
  apply AffineGroupHopf.ClosedSubgroup.ext
  apply HopfIdeal.ext
  rw [AffineGroupHopf.Hom.kernel_ideal,
    AffineGroupHopf.Hom.kernelIdeal_toIdeal,
    AffineGroupHopf.ClosedSubgroup.transport_ideal,
    AffineGroupHopf.Hom.kernel_ideal,
    AffineGroupHopf.Hom.kernelIdeal_toIdeal]
  symm
  change Ideal.map (theta : H.Coord →+* G.Coord)
      (Ideal.map (phi : A.Coord →+* H.Coord) (HopfIdeal.augmentationIdeal k A.Coord)) = _
  exact Ideal.map_map
    (I := HopfIdeal.augmentationIdeal k A.Coord)
    (phi : A.Coord →+* H.Coord) (theta : H.Coord →+* G.Coord)

/-- **The inverse of an isomorphism of affine groups**, as an actual morphism of
affine groups `H → G`. -/
noncomputable def IsIsomorphism.inv {φ : AffineGroupHopf.Hom G H}
    (h : φ.IsIsomorphism) : AffineGroupHopf.Hom H G :=
  h.coordEquiv.symm.toBialgHom

@[simp]
theorem IsIsomorphism.coordEquiv_apply {φ : AffineGroupHopf.Hom G H}
    (h : φ.IsIsomorphism) (x : H.Coord) : h.coordEquiv x = φ x := rfl

theorem IsIsomorphism.inv_comp {φ : AffineGroupHopf.Hom G H} (h : φ.IsIsomorphism) :
    AffineGroupHopf.Hom.comp φ h.inv = AffineGroupHopf.Hom.id H := by
  refine AffineGroupHopf.Hom.ext fun x => ?_
  show h.coordEquiv.symm (φ x) = x
  rw [← IsIsomorphism.coordEquiv_apply h x, BialgEquiv.symm_apply_apply]

theorem IsIsomorphism.comp_inv {φ : AffineGroupHopf.Hom G H} (h : φ.IsIsomorphism) :
    AffineGroupHopf.Hom.comp h.inv φ = AffineGroupHopf.Hom.id G := by
  refine AffineGroupHopf.Hom.ext fun x => ?_
  show φ (h.coordEquiv.symm x) = x
  rw [← IsIsomorphism.coordEquiv_apply h, BialgEquiv.apply_symm_apply]

/-- A composite of isomorphisms of represented affine groups is an
isomorphism. -/
theorem IsIsomorphism.comp
    {J : AffineGroupHopf.{u, v} k}
    {φ : AffineGroupHopf.Hom G H} {ψ : AffineGroupHopf.Hom H J}
    (hψ : ψ.IsIsomorphism) (hφ : φ.IsIsomorphism) :
    (AffineGroupHopf.Hom.comp ψ φ).IsIsomorphism := by
  change Function.Bijective (fun x => φ (ψ x))
  exact Function.Bijective.comp hφ hψ

/-- The explicitly constructed inverse of an isomorphism is again an
isomorphism. -/
theorem IsIsomorphism.inv_isIsomorphism {φ : AffineGroupHopf.Hom G H}
    (h : φ.IsIsomorphism) : h.inv.IsIsomorphism :=
  h.coordEquiv.symm.bijective

/-- **A closed immersion of affine groups is injective on `A`-points**, for
every commutative `k`-algebra `A`.  This is the point-level meaning of the
surjectivity of the coordinate map. -/
theorem IsClosedImmersion.pointsMap_injective {φ : AffineGroupHopf.Hom G H}
    (hφ : φ.IsClosedImmersion) (A : Type w) [CommRing A] [Algebra k A] :
    Function.Injective (Hom.pointsMap (A := A) φ) := by
  intro f g hfg
  refine Points.ext fun x => ?_
  obtain ⟨y, rfl⟩ := hφ x
  have h : Hom.pointsMap (A := A) φ f y = Hom.pointsMap (A := A) φ g y := by rw [hfg]
  simpa [Hom.pointsMap_apply] using! h

/-- **An isomorphism of affine groups induces an isomorphism of `A`-point
groups**, for every commutative `k`-algebra `A`. -/
noncomputable def IsIsomorphism.pointsMulEquiv {φ : AffineGroupHopf.Hom G H}
    (h : φ.IsIsomorphism) (A : Type w) [CommRing A] [Algebra k A] :
    G.Points A ≃* H.Points A where
  toFun := Hom.pointsMap (A := A) φ
  invFun := Hom.pointsMap (A := A) h.inv
  left_inv := by
    intro f
    have := congrArg (fun ψ => Hom.pointsMap (A := A) ψ f) h.comp_inv
    simpa [Hom.pointsMap_comp, Hom.pointsMap_id] using! this
  right_inv := by
    intro f
    have := congrArg (fun ψ => Hom.pointsMap (A := A) ψ f) h.inv_comp
    simpa [Hom.pointsMap_comp, Hom.pointsMap_id] using! this
  map_mul' := map_mul _

end Hom

/-! ## Closed subgroups: inclusion, centrality, finiteness, flatness -/

namespace ClosedSubgroup

variable {G : AffineGroupHopf.{u, v} k}

/-- **The inclusion of a closed subgroup is a closed immersion.**  Its
coordinate map is the quotient map `O(G) ↠ O(G)/I`, which is surjective. -/
theorem inclusion_isClosedImmersion (N : G.ClosedSubgroup) :
    (N.inclusion).IsClosedImmersion :=
  N.ideal.mkAlgHom_surjective

/-- **Centrality of a closed subgroup**, defined by the functor of points: for
every commutative `k`-algebra `A`, every `A`-point of `N` commutes with every
`A`-point of `G`.

This is the actual scheme-theoretic condition `N ⊆ Z(G)` tested on points, not
a `Prop` detached from `G` and `N`: both the subgroup and the ambient group
occur in the statement, and the quantifier ranges over all `k`-algebras in the
universe of the coordinate algebras. -/
def IsCentral (N : G.ClosedSubgroup) : Prop :=
  ∀ (A : Type v) [CommRing A] [Algebra k A],
    ∀ h ∈ N.points A, ∀ g : G.Points A, h * g = g * h

/-- **A closed subgroup is finite over the base** exactly when its coordinate
algebra is a finite `k`-module.  This is Mathlib's `Module.Finite`, applied to
the actual coordinate algebra of the actual subgroup scheme. -/
abbrev IsFiniteOverBase (N : G.ClosedSubgroup) : Prop :=
  Module.Finite k N.toAffineGroup.Coord

/-- **A closed subgroup is flat over the base** exactly when its coordinate
algebra is a flat `k`-module. -/
abbrev IsFlatOverBase (N : G.ClosedSubgroup) : Prop :=
  Module.Flat k N.toAffineGroup.Coord

/-- **The trivial closed subgroup of `G`**: the kernel of the identity, i.e.
the subgroup cut out by the augmentation ideal. -/
noncomputable def trivialSubgroup (G : AffineGroupHopf.{u, v} k) : G.ClosedSubgroup :=
  Hom.kernel (AffineGroupHopf.Hom.id G)

/-- The `A`-points of the trivial closed subgroup are trivial. -/
theorem mem_trivialSubgroup_points_iff {A : Type w} [CommRing A] [Algebra k A]
    (g : G.Points A) : g ∈ (trivialSubgroup G).points A ↔ g = 1 := by
  rw [trivialSubgroup, Hom.mem_kernel_points_iff]
  constructor
  · intro h; simpa [Hom.pointsMap_id] using! h
  · intro h; simpa [Hom.pointsMap_id] using! h

/-- **The trivial closed subgroup is central.**  Anti-vacuity witness for
`IsCentral`: the notion is inhabited by an actual closed subgroup of an actual
represented group, without any caller-chosen predicate. -/
theorem trivialSubgroup_isCentral (G : AffineGroupHopf.{u, v} k) :
    (trivialSubgroup G).IsCentral := by
  intro A _ _ h hmem g
  rw [(mem_trivialSubgroup_points_iff h).1 hmem, one_mul, mul_one]

/-- **A group whose coordinate algebra is a quotient of the base has at most
one `A`-point.**  Two `A`-points are algebra homomorphisms out of `O(G)`, and
they agree on the image of `k`. -/
theorem subsingleton_points_of_algebraMap_surjective {G : AffineGroupHopf.{u, v} k}
    (h : Function.Surjective (algebraMap k G.Coord)) (A : Type w) [CommRing A]
    [Algebra k A] : Subsingleton (G.Points A) := by
  refine ⟨fun f g => Points.ext fun x => ?_⟩
  obtain ⟨r, rfl⟩ := h x
  rw [← Points.toAlgHom_apply, ← Points.toAlgHom_apply, AlgHom.commutes, AlgHom.commutes]

/-- If the base surjects onto the coordinate algebra of `G`, it also surjects
onto the coordinate algebra of any closed subgroup of `G`. -/
theorem algebraMap_toAffineGroup_surjective {G : AffineGroupHopf.{u, v} k}
    (N : G.ClosedSubgroup) (h : Function.Surjective (algebraMap k G.Coord)) :
    Function.Surjective (algebraMap k N.toAffineGroup.Coord) := by
  intro x
  obtain ⟨a, rfl⟩ := N.ideal.mkAlgHom_surjective x
  obtain ⟨r, rfl⟩ := h a
  exact ⟨r, (AlgHomClass.commutes N.ideal.mkAlgHom r).symm⟩

/-- **A closed subgroup of a group with at most one `A`-point for every `A` is
central.**  Used to exhibit actual central subgroups of actual represented
groups. -/
theorem isCentral_of_subsingleton_points {G : AffineGroupHopf.{u, v} k}
    (N : G.ClosedSubgroup)
    (h : ∀ (A : Type v) [CommRing A] [Algebra k A], Subsingleton (G.Points A)) :
    N.IsCentral := by
  intro A _ _ x _ g
  have := h A
  exact Subsingleton.elim _ _

/-- The augmentation ideal is contained in the defining ideal of the trivial
closed subgroup: the trivial subgroup is cut out by the functions vanishing at
the identity. -/
theorem augmentationIdeal_le_trivialSubgroup_ideal (G : AffineGroupHopf.{u, v} k) :
    HopfIdeal.augmentationIdeal k G.Coord ≤ (trivialSubgroup G).ideal.toIdeal := by
  intro x hx
  exact Ideal.mem_map_of_mem
    ((AffineGroupHopf.Hom.id G : G.Coord →ₐc[k] G.Coord) : G.Coord →+* G.Coord) hx

/-- **The coordinate algebra of the trivial closed subgroup is the base ring.**

The counit of `O(G)` descends to `O(G)/I` for every closed subgroup, and for
the trivial subgroup the descended map is bijective: surjective because the
identity section splits the unit, injective because the defining ideal contains
the whole augmentation ideal. -/
noncomputable def trivialSubgroupCoordEquiv (G : AffineGroupHopf.{u, v} k) :
    (trivialSubgroup G).toAffineGroup.Coord ≃ₐ[k] k := by
  refine AlgEquiv.ofBijective (trivialSubgroup G).ideal.counitQuot ⟨?_, ?_⟩
  · intro x y hxy
    obtain ⟨a, rfl⟩ := (trivialSubgroup G).ideal.mkAlgHom_surjective x
    obtain ⟨b, rfl⟩ := (trivialSubgroup G).ideal.mkAlgHom_surjective y
    have hxy' : Coalgebra.counit (R := k) a = Coalgebra.counit (R := k) b := hxy
    have hmem : a - b ∈ (trivialSubgroup G).ideal.toIdeal := by
      refine augmentationIdeal_le_trivialSubgroup_ideal G ?_
      rw [HopfIdeal.mem_augmentationIdeal, map_sub, hxy', sub_self]
    have := (trivialSubgroup G).ideal.mkAlgHom_eq_zero hmem
    rw [map_sub, sub_eq_zero] at this
    exact this
  · intro r
    refine ⟨(trivialSubgroup G).ideal.mkAlgHom (algebraMap k G.Coord r), ?_⟩
    show Coalgebra.counit (R := k) (algebraMap k G.Coord r) = r
    simp

/-- **The trivial closed subgroup is finite over the base**, because its
coordinate algebra is `k` itself.  This makes the actual finiteness condition
`IsFiniteOverBase` inhabited by an actual subgroup scheme. -/
theorem trivialSubgroup_isFiniteOverBase (G : AffineGroupHopf.{u, v} k) :
    (trivialSubgroup G).IsFiniteOverBase :=
  Module.Finite.equiv (trivialSubgroupCoordEquiv G).toLinearEquiv.symm

/-- **The trivial closed subgroup is flat over the base**, because its
coordinate algebra is `k` itself. -/
theorem trivialSubgroup_isFlatOverBase (G : AffineGroupHopf.{u, v} k) :
    (trivialSubgroup G).IsFlatOverBase :=
  Module.Flat.of_linearEquiv (trivialSubgroupCoordEquiv G).toLinearEquiv

end ClosedSubgroup

/-! ## Kernels with finite flat central kernel -/

namespace Hom

variable {G H : AffineGroupHopf.{u, v} k}

/-- **A morphism of affine groups has finite flat central kernel.**

All three conditions are actual: the kernel is the *constructed* closed
subgroup `Hom.kernel φ` of `G`, centrality is the functor-of-points condition
`ClosedSubgroup.IsCentral`, and finiteness and flatness are Mathlib's
`Module.Finite`/`Module.Flat` for its actual coordinate algebra.

This is the hypothesis "`C_R` is a finite flat central subgroup" of Vasiu Lemma
3.1.6.  Note that it is *not* the definition of a central isogeny: the second
half is fppf surjectivity, `AffineGroupHopf.Hom.IsFppfSurjective`. -/
structure HasCentralFiniteFlatKernel (φ : AffineGroupHopf.Hom G H) : Prop where
  /-- The kernel of `φ` is central in `G`. -/
  central : (Hom.kernel φ).IsCentral
  /-- The coordinate algebra of the kernel is a finite `k`-module. -/
  finite : Module.Finite k (Hom.kernel φ).toAffineGroup.Coord
  /-- The coordinate algebra of the kernel is a flat `k`-module. -/
  flat : Module.Flat k (Hom.kernel φ).toAffineGroup.Coord

/-! ## Quotient presentations -/

/-- **`Q` realizes the quotient of `G` by the closed subgroup `N`, as far as
that is actually expressible for the represented carrier.**

Both conditions are actual statements about the actual morphism `π : G → Q`:
the *constructed* kernel `Hom.kernel π` equals `N`, and the coordinate map
`O(Q) → O(G)` is injective, i.e. the functions on `Q` are exactly the
`N`-invariant functions detected by `π`.  The remaining half of "quotient",
fppf surjectivity of `π`, is `AffineGroupHopf.Hom.IsFppfSurjective`.

This is the single project-wide notion of a central quotient presentation: the
derived-centre cluster (Vasiu Lemma 3.1.6) and the good-Hodge-cover cluster
(Vasiu §6.5.1.1) both consume it rather than each restating it. -/
structure IsCentralQuotientPresentation {G Q : AffineGroupHopf.{u, v} k}
    (N : G.ClosedSubgroup) (π : AffineGroupHopf.Hom G Q) : Prop where
  /-- The kernel of `π` is exactly the given closed subgroup. -/
  kernel_eq : AffineGroupHopf.Hom.kernel π = N
  /-- `O(Q)` embeds into `O(G)`. -/
  dominant : π.IsSchematicallyDominant


/-! ## Central isogenies and central quotients

Both notions used to live on the caller-selected boundary structure
`RepresentedGroupBoundary`, which took the reductivity predicate as a field.
That structure has been retired: reductivity is now the actual definition
`VasiuICM.AffineGroupHopf.IsReductive` (`Concrete/ReductiveGroupScheme.lean`)
and fppf surjectivity the actual definition
`VasiuICM.AffineGroupHopf.Hom.IsFppfSurjective` (`Concrete/AffineGroupProperties.lean`).
Consequently the two notions below are **unconditional** properties of an
actual morphism of represented affine groups: they take no boundary argument. -/

/-- **`φ` is a central isogeny**: it has finite flat central kernel — all three
conditions actual, see `AffineGroupHopf.Hom.HasCentralFiniteFlatKernel` — and it
is fppf surjective, an actual condition on the coordinate map. -/
def IsCentralIsogeny {G H : AffineGroupHopf.{u, v} k} (φ : AffineGroupHopf.Hom G H) : Prop :=
  φ.HasCentralFiniteFlatKernel ∧ φ.IsFppfSurjective

/-- **Every isomorphism of represented affine groups is a central isogeny.**
Its kernel is the actual trivial closed subgroup: bijectivity carries the
augmentation ideal of the target onto the augmentation ideal of the source.
The trivial subgroup is finite, flat, and central, while coordinate
bijectivity also gives fppf surjectivity. -/
theorem IsIsomorphism.isCentralIsogeny {G H : AffineGroupHopf.{u, v} k}
    {φ : AffineGroupHopf.Hom G H} (hφ : φ.IsIsomorphism) :
    φ.IsCentralIsogeny := by
  have hker : AffineGroupHopf.Hom.kernel φ =
      AffineGroupHopf.ClosedSubgroup.trivialSubgroup G := by
    apply AffineGroupHopf.ClosedSubgroup.ext
    apply HopfIdeal.ext
    rw [AffineGroupHopf.Hom.kernel_ideal,
      AffineGroupHopf.Hom.kernelIdeal_toIdeal]
    rw [AffineGroupHopf.ClosedSubgroup.trivialSubgroup,
      AffineGroupHopf.Hom.kernel_ideal,
      AffineGroupHopf.Hom.kernelIdeal_toIdeal]
    apply Ideal.ext
    intro x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ :=
        (Ideal.mem_map_iff_of_surjective
          (φ : H.Coord →+* G.Coord) hφ.2).mp hx
      apply Ideal.mem_map_of_mem
      rw [HopfIdeal.mem_augmentationIdeal]
      exact (CoalgHomClass.counit_comp_apply φ y).trans hy
    · intro hx
      obtain ⟨y, hy, rfl⟩ :=
        (Ideal.mem_map_iff_of_surjective
          (AffineGroupHopf.Hom.id G : G.Coord →+* G.Coord)
          Function.surjective_id).mp hx
      obtain ⟨z, rfl⟩ := hφ.2 y
      apply Ideal.mem_map_of_mem
      rw [HopfIdeal.mem_augmentationIdeal]
      exact (CoalgHomClass.counit_comp_apply φ z).symm.trans hy
  refine ⟨?_, AffineGroupHopf.Hom.IsFppfSurjective.of_coord_bijective hφ⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hker]
    exact AffineGroupHopf.ClosedSubgroup.trivialSubgroup_isCentral G
  · rw [hker]
    exact AffineGroupHopf.ClosedSubgroup.trivialSubgroup_isFiniteOverBase G
  · rw [hker]
    exact AffineGroupHopf.ClosedSubgroup.trivialSubgroup_isFlatOverBase G

/-- A morphism is a central isogeny when its composite with an isomorphism
onto its source is a central isogeny.  This is the source-change step needed
when a semantically prior morphism is replaced by its scheme-theoretic image.
-/
theorem IsCentralIsogeny.of_comp_isomorphism
    {G H K : AffineGroupHopf.{u, v} k}
    {phi : AffineGroupHopf.Hom H K} {theta : AffineGroupHopf.Hom G H}
    (htheta : theta.IsIsomorphism)
    (hcomp : (AffineGroupHopf.Hom.comp phi theta).IsCentralIsogeny) :
    phi.IsCentralIsogeny := by
  have hker := kernel_comp_isomorphism_eq_transport phi theta htheta
  have hfiniteTransport : Module.Finite k
      (AffineGroupHopf.ClosedSubgroup.transport htheta.coordEquiv
        (AffineGroupHopf.Hom.kernel phi)).toAffineGroup.Coord := by
    rw [← hker]
    exact hcomp.1.finite
  have hflatTransport : Module.Flat k
      (AffineGroupHopf.ClosedSubgroup.transport htheta.coordEquiv
        (AffineGroupHopf.Hom.kernel phi)).toAffineGroup.Coord := by
    rw [← hker]
    exact hcomp.1.flat
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro B _ _ h hh g
    let e := htheta.pointsMulEquiv B
    have hh' : e.symm h ∈
        (AffineGroupHopf.Hom.kernel
          (AffineGroupHopf.Hom.comp phi theta)).points B := by
      rw [AffineGroupHopf.Hom.mem_kernel_points_iff]
      rw [AffineGroupHopf.Hom.pointsMap_comp]
      change AffineGroupHopf.Hom.pointsMap (A := B) phi (e (e.symm h)) = 1
      rw [e.apply_symm_apply]
      exact (AffineGroupHopf.Hom.mem_kernel_points_iff phi h).mp hh
    have hc := hcomp.1.central B (e.symm h) hh' (e.symm g)
    have heq := congrArg e hc
    simpa using! heq
  · exact Module.Finite.equiv
      (AffineGroupHopf.ClosedSubgroup.transportQuotientEquiv htheta.coordEquiv
        (AffineGroupHopf.Hom.kernel phi)).symm.toLinearEquiv
  · exact Module.Flat.of_linearEquiv
      (AffineGroupHopf.ClosedSubgroup.transportQuotientEquiv htheta.coordEquiv
        (AffineGroupHopf.Hom.kernel phi)).toLinearEquiv
  · have hinv := htheta.inv_isIsomorphism.isCentralIsogeny.2
    have hc := hcomp.2.comp hinv
    have heq : AffineGroupHopf.Hom.comp
        (AffineGroupHopf.Hom.comp phi theta) htheta.inv = phi := by
      rw [AffineGroupHopf.Hom.comp_assoc, htheta.inv_comp]
      rfl
    rw [heq] at hc
    exact hc

/-- **`π : G → Q` presents `Q` as the quotient of `G` by the central closed
subgroup `N`**: the actual kernel equality and schematic dominance of
`AffineGroupHopf.Hom.IsCentralQuotientPresentation`, plus fppf surjectivity of
`π`, also actual. -/
def IsCentralQuotient {G Q : AffineGroupHopf.{u, v} k} (N : G.ClosedSubgroup)
    (π : AffineGroupHopf.Hom G Q) : Prop :=
  IsCentralQuotientPresentation N π ∧ π.IsFppfSurjective

/-- A central isogeny has central kernel. -/
theorem IsCentralIsogeny.central {G H : AffineGroupHopf.{u, v} k}
    {φ : AffineGroupHopf.Hom G H} (h : IsCentralIsogeny φ) :
    (AffineGroupHopf.Hom.kernel φ).IsCentral :=
  h.1.central

/-- A central isogeny is an fppf epimorphism. -/
theorem IsCentralIsogeny.isFppfSurjective {G H : AffineGroupHopf.{u, v} k}
    {φ : AffineGroupHopf.Hom G H} (h : IsCentralIsogeny φ) : φ.IsFppfSurjective :=
  h.2

/-- A central quotient presentation is an fppf epimorphism. -/
theorem IsCentralQuotient.isFppfSurjective {G Q : AffineGroupHopf.{u, v} k}
    {N : G.ClosedSubgroup} {π : AffineGroupHopf.Hom G Q}
    (h : IsCentralQuotient N π) : π.IsFppfSurjective :=
  h.2

end Hom

end AffineGroupHopf

/-! ## Inversion regression

The shared external boundary structure `RepresentedGroupBoundary` is **gone**.

It used to carry two caller-selected fields.  `IsFppfSurjective`, a predicate on
morphisms, was replaced by the actual property
`AffineGroupHopf.Hom.IsFppfSurjective` of the actual coordinate map: under the
anti-equivalence "affine group scheme ↔ commutative Hopf algebra" a morphism
*is* its coordinate map, and "fppf epimorphism" is the actual statement that
that map is faithfully flat and of finite presentation.  `IsReductive`, a
predicate on objects, was replaced by the actual definition
`AffineGroupHopf.IsReductive` of `Concrete/ReductiveGroupScheme.lean` (split
reductivity in the sense of SGA 3 Exp. XXII–XXVI), which has two positive
witnesses (split tori, `𝔾ₘ`) and a negative one (`𝔾ₐ`).

With no field left, the structure itself was retired.  The fixtures below record
the retirement of the structure and of both fields as checked error messages, so
that none of them can silently reappear. -/

section InversionRegression

/--
error: Unknown identifier `VasiuICM.RepresentedGroupBoundary`
-/
#guard_msgs in
#check @VasiuICM.RepresentedGroupBoundary

/--
error: Unknown identifier `VasiuICM.RepresentedGroupBoundary.IsFppfSurjective`
-/
#guard_msgs in
#check @VasiuICM.RepresentedGroupBoundary.IsFppfSurjective

/--
error: Unknown identifier `VasiuICM.RepresentedGroupBoundary.IsReductive`
-/
#guard_msgs in
#check @VasiuICM.RepresentedGroupBoundary.IsReductive

end InversionRegression

end VasiuICM
