import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.FiniteType
import Mathlib.Tactic.Ext

/-!
# Affine group schemes of finite type as commutative Hopf algebras

This file supplies the **concrete carrier** for the affine algebraic groups that
the Vasiu–Moonen blueprint layers (`HodgeCoverTheory`, the AE.3 affine descent
layer, `DerivedCentreGeometry`) currently model by an *abstract* `Group`
together with a detached coordinate ring.  The defect is recorded in
`GLOBAL_SOURCE_TYPE_CENSUS.md`; the carrier chosen here is Route A of
`Q_ALGEBRAIC_GROUP_CARRIER_FEASIBILITY.md`, and the exact pinned-Mathlib API
used is recorded in `AFFINE_GROUP_HOPF_API_AUDIT.md`.

The mathematical content is the classical anti-equivalence

```text
affine group schemes of finite type over k   ≃ᵒᵖ   commutative Hopf k-algebras
                                                   of finite type
```

so an object of `VasiuICM.AffineGroupHopf k` **is** a commutative Hopf
`k`-algebra of finite type, and a morphism `G ⟶ H` **is** a bialgebra
homomorphism `O(H) →ₐc[k] O(G)` in the opposite direction.

## Design decisions

* There are no caller-selected predicates `IsAffine`, `IsGroup`,
  `IsRepresentable`, `IsFiniteType`.  Affineness is the choice of carrier,
  the group structure is the Hopf structure, and finite type is an actual
  `Algebra.FiniteType` proof carried by the structure.  Design invariant: no such
  predicates may be added (the former `RequestProject/Audit/GateTests.lean`
  regression guard was retired with the audit subsystem).
* Morphisms are `BialgHom`s.  Mathlib's `BialgHom` does **not** record antipode
  compatibility, and it does not need to: for Hopf algebras the compatibility is
  automatic, and it is *proved* here as
  `VasiuICM.bialgHom_comp_antipode`.  No proof field was added.
* This module imports only Mathlib.  It must not import any blueprint layer:
  the dependency direction is `Mathlib → Concrete/AffineGroupHopf → adapters →
  blueprint`.

Group-valued points are *not* defined here; see
`RequestProject/Concrete/AffineGroupPoints.lean`.
-/

namespace VasiuICM

universe u v w x y

open TensorProduct WithConv

/-! ## Antipode compatibility of bialgebra homomorphisms

A bialgebra homomorphism between Hopf algebras automatically commutes with the
antipodes.  Mathlib (pinned version) has the convolution ring on
`WithConv (C →ₗ[R] A)` but not this theorem, so it is proved here; it is what
justifies using the plain `BialgHom` as the morphism type of affine groups. -/

section AntipodeCompat

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
  [HopfAlgebra R A] [HopfAlgebra R B]

/-- In the convolution monoid `WithConv (A →ₗ[R] A)` the antipode is a left
inverse of the identity.  This is Mathlib's `mul_antipode_rTensor_comul`
transported to the convolution product. -/
theorem convMul_antipode_id :
    (toConv (HopfAlgebra.antipode R (A := A)) * toConv (LinearMap.id) : WithConv (A →ₗ[R] A)) = 1 := by
  apply toConv_injective.eq_iff.mpr
  refine LinearMap.ext fun a => ?_
  have h := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := R) a
  simpa [LinearMap.convMul_apply, LinearMap.convOne_def, LinearMap.rTensor] using! h

/-- In the convolution monoid `WithConv (A →ₗ[R] A)` the antipode is a right
inverse of the identity.  This is Mathlib's `mul_antipode_lTensor_comul`
transported to the convolution product. -/
theorem convMul_id_antipode :
    (toConv (LinearMap.id) * toConv (HopfAlgebra.antipode R (A := A)) : WithConv (A →ₗ[R] A)) = 1 := by
  apply toConv_injective.eq_iff.mpr
  refine LinearMap.ext fun a => ?_
  have h := HopfAlgebra.mul_antipode_lTensor_comul_apply (R := R) a
  simpa [LinearMap.convMul_apply, LinearMap.convOne_def, LinearMap.lTensor] using! h

/-- **A bialgebra homomorphism of Hopf algebras commutes with the antipodes.**

This is the classical fact that makes `BialgHom` the correct morphism type for
affine group schemes: no separate antipode-compatibility field is needed.  The
proof is the standard convolution argument — `f ∘ S_A` is a left convolution
inverse of `f` and `S_B ∘ f` is a right convolution inverse of `f` in the
convolution monoid of `R`-linear maps `A → B`, hence they agree. -/
theorem bialgHom_comp_antipode (f : A →ₐc[R] B) :
    (f : A →ₗ[R] B) ∘ₗ HopfAlgebra.antipode R = HopfAlgebra.antipode R ∘ₗ (f : A →ₗ[R] B) := by
  set F : WithConv (A →ₗ[R] B) := toConv ((f : A →ₗ[R] B) ∘ₗ HopfAlgebra.antipode R) with hF
  set G : WithConv (A →ₗ[R] B) := toConv (HopfAlgebra.antipode R ∘ₗ (f : A →ₗ[R] B)) with hG
  set m : WithConv (A →ₗ[R] B) := toConv (f : A →ₗ[R] B) with hm
  have hFm : F * m = 1 := by
    have h := LinearMap.algHom_comp_convMul_distrib (R := R) (f : A →ₐ[R] B)
      (toConv (HopfAlgebra.antipode R (A := A))) (toConv (LinearMap.id))
    rw [convMul_antipode_id] at h
    apply toConv_injective.eq_iff.mpr
    refine LinearMap.ext fun a => ?_
    have h2 := LinearMap.congr_fun h a
    simp only [hF, hm, LinearMap.convOne_def, LinearMap.comp_apply, LinearMap.convMul_apply,
      AlgHom.toLinearMap_apply, LinearMap.comp_id, Algebra.linearMap_apply,
      AlgHom.commutes] at h2 ⊢
    exact h2.symm
  have hmG : m * G = 1 := by
    have h := LinearMap.convMul_comp_coalgHom_distrib (R := R)
      (toConv (LinearMap.id (R := R) (M := B))) (toConv (HopfAlgebra.antipode R (A := B)))
      (f : A →ₗc[R] B)
    rw [convMul_id_antipode] at h
    apply toConv_injective.eq_iff.mpr
    refine LinearMap.ext fun a => ?_
    have h2 := LinearMap.congr_fun h a
    have hc : Coalgebra.counit (R := R) ((f : A →ₗ[R] B) a) = Coalgebra.counit (R := R) a :=
      LinearMap.congr_fun (CoalgHomClass.counit_comp (f : A →ₗc[R] B)) a
    simp only [hG, hm, LinearMap.convOne_def, LinearMap.comp_apply, LinearMap.convMul_apply,
      LinearMap.id_comp, Algebra.linearMap_apply] at h2 ⊢
    rw [← hc]
    exact h2.symm
  have : F = G := by
    calc F = F * (m * G) := by rw [hmG, mul_one]
      _ = (F * m) * G := (mul_assoc _ _ _).symm
      _ = G := by rw [hFm, one_mul]
  simpa [hF, hG] using! congrArg ofConv this

end AntipodeCompat

/-! ## The carrier -/

/-- **An affine group scheme of finite type over a commutative ring `k`**,
represented (contravariantly) by its coordinate algebra: a commutative Hopf
`k`-algebra of finite type.

Nothing here is caller-selected vocabulary: `Coord` is a genuine commutative
ring, `hopfCoord` is a genuine `HopfAlgebra` structure (comultiplication,
counit, antipode and all their axioms), and `finiteTypeCoord` is a genuine
finite-generation proof.  Affineness, the group law and finite type are true by
construction rather than assumed by the caller. -/
structure AffineGroupHopf (k : Type u) [CommRing k] where
  /-- The coordinate algebra `O(G)` of the affine group. -/
  Coord : Type v
  /-- `O(G)` is a commutative ring — the group is affine and commutativity of
  the coordinate ring is what makes `Spec O(G)` a scheme. -/
  [commRingCoord : CommRing Coord]
  /-- The Hopf structure on `O(G)`: comultiplication (the group law), counit
  (the identity section) and antipode (inversion), with all Hopf axioms. -/
  [hopfCoord : HopfAlgebra k Coord]
  /-- `O(G)` is a finitely generated `k`-algebra, i.e. `G` is of finite type. -/
  [finiteTypeCoord : Algebra.FiniteType k Coord]

namespace AffineGroupHopf

attribute [instance] commRingCoord hopfCoord finiteTypeCoord

variable {k : Type u} [CommRing k]

/-! ### Coordinate-algebra accessors

These expose the actual algebraic structures, not repackaged assumptions. -/

/-- The coordinate algebra of an affine group is a commutative ring. -/
theorem coord_commRing (G : AffineGroupHopf.{u, v} k) :
    (inferInstance : CommRing G.Coord) = G.commRingCoord := rfl

/-- The coordinate algebra of an affine group is a `k`-algebra; the algebra
structure is the one underlying its Hopf structure, not an extra datum. -/
theorem coord_algebra (G : AffineGroupHopf.{u, v} k) :
    (inferInstance : Algebra k G.Coord) = Bialgebra.toAlgebra := rfl

/-- The coordinate algebra of an affine group carries an actual Hopf algebra
structure. -/
theorem coord_hopfAlgebra (G : AffineGroupHopf.{u, v} k) :
    (inferInstance : HopfAlgebra k G.Coord) = G.hopfCoord := rfl

/-- The coordinate algebra of an affine group is of finite type over the
base. -/
theorem coord_finiteType (G : AffineGroupHopf.{u, v} k) :
    Algebra.FiniteType k G.Coord := G.finiteTypeCoord

/-- Finite type unfolded: the coordinate algebra of an affine group of finite
type is generated, as a `k`-algebra, by a finite set of elements. -/
theorem exists_finset_adjoin_eq_top (G : AffineGroupHopf.{u, v} k) :
    ∃ s : Finset G.Coord, Algebra.adjoin k (s : Set G.Coord) = ⊤ :=
  (Algebra.FiniteType.out : (⊤ : Subalgebra k G.Coord).FG)

/-- The comultiplication of `O(G)` is an algebra homomorphism
`O(G) →ₐ[k] O(G) ⊗ O(G)`: this is the group law of `G`. -/
noncomputable def comulAlgHom (G : AffineGroupHopf.{u, v} k) :
    G.Coord →ₐ[k] G.Coord ⊗[k] G.Coord :=
  Bialgebra.comulAlgHom k G.Coord

/-- The counit of `O(G)` is an algebra homomorphism `O(G) →ₐ[k] k`: this is the
identity element of `G`. -/
def counitAlgHom (G : AffineGroupHopf.{u, v} k) : G.Coord →ₐ[k] k :=
  Bialgebra.counitAlgHom k G.Coord

/-- The antipode of `O(G)`, i.e. inversion on `G`, as an actual `k`-linear map
on the coordinate algebra. -/
noncomputable def antipode (G : AffineGroupHopf.{u, v} k) : G.Coord →ₗ[k] G.Coord :=
  HopfAlgebra.antipode k

/-- The first antipode axiom holds in the coordinate algebra of an affine
group; this is the statement `g · g⁻¹ = e` in Hopf-algebraic form. -/
theorem mul_antipode_rTensor_comul (G : AffineGroupHopf.{u, v} k) :
    LinearMap.mul' k G.Coord ∘ₗ (G.antipode).rTensor G.Coord ∘ₗ Coalgebra.comul
      = Algebra.linearMap k G.Coord ∘ₗ Coalgebra.counit :=
  HopfAlgebra.mul_antipode_rTensor_comul

/-- The second antipode axiom holds in the coordinate algebra of an affine
group; this is the statement `g⁻¹ · g = e` in Hopf-algebraic form. -/
theorem mul_antipode_lTensor_comul (G : AffineGroupHopf.{u, v} k) :
    LinearMap.mul' k G.Coord ∘ₗ (G.antipode).lTensor G.Coord ∘ₗ Coalgebra.comul
      = Algebra.linearMap k G.Coord ∘ₗ Coalgebra.counit :=
  HopfAlgebra.mul_antipode_lTensor_comul

/-! ### Morphisms, contravariantly -/

/-- **A morphism of affine groups `G → H`**, represented by the induced
homomorphism of coordinate algebras `O(H) →ₐc[k] O(G)`.

`BialgHom` preserves the algebra structure, the comultiplication and the counit;
compatibility with the antipode is automatic by
`VasiuICM.bialgHom_comp_antipode`, so no extra field is
carried. -/
protected abbrev Hom (G : AffineGroupHopf.{u, v} k)
    (H : AffineGroupHopf.{u, w} k) : Type (max v w) :=
  H.Coord →ₐc[k] G.Coord

namespace Hom

/-- The identity morphism of an affine group, i.e. the identity of its
coordinate algebra. -/
protected def id (G : AffineGroupHopf.{u, v} k) : AffineGroupHopf.Hom G G :=
  BialgHom.id k G.Coord

/-- Composition of morphisms of affine groups.  Note the orientation: the
composite `G → K` of `φ : G → H` and `ψ : H → K` acts on coordinate algebras as
`O(K) → O(H) → O(G)`, i.e. as `φ ∘ ψ`. -/
protected def comp {G : AffineGroupHopf.{u, v} k}
    {H : AffineGroupHopf.{u, w} k} {K : AffineGroupHopf.{u, x} k}
    (ψ : AffineGroupHopf.Hom H K) (φ : AffineGroupHopf.Hom G H) :
    AffineGroupHopf.Hom G K :=
  BialgHom.comp φ ψ

@[ext]
theorem ext {G : AffineGroupHopf.{u, v} k} {H : AffineGroupHopf.{u, w} k}
    {φ ψ : AffineGroupHopf.Hom G H}
    (h : ∀ x : H.Coord, (φ : H.Coord →ₐc[k] G.Coord) x = ψ x) : φ = ψ :=
  BialgHom.ext h

@[simp]
theorem id_comp {G : AffineGroupHopf.{u, v} k} {H : AffineGroupHopf.{u, w} k}
    (φ : AffineGroupHopf.Hom G H) :
    AffineGroupHopf.Hom.comp φ (AffineGroupHopf.Hom.id G) = φ := rfl

@[simp]
theorem comp_id {G : AffineGroupHopf.{u, v} k} {H : AffineGroupHopf.{u, w} k}
    (φ : AffineGroupHopf.Hom G H) :
    AffineGroupHopf.Hom.comp (AffineGroupHopf.Hom.id H) φ = φ := rfl

theorem comp_assoc {G : AffineGroupHopf.{u, v} k}
    {H : AffineGroupHopf.{u, w} k} {K : AffineGroupHopf.{u, x} k}
    {L : AffineGroupHopf.{u, y} k}
    (χ : AffineGroupHopf.Hom K L) (ψ : AffineGroupHopf.Hom H K)
    (φ : AffineGroupHopf.Hom G H) :
    AffineGroupHopf.Hom.comp (AffineGroupHopf.Hom.comp χ ψ) φ
      = AffineGroupHopf.Hom.comp χ (AffineGroupHopf.Hom.comp ψ φ) := rfl

/-- The coordinate map of a morphism of affine groups commutes with the
antipodes: inversion is preserved, automatically. -/
theorem comp_antipode {G : AffineGroupHopf.{u, v} k}
    {H : AffineGroupHopf.{u, w} k} (φ : AffineGroupHopf.Hom G H) :
    ((φ : H.Coord →ₐc[k] G.Coord) : H.Coord →ₗ[k] G.Coord) ∘ₗ H.antipode
      = G.antipode ∘ₗ ((φ : H.Coord →ₐc[k] G.Coord) : H.Coord →ₗ[k] G.Coord) :=
  bialgHom_comp_antipode _

end Hom

/-! ### Examples

Anti-vacuity: the theory is inhabited, and it is inhabited by more than the
trivial object. -/

/-- **The trivial affine group** over `k`: the group scheme `Spec k`, with
coordinate algebra `k` itself. -/
def trivial (k : Type u) [CommRing k] : AffineGroupHopf.{u, u} k where
  Coord := k

@[simp]
theorem trivial_Coord (k : Type u) [CommRing k] : (trivial k).Coord = k := rfl

/-- **The multiplicative group `𝔾ₘ` over `k`**, with coordinate algebra the
Laurent polynomial algebra `k[T, T⁻¹]`.  Its Hopf structure is Mathlib's
(`LaurentPolynomial.instHopfAlgebra`), so this is a genuinely nontrivial object
of the theory, not a repackaged trivial one. -/
noncomputable def multiplicativeGroup (k : Type u) [CommRing k] : AffineGroupHopf.{u, u} k where
  Coord := LaurentPolynomial k

@[simp]
theorem multiplicativeGroup_Coord (k : Type u) [CommRing k] :
    (multiplicativeGroup k).Coord = LaurentPolynomial k := rfl

/-- `𝔾ₘ` is not the trivial group: its coordinate algebra is not
one-dimensional.  Concretely `T ≠ 1` in `k[T, T⁻¹]` whenever `k` is
nontrivial. -/
theorem multiplicativeGroup_coord_nontrivial (k : Type u) [CommRing k] [Nontrivial k] :
    (LaurentPolynomial.T 1 : LaurentPolynomial k) ≠ 1 := by
  intro h
  have h0 : (LaurentPolynomial.T (0 : ℤ) : LaurentPolynomial k) = 1 := rfl
  rw [← h0] at h
  -- Mathlib v4.34: `LaurentPolynomial.T` is `AddMonoidAlgebra.single`, no longer a `Finsupp`.
  have := (AddMonoidAlgebra.single_left_inj (one_ne_zero : (1 : k) ≠ 0)).1 h
  exact one_ne_zero this

end AffineGroupHopf

end VasiuICM

#print axioms VasiuICM.bialgHom_comp_antipode
#print axioms VasiuICM.AffineGroupHopf.multiplicativeGroup
#print axioms VasiuICM.AffineGroupHopf.Hom.comp_antipode
