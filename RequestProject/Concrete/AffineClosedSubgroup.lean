import RequestProject.Concrete.HopfIdeal

set_option backward.isDefEq.respectTransparency false

/-!
# Closed subgroups and kernels of affine groups

This file implements **cluster 5A.2** of
`ARCHITECTURE_INVERSION_CLUSTER_5_SELECTION.md`: it turns the Hopf ideals of
`RequestProject/Concrete/HopfIdeal.lean` into actual closed-subgroup objects
and proves what they mean on algebra-valued points.

The contents:

* `VasiuICM.AffineGroupHopf.ClosedSubgroup G` — a closed subgroup of an affine
  group `G` *is* a Hopf ideal of `O(G)`.  There is no caller-selected
  `IsClosedSubgroup` predicate and no caller-selected injectivity assumption.
* `ClosedSubgroup.toAffineGroup` and `ClosedSubgroup.inclusion` — the subgroup
  is itself an affine group (the quotient Hopf algebra), and the inclusion is
  the affine-group morphism given contravariantly by the quotient bialgebra
  map.
* `ClosedSubgroup.inclusion_pointsMap_injective` — for **every** commutative
  `k`-algebra `A` the induced map `H(A) → G(A)` is injective.  This is what
  makes the word "subgroup" concrete: it is proved from surjectivity of the
  coordinate quotient map, not assumed.
* `ClosedSubgroup.points` and `ClosedSubgroup.mem_points_iff` — the image of
  `H(A)` inside `G(A)` is a genuine subgroup, and a point of `G(A)` lies in it
  **iff** it annihilates the Hopf ideal.
* `Hom.kernelIdeal`, `Hom.kernel` — the kernel of a morphism of affine groups
  `φ : G → H` is the closed subgroup cut out by the ideal of `O(G)` generated
  by the image of the augmentation ideal of `O(H)`.  That this ideal is a Hopf
  ideal is `HopfIdeal.map`, proved in the previous file.
* `Hom.mem_kernel_points_iff` — the central anti-vacuity theorem:
  `g ∈ (ker φ)(A) ↔ φ(g) = 1` in `H(A)`, for every `A`.
* `muPowerIdeal`/`muPowerSubgroup` (`n : ℤ`) — the low-level Laurent
  construction cutting out `Tⁿ = 1`.  For `n = 0` this is all of `𝔾ₘ` and for
  `n < 0` it duplicates a positive index, so it is *not* source-facing.
* `mu` (`μₙ ⊆ 𝔾ₘ`, `n : ℕ+`) — the `n`-th roots of unity as an explicit closed
  subgroup of the multiplicative group, with the point-level description
  `μₙ(A) = {a ∈ 𝔾ₘ(A) | a^n = 1}` proved in the `𝔾ₘ(A)`-form.  The index is a
  positive natural number, which is the source-facing convention; a checked
  regression fixture records that `mu k 0` does not elaborate.

Nothing here concerns the schematic or flat closure of a generic-fibre
subgroup; that is cluster 5B and remains open, see
`SCHEMATIC_CLOSURE_FEASIBILITY_CORRECTION.md`.
-/

namespace VasiuICM

universe u v w

open TensorProduct

set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace AffineGroupHopf

variable {k : Type u} [CommRing k]

/-! ## Closed subgroups -/

/-- **A closed subgroup of an affine group `G`.**

By the anti-equivalence between affine group schemes and commutative Hopf
algebras, a closed subgroup of `G = Spec O(G)` *is* a Hopf ideal of `O(G)`:
the closed subscheme `Spec (O(G)/I)` is a subgroup scheme exactly when `I` is a
Hopf ideal.  So the structure carries no predicate; the mathematics is in the
Hopf-ideal conditions and in the theorems below. -/
structure ClosedSubgroup (G : AffineGroupHopf.{u, v} k) where
  /-- The Hopf ideal of `O(G)` cutting out the closed subgroup. -/
  ideal : G.HopfIdealOf

namespace ClosedSubgroup

variable {G : AffineGroupHopf.{u, v} k}

/-- **Two closed subgroups are equal exactly when their Hopf ideals are.**  A
closed subgroup *is* its Hopf ideal, so this is the extensionality principle
that makes an equality of closed subgroups the same thing as an equality of the
defining ideals. -/
@[ext]
theorem ext {H K : G.ClosedSubgroup} (h : H.ideal = K.ideal) : H = K := by
  cases H; cases K; simpa using! h

theorem ideal_injective :
    Function.Injective (ClosedSubgroup.ideal (G := G)) := fun _ _ h => ext h

theorem eq_iff_ideal_eq {H K : G.ClosedSubgroup} : H = K ↔ H.ideal = K.ideal :=
  ⟨fun h => by rw [h], ext⟩

/-- **The whole group, as a closed subgroup of itself**: it is cut out by the
zero Hopf ideal. -/
def whole (G : AffineGroupHopf.{u, v} k) : G.ClosedSubgroup := ⟨⊥⟩

@[simp]
theorem whole_ideal : (whole G).ideal = (⊥ : HopfIdeal k G.Coord) := rfl

/-- **The affine group underlying a closed subgroup**: its coordinate algebra is
the quotient Hopf algebra `O(G)/I`. -/
noncomputable def toAffineGroup (H : G.ClosedSubgroup) : AffineGroupHopf.{u, v} k :=
  quotientAffineGroup H.ideal

@[simp]
theorem toAffineGroup_Coord (H : G.ClosedSubgroup) :
    H.toAffineGroup.Coord = (G.Coord ⧸ H.ideal.toIdeal) := rfl

/-- **The inclusion `H ↪ G` as a morphism of affine groups**, given
contravariantly by the quotient bialgebra map `O(G) ↠ O(G)/I`. -/
noncomputable def inclusion (H : G.ClosedSubgroup) :
    AffineGroupHopf.Hom H.toAffineGroup G :=
  quotientInclusion H.ideal

@[simp]
theorem inclusion_apply (H : G.ClosedSubgroup) (a : G.Coord) :
    H.inclusion a = H.ideal.mkAlgHom a := rfl

/-- A represented-group morphism whose coordinate map kills the defining
Hopf ideal of a closed subgroup factors canonically through that subgroup.
This is the contravariant closed-subgroup universal property. -/
noncomputable def factorMap {K : AffineGroupHopf.{u, v} k}
    (H : G.ClosedSubgroup) (f : AffineGroupHopf.Hom K G)
    (hf : ∀ a ∈ H.ideal.toIdeal, f a = 0) :
    AffineGroupHopf.Hom K H.toAffineGroup := by
  let g : (G.Coord ⧸ H.ideal.toIdeal) →ₐ[k] K.Coord :=
    Ideal.Quotient.liftₐ H.ideal.toIdeal (f : G.Coord →ₐ[k] K.Coord) hf
  refine BialgHom.ofAlgHom g ?_ ?_
  · ext x
    obtain ⟨a, rfl⟩ := H.ideal.mkAlgHom_surjective x
    exact LinearMap.congr_fun (CoalgHomClass.counit_comp (R := k) f) a
  · ext x
    obtain ⟨a, rfl⟩ := H.ideal.mkAlgHom_surjective x
    change TensorProduct.map
        (g : (G.Coord ⧸ H.ideal.toIdeal) →ₗ[k] K.Coord)
        (g : (G.Coord ⧸ H.ideal.toIdeal) →ₗ[k] K.Coord)
        (Coalgebra.comul (R := k) (H.ideal.mkAlgHom a)) =
      Coalgebra.comul (R := k) (g (H.ideal.mkAlgHom a))
    have hlin : (g : (G.Coord ⧸ H.ideal.toIdeal) →ₗ[k] K.Coord).comp
        H.ideal.mkLin = f.toCoalgHom.toLinearMap := by
      ext z
      rfl
    rw [HopfIdeal.comul_mk, TensorProduct.map_map, hlin]
    exact LinearMap.congr_fun (CoalgHomClass.map_comp_comul (R := k) f) a

/-- The canonical factor through a closed subgroup recovers the original
morphism after composing with the subgroup inclusion. -/
theorem inclusion_comp_factorMap {K : AffineGroupHopf.{u, v} k}
    (H : G.ClosedSubgroup) (f : AffineGroupHopf.Hom K G)
    (hf : ∀ a ∈ H.ideal.toIdeal, f a = 0) :
    AffineGroupHopf.Hom.comp H.inclusion (H.factorMap f hf) = f := by
  ext a
  rfl

/-- **A closed subgroup is a subgroup on all algebra-valued points.**

For every commutative `k`-algebra `A` the induced group homomorphism
`H(A) → G(A)` is injective.  This is a theorem, proved from surjectivity of the
coordinate quotient map `O(G) ↠ O(H)`; it is not a hypothesis chosen by the
caller. -/
theorem inclusion_pointsMap_injective (H : G.ClosedSubgroup) (A : Type w) [CommRing A]
    [Algebra k A] : Function.Injective (Hom.pointsMap (A := A) H.inclusion) := by
  intro f g hfg
  refine Points.ext fun x => ?_
  obtain ⟨a, rfl⟩ := H.ideal.mkAlgHom_surjective x
  have h : Hom.pointsMap (A := A) H.inclusion f a
      = Hom.pointsMap (A := A) H.inclusion g a := by rw [hfg]
  simpa using! h

/-- **The image of `H(A)` inside `G(A)`**, as a genuine subgroup of the group of
`A`-points of `G`. -/
noncomputable def points (H : G.ClosedSubgroup) (A : Type w) [CommRing A] [Algebra k A] :
    Subgroup (G.Points A) :=
  (Hom.pointsMap (A := A) H.inclusion).range

/-- **Point-membership criterion.**  An `A`-point `g` of `G` lies in the closed
subgroup `H` exactly when it annihilates the Hopf ideal of `H`.

This is the algebraic form of "the point lies on the closed subscheme", and it
is what makes kernels and intersections computable at the level of points. -/
theorem mem_points_iff (H : G.ClosedSubgroup) {A : Type w} [CommRing A] [Algebra k A]
    (g : G.Points A) :
    g ∈ H.points A ↔ ∀ a ∈ H.ideal.toIdeal, g a = 0 := by
  constructor
  · rintro ⟨f, rfl⟩ a ha
    show (Points.toAlgHom f) (H.ideal.mkAlgHom a) = 0
    rw [H.ideal.mkAlgHom_eq_zero ha, map_zero]
  · intro h
    refine ⟨Points.ofAlgHom
      (Ideal.Quotient.liftₐ H.ideal.toIdeal (Points.toAlgHom g) h), ?_⟩
    exact Points.ext fun a => rfl

end ClosedSubgroup

/-! ## Kernels -/

namespace Hom

variable {G H : AffineGroupHopf.{u, v} k}

/-- **The kernel ideal of a morphism of affine groups.**

For `φ : G → H`, with coordinate map `O(H) →ₐc[k] O(G)`, this is the ideal of
`O(G)` generated by the image of the augmentation ideal `ker ε_H` of `O(H)`.
It is a Hopf ideal by `VasiuICM.HopfIdeal.map`, whose three conditions were
proved from the corresponding conditions for the augmentation ideal. -/
noncomputable def kernelIdeal (φ : AffineGroupHopf.Hom G H) : G.HopfIdealOf :=
  (HopfIdeal.augmentation k H.Coord).map φ

@[simp]
theorem kernelIdeal_toIdeal (φ : AffineGroupHopf.Hom G H) :
    (kernelIdeal φ).toIdeal = Ideal.map φ (HopfIdeal.augmentationIdeal k H.Coord) := rfl

/-- **The kernel of a morphism of affine groups**, as a closed subgroup of the
source. -/
noncomputable def kernel (φ : AffineGroupHopf.Hom G H) : G.ClosedSubgroup :=
  ⟨kernelIdeal φ⟩

@[simp]
theorem kernel_ideal (φ : AffineGroupHopf.Hom G H) :
    (kernel φ).ideal = kernelIdeal φ := rfl

/-- **The kernel construction has the expected meaning on every algebra-valued
point:** an `A`-point of `G` lies in `ker φ` exactly when its image in `H(A)` is
the identity.

This is the central anti-vacuity theorem for the kernel: it shows the
Hopf-ideal definition really computes the group-theoretic kernel of
`φ : G(A) → H(A)`, simultaneously for all commutative `k`-algebras `A`. -/
theorem mem_kernel_points_iff (φ : AffineGroupHopf.Hom G H) {A : Type w} [CommRing A]
    [Algebra k A] (g : G.Points A) :
    g ∈ (kernel φ).points A ↔ Hom.pointsMap (A := A) φ g = 1 := by
  rw [ClosedSubgroup.mem_points_iff]
  constructor
  · intro h
    refine Points.ext fun x => ?_
    have hy : x - algebraMap k H.Coord (Coalgebra.counit (R := k) x)
        ∈ HopfIdeal.augmentationIdeal k H.Coord := by
      simp [HopfIdeal.augmentationIdeal, RingHom.mem_ker]
    have key : (Points.toAlgHom g)
        (φ (x - algebraMap k H.Coord (Coalgebra.counit (R := k) x))) = 0 :=
      h _ (Ideal.mem_map_of_mem _ hy)
    rw [map_sub, map_sub, AlgHomClass.commutes, AlgHom.commutes, sub_eq_zero] at key
    simpa using! key
  · intro h a ha
    have hle : Ideal.map (φ : H.Coord →ₐc[k] G.Coord) (HopfIdeal.augmentationIdeal k H.Coord)
        ≤ RingHom.ker (Points.toAlgHom g).toRingHom := by
      refine Ideal.map_le_iff_le_comap.mpr ?_
      intro x hx
      have hx1 := DFunLike.congr_fun h x
      rw [Hom.pointsMap_apply, Points.one_apply, HopfIdeal.mem_augmentationIdeal.mp hx] at hx1
      simp only [Ideal.mem_comap, RingHom.mem_ker]
      simpa using! hx1
    exact hle ha

end Hom

/-! ## `μₙ ⊆ 𝔾ₘ`

An explicit closed subgroup which is neither `⊥` nor the augmentation ideal, and
whose group of `A`-points is computed for every `A`. -/

section Mu

open LaurentPolynomial

variable (k)

/-- **The Hopf ideal of `k[T, T⁻¹]` generated by `T^n - 1`**, cutting out the
`n`-th roots of unity inside `𝔾ₘ`.

All three Hopf-ideal conditions are checked on the single generator and then
propagated to the generated ideal, which is legitimate precisely because of the
facts proved in `RequestProject/Concrete/HopfIdeal.lean`: `I ⊗ A + A ⊗ I` is an
ideal of `A ⊗ A`, so `HopfIdeal.comulPreimageIdeal` is an ideal, and `ker ε` and
the antipode preimage are ideals as well.  On the generator:

```text
Δ(Tⁿ - 1) = Tⁿ ⊗ Tⁿ - 1 ⊗ 1 = (Tⁿ - 1) ⊗ Tⁿ + 1 ⊗ (Tⁿ - 1),
ε(Tⁿ - 1) = 1 - 1 = 0,
S(Tⁿ - 1) = T⁻ⁿ - 1 = (-T⁻ⁿ)·(Tⁿ - 1).
```
-/
noncomputable def muPowerIdeal (n : ℤ) : HopfIdeal k (LaurentPolynomial k) where
  toIdeal := Ideal.span {(T n - 1 : LaurentPolynomial k)}
  comul_mem := by
    have h : Ideal.span {(T n - 1 : LaurentPolynomial k)}
        ≤ HopfIdeal.comulPreimageIdeal k (Ideal.span {(T n - 1 : LaurentPolynomial k)}) := by
      rw [Ideal.span_le]
      rintro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      have hone : Coalgebra.comul (R := k) (1 : LaurentPolynomial k)
          = (1 : LaurentPolynomial k) ⊗ₜ[k] (1 : LaurentPolynomial k) := by
        simp [Algebra.TensorProduct.one_def]
      have hcomul : Coalgebra.comul (R := k) (T n - 1 : LaurentPolynomial k)
          = ((T n - 1 : LaurentPolynomial k) ⊗ₜ[k] (T n : LaurentPolynomial k))
            + ((1 : LaurentPolynomial k) ⊗ₜ[k] (T n - 1 : LaurentPolynomial k)) := by
        rw [map_sub, comul_T, hone, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
        abel
      simp only [SetLike.mem_coe, HopfIdeal.mem_comulPreimageIdeal, hcomul]
      exact Submodule.add_mem _
        (tmul_mem_idealTensorSum_left (Ideal.mem_span_singleton_self _) _)
        (tmul_mem_idealTensorSum_right _ (Ideal.mem_span_singleton_self _))
    exact fun a ha => h ha
  counit_zero := by
    have h : Ideal.span {(T n - 1 : LaurentPolynomial k)}
        ≤ HopfIdeal.augmentationIdeal k (LaurentPolynomial k) := by
      rw [Ideal.span_le]
      rintro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      simp [SetLike.mem_coe, HopfIdeal.mem_augmentationIdeal]
    exact fun a ha => h ha
  antipode_mem := by
    have h : Ideal.span {(T n - 1 : LaurentPolynomial k)}
        ≤ Ideal.comap (AffineGroupPoints.antipodeAlgHom k (LaurentPolynomial k))
            (Ideal.span {(T n - 1 : LaurentPolynomial k)}) := by
      rw [Ideal.span_le]
      rintro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      simp only [SetLike.mem_coe, Ideal.mem_comap, AlgHom.coe_toRingHom,
        AffineGroupPoints.antipodeAlgHom_apply, map_sub, antipode_T, map_one]
      refine Ideal.mem_span_singleton'.mpr ⟨-T (-n), ?_⟩
      have h1 : (T (-n) * T n : LaurentPolynomial k) = 1 := by
        rw [← T_add, neg_add_cancel, T_zero]
      rw [mul_sub, mul_one, neg_mul, h1]
      ring
    exact fun a ha => h ha

@[simp]
theorem muPowerIdeal_toIdeal (n : ℤ) :
    (muPowerIdeal k n).toIdeal = Ideal.span {(T n - 1 : LaurentPolynomial k)} := rfl

/-- **The low-level integer-indexed closed subgroup `T^n = 1` of `𝔾ₘ`.**

This is a Laurent-polynomial construction only: for `n = 0` it is all of `𝔾ₘ`
and for `n < 0` it repeats the subgroup obtained from `-n`.  It is therefore
*not* the source-facing group scheme `μₙ`, which is `mu` below and is indexed by
a positive natural number. -/
noncomputable def muPowerSubgroup (n : ℤ) : (multiplicativeGroup.{u} k).ClosedSubgroup :=
  ⟨muPowerIdeal k n⟩

/-- **`μₙ`, the group scheme of `n`-th roots of unity**, as a closed subgroup of
the multiplicative group over `k`.

The index is a *positive* natural number: this is the source-facing notation
`μₙ`, so `n = 0` (where the low-level `muPowerSubgroup` would give all of `𝔾ₘ`)
and negative indices (which merely duplicate positive ones) are excluded by the
type `ℕ+`. -/
noncomputable def mu (n : ℕ+) : (multiplicativeGroup.{u} k).ClosedSubgroup :=
  muPowerSubgroup k ((n : ℕ) : ℤ)

variable {k}

@[simp]
theorem muPowerSubgroup_ideal (n : ℤ) :
    (muPowerSubgroup k n).ideal = muPowerIdeal k n := rfl

@[simp]
theorem mu_ideal (n : ℕ+) : (mu k n).ideal = muPowerIdeal k ((n : ℕ) : ℤ) := rfl

theorem mu_eq_muPowerSubgroup (n : ℕ+) :
    mu k n = muPowerSubgroup k ((n : ℕ) : ℤ) := rfl

/-- **The index of the source-facing `μₙ` is positive.**  Regression fact
accompanying the `ℕ+` indexing: the source-facing `μₙ` can never be
instantiated at `n = 0`. -/
theorem mu_index_pos (n : ℕ+) : 0 < (n : ℕ) := n.pos

/-- **The points of the low-level subgroup `T^n = 1`.**  An `A`-point of `𝔾ₘ`
lies in it exactly when it sends `Tⁿ` to `1`. -/
theorem mem_muPowerSubgroup_points_iff (n : ℤ) {A : Type w} [CommRing A] [Algebra k A]
    (g : (multiplicativeGroup.{u} k).Points A) :
    g ∈ (muPowerSubgroup k n).points A ↔ g (T n : LaurentPolynomial k) = 1 := by
  rw [ClosedSubgroup.mem_points_iff]
  constructor
  · intro hmem
    have h0 : (Points.toAlgHom g)
        ((T n : LaurentPolynomial k) - (1 : LaurentPolynomial k)) = 0 :=
      hmem _ (Ideal.mem_span_singleton_self _)
    rw [map_sub, map_one, sub_eq_zero] at h0
    exact h0
  · intro h a ha
    have h1 : (Points.toAlgHom g) (T n : LaurentPolynomial k) = 1 := h
    have hle : Ideal.span {(T n - 1 : LaurentPolynomial k)}
        ≤ RingHom.ker (Points.toAlgHom g).toRingHom := by
      rw [Ideal.span_le]
      rintro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one]
      exact sub_eq_zero.mpr h1
    exact hle ha

/-- **The points of `μₙ`.**  An `A`-point of `𝔾ₘ` lies in `μₙ` exactly when it
sends `Tⁿ` to `1`. -/
theorem mem_mu_points_iff (n : ℕ+) {A : Type w} [CommRing A] [Algebra k A]
    (g : (multiplicativeGroup.{u} k).Points A) :
    g ∈ (mu k n).points A ↔ g (T ((n : ℕ) : ℤ) : LaurentPolynomial k) = 1 :=
  mem_muPowerSubgroup_points_iff _ g

/-- **`μₙ(A) = {a ∈ 𝔾ₘ(A) | aⁿ = 1}`.**  Under the standard identification of an
`A`-point of `𝔾ₘ` with the unit `g(T) ∈ Aˣ`, membership in `μₙ` is exactly the
equation `aⁿ = 1`.  Stated for the source-facing positive index `n : ℕ+`. -/
theorem mem_mu_points_iff_pow (n : ℕ+) {A : Type w} [CommRing A] [Algebra k A]
    (g : (multiplicativeGroup.{u} k).Points A) :
    g ∈ (mu k n).points A ↔ (g (T 1 : LaurentPolynomial k)) ^ (n : ℕ) = 1 := by
  have hg : (Points.toAlgHom g) (T 1 : LaurentPolynomial k) ^ (n : ℕ)
      = (Points.toAlgHom g) (T ((n : ℕ) : ℤ) : LaurentPolynomial k) := by
    rw [← map_pow, T_pow, mul_one]
  rw [mem_mu_points_iff]
  constructor
  · intro hh
    show (Points.toAlgHom g) (T 1 : LaurentPolynomial k) ^ (n : ℕ) = 1
    rw [hg]
    exact hh
  · intro hh
    show (Points.toAlgHom g) (T ((n : ℕ) : ℤ) : LaurentPolynomial k) = 1
    rw [← hg]
    exact hh

/-! ### A nontrivial point of `μ₂`

Anti-vacuity: `μₙ` is not the trivial subgroup, and the point-level description
above really does cut out roots of unity. -/

/-- The rational point of `𝔾ₘ` given by the unit `-1 ∈ ℚˣ`, i.e. the algebra
homomorphism `ℚ[T, T⁻¹] → ℚ` sending `T ↦ -1`. -/
noncomputable def minusOnePoint : (multiplicativeGroup ℚ).Points ℚ :=
  Points.ofAlgHom (AddMonoidAlgebra.lift ℚ ℚ ℤ
    ((Units.coeHom ℚ).comp (zpowersHom ℚˣ (Units.mk0 (-1 : ℚ) (by norm_num)))))

@[simp]
theorem minusOnePoint_T : minusOnePoint (T 1 : LaurentPolynomial ℚ) = -1 := by
  show (AddMonoidAlgebra.lift ℚ ℚ ℤ _) (LaurentPolynomial.T 1) = -1
  rw [LaurentPolynomial.T, AddMonoidAlgebra.lift_single]
  simp

/-- **`μ₂(ℚ)` contains the point `T ↦ -1`.**  Together with
`minusOnePoint_ne_one` this shows the closed subgroup `μ₂ ⊆ 𝔾ₘ` is neither the
trivial subgroup nor a vacuous construction. -/
theorem minusOnePoint_mem_mu_two :
    minusOnePoint ∈ (mu ℚ (2 : ℕ+)).points ℚ := by
  rw [mem_mu_points_iff_pow, minusOnePoint_T]
  norm_num

/-- The point `T ↦ -1` of `μ₂(ℚ)` is not the identity, so `μ₂` is a nontrivial
closed subgroup of `𝔾ₘ` over `ℚ`. -/
theorem minusOnePoint_ne_one : minusOnePoint ≠ 1 := by
  intro hcon
  have h1 : minusOnePoint (T 1 : LaurentPolynomial ℚ)
      = (1 : (multiplicativeGroup ℚ).Points ℚ) (T 1 : LaurentPolynomial ℚ) := by rw [hcon]
  rw [minusOnePoint_T, Points.one_apply] at h1
  simp [LaurentPolynomial.counit_T] at h1
  norm_num at h1

/-! ### `μₙ` is a proper closed subgroup of `𝔾ₘ` -/

/-- `T^m ≠ 1` in `k[T, T⁻¹]` for `m ≠ 0` over a nontrivial base. -/
theorem T_ne_one {m : ℤ} (hm : m ≠ 0) [Nontrivial k] :
    (T m : LaurentPolynomial k) ≠ 1 := by
  intro h
  have h0 : (T (0 : ℤ) : LaurentPolynomial k) = 1 := rfl
  rw [← h0] at h
  exact hm ((AddMonoidAlgebra.single_left_inj (one_ne_zero (α := k))).1 h)

/-- **`μₙ` is not all of `𝔾ₘ`.**  Over a nontrivial base the Hopf ideal of `μₙ`
contains the nonzero element `Tⁿ - 1`, so it is not the zero ideal, and hence
`μₙ` differs from the whole multiplicative group as a closed subgroup.  This is
the negative anti-vacuity witness accompanying `minusOnePoint_mem_mu_two`. -/
theorem mu_ne_whole [Nontrivial k] (n : ℕ+) :
    mu k n ≠ ClosedSubgroup.whole (multiplicativeGroup.{u} k) := by
  intro hcon
  have hideal : (mu k n).ideal
      = (⊥ : HopfIdeal k (multiplicativeGroup.{u} k).Coord) := by
    rw [hcon]; rfl
  have hmem : (T ((n : ℕ) : ℤ) - 1 : LaurentPolynomial k)
      ∈ (mu k n).ideal.toIdeal := Ideal.mem_span_singleton_self _
  rw [hideal, HopfIdeal.bot_toIdeal, Ideal.mem_bot, sub_eq_zero] at hmem
  exact T_ne_one (k := k) (by exact_mod_cast n.ne_zero) hmem

/-! ### Regression: the source-facing `μₙ` cannot be instantiated at `n = 0`

The low-level `muPowerSubgroup k 0` is all of `𝔾ₘ`, which is *not* the source
group scheme `μ₀`; the source-facing `mu` is therefore indexed by `ℕ+`.  The
following fixture records, as a checked error message, that `mu k 0` does not
even elaborate. -/
section ZeroIndexRegression

/--
error: failed to synthesize instance of type class
  OfNat ℕ+ 0
numerals are polymorphic in Lean, but the numeral `0` cannot be used in a context where the expected type is
  ℕ+
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
noncomputable example : (multiplicativeGroup ℚ).ClosedSubgroup := mu ℚ 0

end ZeroIndexRegression

end Mu

end AffineGroupHopf

end VasiuICM
