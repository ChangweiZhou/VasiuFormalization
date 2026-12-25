import Mathlib
import RequestProject.Crystalline.VectorGroupPredicate

-- Lean v4.37.0: instance arguments of the bundled base change are compared at default
-- transparency here, as before the `respectTransparency` change.
set_option backward.isDefEq.respectTransparency false

/-!
# The Lie algebra of an affine group scheme, algebraically

Informal source references.

* Vasiu, `Va3_src/Va3_2003.tex`, §5.2.2: the crystal attached to `A` (or to its
  `p`-divisible group) is *the dual of the Lie algebra of the universal vector
  extension*.  The `Lie`-then-dual order is load-bearing, so an actual `Lie`
  functor is required before the Dieudonné carrier of §5.2.2 can be built.
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264,
  Ch. I: `Lie(G)` for `G` a group scheme over `S` is the `S`-module of
  invariant derivations, `Lie(G) = (e^*Ω¹_{G/S})^∨` where `e` is the identity
  section.

Mathlib (pinned version) has no sheaf of relative differentials `Ω¹_{G/S}` for
schemes, so this file uses the equivalent **affine algebraic** definition, built
from the actual coordinate ring:

> for an augmented `R`-algebra `(A, ε)` — the coordinate ring of an affine
> `R`-scheme with a marked point — put `I = ker ε`, `ω(A) = I/I²` and
> `Lie(A) = ω(A)^∨ = Hom_R(I/I², R)`.

`ω(A) = e^*Ω¹` is the module of invariant differentials and `Lie(A)` its dual,
exactly as in Messing.  Nothing here is axiomatic: `I/I²` is Mathlib's
`Ideal.Cotangent`, and every comparison below is an actual `≃ₗ`.

## Main declarations

* `Va3.Lie.AugmentedAlgebra` — an `R`-algebra with an augmentation `ε`, i.e.
  the coordinate ring of a pointed affine `R`-scheme.
* `Va3.Lie.AugmentedAlgebra.omega` — `ω(A) = I/I²`.
* `Va3.Lie.AugmentedAlgebra.lieAlg` — `Lie(A) = ω(A)^∨`.
* `Va3.Lie.AugmentedAlgebra.omegaMap` / `lieMap` — functoriality (`ω` is
  covariant in the algebra, i.e. contravariant in the scheme; `Lie` is
  covariant in the scheme).
* `Va3.Lie.AugmentedAlgebra.omegaLift` — the universal property of `ω(A)`
  against square-zero extensions (`dual numbers` description of the Lie
  algebra).
* `Va3.Lie.mvPolynomialAug` and `Va3.Lie.omegaMvPolynomialEquiv` — the
  computation `ω(R[x_i : i ∈ σ]) ≅ (σ →₀ R)` for the polynomial algebra, i.e.
  the Lie algebra of the vector group `V(O^σ)` (in particular of `𝔾ₐ`) is the
  free module on `σ`.
-/

universe u v w

noncomputable section

namespace Va3
namespace Lie

/-- **An augmented `R`-algebra**: an `R`-algebra `A` together with an
`R`-algebra map `ε : A → R`.

Geometrically this is the coordinate ring of an affine `R`-scheme `Spec A`
together with the marked `R`-point `ε`.  For a group scheme the marked point is
the identity section, and this is the only part of the group structure that the
Lie algebra of Messing's definition uses. -/
structure AugmentedAlgebra (R : Type u) [CommRing R] where
  /-- The underlying algebra, i.e. the coordinate ring. -/
  carrier : Type v
  [commRing : CommRing carrier]
  [algebra : Algebra R carrier]
  /-- The augmentation, i.e. the identity section. -/
  aug : carrier →ₐ[R] R

attribute [instance] AugmentedAlgebra.commRing AugmentedAlgebra.algebra

namespace AugmentedAlgebra

variable {R : Type u} [CommRing R]

/-- The **augmentation ideal** `I = ker ε` of an augmented algebra: the ideal of
functions vanishing at the marked point. -/
def augIdeal (A : AugmentedAlgebra.{u, v} R) : Ideal A.carrier :=
  RingHom.ker (A.aug : A.carrier →+* R)

lemma mem_augIdeal {A : AugmentedAlgebra.{u, v} R} {x : A.carrier} :
    x ∈ A.augIdeal ↔ A.aug x = 0 := Iff.rfl

/-- **The module of invariant differentials** `ω(A) = I/I²` of an augmented
algebra; in Messing's notation `ω = e^*Ω¹_{G/S}`. -/
abbrev omega (A : AugmentedAlgebra.{u, v} R) : Type v := A.augIdeal.Cotangent

/-- **The Lie algebra** `Lie(A) = ω(A)^∨ = Hom_R(I/I², R)` of an augmented
algebra, i.e. of the pointed affine scheme `Spec A`.  This is Messing's
`Lie(G)`, the `R`-module of invariant derivations. -/
abbrev lieAlg (A : AugmentedAlgebra.{u, v} R) : Type max u v := Module.Dual R A.omega

/-- Elements of the augmentation ideal act as zero on `ω(A) = I/I²`; hence the
`A`-action on `ω(A)` is through the augmentation. -/
lemma smul_omega_eq (A : AugmentedAlgebra.{u, v} R) (a : A.carrier) (m : A.omega) :
    a • m = A.aug a • m := by
  have h : a - algebraMap R A.carrier (A.aug a) ∈ A.augIdeal := by
    simp [mem_augIdeal]
  have := Ideal.Cotangent.smul_eq_zero_of_mem h m
  rw [sub_smul, sub_eq_zero] at this
  rw [this, algebraMap_smul]

/-- **A morphism of augmented `R`-algebras**: an `R`-algebra map compatible with
the augmentations, i.e. a morphism of pointed affine `R`-schemes in the opposite
direction. -/
structure Hom (A B : AugmentedAlgebra.{u, v} R) where
  /-- The underlying algebra map. -/
  toAlgHom : A.carrier →ₐ[R] B.carrier
  /-- Compatibility with the augmentations. -/
  aug_comp : ∀ a, B.aug (toAlgHom a) = A.aug a

namespace Hom

variable {A B C : AugmentedAlgebra.{u, v} R}

/-- The identity morphism of augmented algebras. -/
def id (A : AugmentedAlgebra.{u, v} R) : Hom A A where
  toAlgHom := AlgHom.id R A.carrier
  aug_comp _ := rfl

/-- Composition of morphisms of augmented algebras. -/
def comp (f : Hom A B) (g : Hom B C) : Hom A C where
  toAlgHom := g.toAlgHom.comp f.toAlgHom
  aug_comp a := by simp [g.aug_comp, f.aug_comp]

lemma le_comap_augIdeal (f : Hom A B) : A.augIdeal ≤ B.augIdeal.comap f.toAlgHom :=
  fun _ hx => by simpa [mem_augIdeal, f.aug_comp] using! hx

end Hom

/-! ### Scalar extension of an augmented algebra -/

/-- Scalar extension of an augmented `R`-algebra along `R → S`.  Its
underlying algebra is `S ⊗_R A`, and its augmentation is the unique
`S`-algebra map sending `s ⊗ a` to `s * algebraMap R S (aug(a))`. -/
noncomputable def baseChange (A : AugmentedAlgebra.{u, v} R)
    (S : Type w) [CommRing S] [Algebra R S] : AugmentedAlgebra.{w, max v w} S where
  carrier := TensorProduct R S A.carrier
  aug := by
    let g : A.carrier →ₐ[R] S := (Algebra.ofId R S).comp A.aug
    exact Algebra.TensorProduct.lift (Algebra.ofId S S) g
      (fun _ _ => Commute.all _ _)

/-- The scalar-extended coordinate ring, viewed again as an algebra over the
original base through `R → S`. -/
noncomputable instance baseChangeAlgebra
    (A : AugmentedAlgebra.{u, v} R)
    (S : Type w) [CommRing S] [Algebra R S] :
    Algebra R (A.baseChange S).carrier :=
  ((algebraMap S (A.baseChange S).carrier).comp (algebraMap R S)).toAlgebra

noncomputable instance baseChangeIsScalarTower
    (A : AugmentedAlgebra.{u, v} R)
    (S : Type w) [CommRing S] [Algebra R S] :
    IsScalarTower R S (A.baseChange S).carrier :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- The right tensor-factor inclusion, with the scalar structure on the
target explicitly restricted along `R → S`. -/
noncomputable def baseChangeIncludeRight
    (A : AugmentedAlgebra.{u, v} R)
    (S : Type w) [CommRing S] [Algebra R S] :
    A.carrier →ₐ[R] (A.baseChange S).carrier where
  toRingHom :=
    (Algebra.TensorProduct.includeRight :
      A.carrier →ₐ[R] TensorProduct R S A.carrier).toRingHom
  commutes' r := by
    change Algebra.TensorProduct.includeRight (algebraMap R A.carrier r) =
      algebraMap S (TensorProduct R S A.carrier) (algebraMap R S r)
    simp

/-- The action of the original augmented algebra on a new base ring, through
the augmentation and the scalar map. -/
noncomputable def augBaseAlgebra (A : AugmentedAlgebra.{u, v} R)
    (S : Type w) [CommRing S] [Algebra R S] : Algebra A.carrier S :=
  ((algebraMap R S).comp A.aug.toRingHom).toAlgebra

@[simp] theorem baseChange_aug_tmul (A : AugmentedAlgebra.{u, v} R)
    (S : Type w) [CommRing S] [Algebra R S] (s : S) (a : A.carrier) :
    (A.baseChange S).aug (s ⊗ₜ[R] a) =
      s * algebraMap R S (A.aug a) := by
  unfold baseChange
  erw [Algebra.TensorProduct.lift_tmul]
  · rfl
  · exact fun _ _ => Commute.all _ _

@[simp] theorem baseChange_aug_includeRight
    (A : AugmentedAlgebra.{u, v} R)
    (S : Type w) [CommRing S] [Algebra R S] (a : A.carrier) :
    (A.baseChange S).aug (Algebra.TensorProduct.includeRight a) =
      algebraMap R S (A.aug a) := by
  simp [Algebra.TensorProduct.includeRight_apply]

/-- The scalar-extended augmentation remains surjective: every new scalar is
the value of `s ⊗ 1`.  This is the exact hypothesis used by the conormal
exact sequence at the base-changed marked point. -/
theorem baseChange_aug_surjective (A : AugmentedAlgebra.{u, v} R)
    (S : Type w) [CommRing S] [Algebra R S] :
    Function.Surjective (A.baseChange S).aug := by
  intro s
  exact ⟨s ⊗ₜ[R] (1 : A.carrier), by simp⟩

/-- Smoothness of an augmented algebra is preserved by scalar extension. -/
theorem baseChange_smooth (A : AugmentedAlgebra.{u, v} R)
    (S : Type w) [CommRing S] [Algebra R S] [Algebra.Smooth R A.carrier] :
    Algebra.Smooth S (A.baseChange S).carrier := by
  change Algebra.Smooth S (TensorProduct R S A.carrier)
  infer_instance

/-- The canonical algebra map `A → S ⊗_R A` carries the augmentation ideal
of `A` into the augmentation ideal after scalar extension.  This is the
scheme-theoretic statement that the base-changed marked point lies over the
original marked point. -/
theorem includeRight_le_comap_baseChange_augIdeal
    (A : AugmentedAlgebra.{u, v} R)
    (S : Type w) [CommRing S] [Algebra R S] :
    A.augIdeal ≤ (A.baseChange S).augIdeal.comap
      (baseChangeIncludeRight A S) := by
  intro x hx
  change (A.baseChange S).aug
      (baseChangeIncludeRight A S x) = 0
  change (A.baseChange S).aug
      (Algebra.TensorProduct.includeRight x) = 0
  rw [baseChange_aug_includeRight]
  rw [show A.aug x = 0 from hx]
  simp

set_option maxHeartbeats 1600000 in
/-- The augmentation ideal after scalar extension is generated by the image
of the original augmentation ideal.  This is the ideal-theoretic
right-exactness statement for the split surjection `A → R`. -/
theorem baseChange_augIdeal_eq_map
    (A : AugmentedAlgebra.{u, v} R)
    (S : Type w) [CommRing S] [Algebra R S] :
    (A.baseChange S).augIdeal =
      A.augIdeal.map (baseChangeIncludeRight A S).toRingHom := by
  have hsurj : Function.Surjective A.aug := by
    intro r
    exact ⟨algebraMap R A.carrier r, A.aug.commutes r⟩
  have hker := Algebra.TensorProduct.lTensor_ker
    (A := S) A.aug hsurj
  have hcomp (z : TensorProduct R S A.carrier) :
      Algebra.TensorProduct.rid R S S
          (Algebra.TensorProduct.map (AlgHom.id R S) A.aug z) =
        (A.baseChange S).aug z := by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact (map_zero (A.baseChange S).aug).symm
    | tmul s a =>
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
          Algebra.TensorProduct.rid_tmul, baseChange_aug_tmul]
        rw [Algebra.smul_def, mul_comm]
    | add x y hx hy =>
        rw [map_add, map_add, hx, hy]; exact (map_add (A.baseChange S).aug x y).symm
  have e1 : (A.baseChange S).augIdeal =
        RingHom.ker (Algebra.TensorProduct.map (AlgHom.id R S) A.aug :
          TensorProduct R S A.carrier →+* TensorProduct R S R) := by
      ext z
      change (A.baseChange S).aug z = 0 ↔
        Algebra.TensorProduct.map (AlgHom.id R S) A.aug z = 0
      constructor
      · intro hz
        apply (Algebra.TensorProduct.rid R S S).injective
        rw [map_zero]
        exact (hcomp z).trans hz
      · intro hz
        have := congrArg (Algebra.TensorProduct.rid R S S) hz
        rw [map_zero] at this
        exact (hcomp z).symm.trans this
  exact e1.trans (hker.trans rfl)

/-- The canonical conormal map at the marked point under scalar extension,
defined directly on augmentation ideals:
`I/I² → I_S/I_S²`.  This is the map whose scalar extension is the
standard base-change comparison for invariant differentials. -/
noncomputable def omegaBaseChangeMap
    (A : AugmentedAlgebra.{u, v} R)
    (S : Type w) [CommRing S] [Algebra R S] :
    A.omega →ₗ[R] (A.baseChange S).omega :=
  Ideal.mapCotangent A.augIdeal (A.baseChange S).augIdeal
    (baseChangeIncludeRight A S)
    (includeRight_le_comap_baseChange_augIdeal A S)

@[simp] theorem omegaBaseChangeMap_toCotangent
    (A : AugmentedAlgebra.{u, v} R)
    (S : Type w) [CommRing S] [Algebra R S]
    (x : A.augIdeal) :
    omegaBaseChangeMap A S (A.augIdeal.toCotangent x) =
      (A.baseChange S).augIdeal.toCotangent
        ⟨baseChangeIncludeRight A S x,
          includeRight_le_comap_baseChange_augIdeal A S x.2⟩ := rfl

/-- The resulting `S`-linear comparison
`S ⊗_R (I/I²) → I_S/I_S²`.  Its bijectivity is exactly the remaining
conormal base-change theorem; the map itself is now constructed without
passing through Kähler-differential scalar-tower instances. -/
noncomputable def omegaBaseChangeComparison
    (A : AugmentedAlgebra.{u, v} R)
    (S : Type w) [CommRing S] [Algebra R S] :
    TensorProduct R S A.omega →ₗ[S] (A.baseChange S).omega :=
  (omegaBaseChangeMap A S).liftBaseChange S

@[simp] theorem omegaBaseChangeComparison_tmul
    (A : AugmentedAlgebra.{u, v} R)
    (S : Type w) [CommRing S] [Algebra R S]
    (s : S) (x : A.omega) :
    omegaBaseChangeComparison A S (s ⊗ₜ[R] x) =
      s • omegaBaseChangeMap A S x := rfl

/-- **Functoriality of `ω`.**  A morphism `A ⟶ B` of augmented algebras induces
`ω(A) → ω(B)`; contravariantly in the pointed schemes, this is
`ω(Spec B) ← ω(Spec A)`. -/
def omegaMap {A B : AugmentedAlgebra.{u, v} R} (f : Hom A B) : A.omega →ₗ[R] B.omega :=
  Ideal.mapCotangent _ _ f.toAlgHom f.le_comap_augIdeal

@[simp]
lemma omegaMap_toCotangent {A B : AugmentedAlgebra.{u, v} R} (f : Hom A B)
    (x : A.augIdeal) :
    omegaMap f (A.augIdeal.toCotangent x)
      = B.augIdeal.toCotangent ⟨f.toAlgHom x, f.le_comap_augIdeal x.2⟩ := rfl

lemma omegaMap_id (A : AugmentedAlgebra.{u, v} R) :
    omegaMap (Hom.id A) = LinearMap.id := by
  ext x
  obtain ⟨x, rfl⟩ := A.augIdeal.toCotangent_surjective x
  rfl

lemma omegaMap_comp {A B C : AugmentedAlgebra.{u, v} R} (f : Hom A B) (g : Hom B C) :
    omegaMap (f.comp g) = (omegaMap g).comp (omegaMap f) := by
  ext x
  obtain ⟨x, rfl⟩ := A.augIdeal.toCotangent_surjective x
  rfl

/-- **Functoriality of `Lie`.**  A morphism `A ⟶ B` of augmented algebras
induces `Lie(B) → Lie(A)`; covariantly in the pointed schemes this is
`Lie(Spec B) → Lie(Spec A)`, i.e. `Lie` is a covariant functor of the
scheme. -/
def lieMap {A B : AugmentedAlgebra.{u, v} R} (f : Hom A B) : B.lieAlg →ₗ[R] A.lieAlg :=
  (omegaMap f).dualMap

/-- **Isomorphic augmented algebras have isomorphic modules of invariant
differentials.** -/
def omegaCongr {A B : AugmentedAlgebra.{u, v} R} (f : Hom A B) (g : Hom B A)
    (hfg : ∀ a, g.toAlgHom (f.toAlgHom a) = a)
    (hgf : ∀ b, f.toAlgHom (g.toAlgHom b) = b) : A.omega ≃ₗ[R] B.omega :=
  { omegaMap f with
    invFun := omegaMap g
    left_inv := fun x => by
      obtain ⟨x, rfl⟩ := A.augIdeal.toCotangent_surjective x
      show A.augIdeal.toCotangent ⟨g.toAlgHom (f.toAlgHom x.1), _⟩
        = A.augIdeal.toCotangent x
      exact congrArg _ (Subtype.ext (hfg x.1))
    right_inv := fun x => by
      obtain ⟨x, rfl⟩ := B.augIdeal.toCotangent_surjective x
      show B.augIdeal.toCotangent ⟨f.toAlgHom (g.toAlgHom x.1), _⟩
        = B.augIdeal.toCotangent x
      exact congrArg _ (Subtype.ext (hgf x.1)) }

/-- **An isomorphism of augmented `R`-algebras**: a ring isomorphism of the
coordinate rings compatible with the `R`-structures and the marked points. -/
structure Equiv (A B : AugmentedAlgebra.{u, v} R) where
  /-- The underlying ring isomorphism. -/
  toRingEquiv : A.carrier ≃+* B.carrier
  /-- Compatibility with the base. -/
  commutes : ∀ r, toRingEquiv (algebraMap R A.carrier r) = algebraMap R B.carrier r
  /-- Compatibility with the marked points. -/
  aug_comp : ∀ a, B.aug (toRingEquiv a) = A.aug a

namespace Equiv

variable {A B : AugmentedAlgebra.{u, v} R}

/-- The forward morphism of augmented algebras. -/
def toHom (e : Equiv A B) : Hom A B where
  toAlgHom :=
    { e.toRingEquiv.toRingHom with commutes' := e.commutes }
  aug_comp := e.aug_comp

/-- The backward morphism of augmented algebras. -/
def symmHom (e : Equiv A B) : Hom B A where
  toAlgHom :=
    { e.toRingEquiv.symm.toRingHom with
      commutes' := fun r => by
        apply e.toRingEquiv.injective
        show e.toRingEquiv (e.toRingEquiv.symm (algebraMap R B.carrier r)) = _
        rw [e.toRingEquiv.apply_symm_apply]
        exact (e.commutes r).symm }
  aug_comp := fun b => by
    have := e.aug_comp (e.toRingEquiv.symm b)
    rwa [e.toRingEquiv.apply_symm_apply, eq_comm] at this

/-- Isomorphic augmented algebras have canonically isomorphic conormal
modules. -/
def omegaEquiv (e : Equiv A B) : A.omega ≃ₗ[R] B.omega :=
  omegaCongr e.toHom e.symmHom
    (fun a => e.toRingEquiv.symm_apply_apply a)
    (fun b => e.toRingEquiv.apply_symm_apply b)

@[simp] lemma omegaEquiv_toCotangent (e : Equiv A B) (x : A.augIdeal) :
    e.omegaEquiv (A.augIdeal.toCotangent x) =
      B.augIdeal.toCotangent
        ⟨e.toRingEquiv x, e.toHom.le_comap_augIdeal x.2⟩ := rfl

end Equiv

/-! ### The universal property against square-zero extensions

`Hom_R(ω(A), M)` is the set of `R`-algebra maps `A → R ⊕ M` (square-zero
extension) lifting the augmentation: this is the "dual numbers" description of
the Lie algebra, and it is what makes `ω` computable. -/

/-- **From a "derivation at the marked point" to a linear form on `ω`.**  An
`R`-linear map `d : A → M` which kills products of two functions vanishing at
the marked point factors through `ω(A) = I/I²`.  Together with
`span_toCotangent_eq_top` this is what makes `ω` computable: it is the
`R`-module of `R`-derivations of `A` at the marked point. -/
def omegaLift (A : AugmentedAlgebra.{u, v} R) (M : Type w) [AddCommGroup M] [Module R M]
    (d : A.carrier →ₗ[R] M)
    (hd : ∀ a ∈ A.augIdeal, ∀ b ∈ A.augIdeal, d (a * b) = 0) :
    A.omega →ₗ[R] M := by
  refine Submodule.liftQ
    ((A.augIdeal • ⊤ : Submodule A.carrier A.augIdeal).restrictScalars R)
    (d.comp ((A.augIdeal.restrictScalars R).subtype)) ?_
  intro x hx
  rw [Submodule.restrictScalars_mem] at hx
  refine Submodule.smul_induction_on hx ?_ ?_
  · rintro a ha ⟨b, hb⟩ -
    simpa using! hd a ha b hb
  · intro x y hx hy
    simp only [LinearMap.mem_ker] at hx hy ⊢
    simpa using! congrArg₂ (· + ·) hx hy

@[simp]
lemma omegaLift_toCotangent (A : AugmentedAlgebra.{u, v} R) (M : Type w) [AddCommGroup M]
    [Module R M] (d : A.carrier →ₗ[R] M)
    (hd : ∀ a ∈ A.augIdeal, ∀ b ∈ A.augIdeal, d (a * b) = 0) (x : A.augIdeal) :
    omegaLift A M d hd (A.augIdeal.toCotangent x) = d x.1 := rfl

/-- **`ω(A)` is generated by the classes of any set of generators of the
augmentation ideal.** -/
lemma span_toCotangent_eq_top (A : AugmentedAlgebra.{u, v} R) (S : Set A.carrier)
    (hS : A.augIdeal = Ideal.span S) :
    Submodule.span R
      { m : A.omega | ∃ x : A.augIdeal, (x : A.carrier) ∈ S ∧ A.augIdeal.toCotangent x = m }
      = ⊤ := by
  rw [eq_top_iff]
  rintro m -
  obtain ⟨x, rfl⟩ := A.augIdeal.toCotangent_surjective m
  obtain ⟨x, hx⟩ := x
  rw [hS] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
      exact Submodule.subset_span ⟨⟨y, hS ▸ Ideal.subset_span hy⟩, hy, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add y z hy hz ihy ihz =>
      have hy' : y ∈ A.augIdeal := hS ▸ hy
      have hz' : z ∈ A.augIdeal := hS ▸ hz
      have : A.augIdeal.toCotangent ⟨y + z, Ideal.add_mem _ hy' hz'⟩
          = A.augIdeal.toCotangent ⟨y, hy'⟩ + A.augIdeal.toCotangent ⟨z, hz'⟩ := by
        rw [← map_add]; rfl
      rw [this]
      exact Submodule.add_mem _ (ihy hy') (ihz hz')
  | smul a y hy ihy =>
      have hy' : y ∈ A.augIdeal := hS ▸ hy
      have : A.augIdeal.toCotangent ⟨a • y, Ideal.mul_mem_left _ _ hy'⟩
          = a • A.augIdeal.toCotangent ⟨y, hy'⟩ := by
        rw [← map_smul]; rfl
      rw [this, A.smul_omega_eq]
      exact Submodule.smul_mem _ _ (ihy hy')

/-- The canonical conormal comparison under arbitrary scalar extension is
surjective.  Right-exactness identifies the new augmentation ideal with the
ideal generated by the old one; modulo its square, coefficients reduce along
the new augmentation and hence become `S`-scalars. -/
theorem omegaBaseChangeComparison_surjective
    (A : AugmentedAlgebra.{u, v} R)
    (S : Type w) [CommRing S] [Algebra R S] :
    Function.Surjective (omegaBaseChangeComparison A S) := by
  let T : Set (A.baseChange S).carrier :=
    baseChangeIncludeRight A S '' (A.augIdeal : Set A.carrier)
  have hideal : (A.baseChange S).augIdeal = Ideal.span T := by
    rw [baseChange_augIdeal_eq_map]
    rfl
  have hspan := (A.baseChange S).span_toCotangent_eq_top T hideal
  rw [← LinearMap.range_eq_top]
  apply top_unique
  rw [← hspan]
  apply Submodule.span_le.mpr
  rintro m ⟨x, hxT, rfl⟩
  obtain ⟨a, ha, hxa⟩ := hxT
  let aI : A.augIdeal := ⟨a, ha⟩
  refine ⟨1 ⊗ₜ[R] A.augIdeal.toCotangent aI, ?_⟩
  rw [omegaBaseChangeComparison_tmul, one_smul,
    omegaBaseChangeMap_toCotangent]
  apply congrArg (A.baseChange S).augIdeal.toCotangent
  apply Subtype.ext
  exact hxa

/-- Because the direct conormal comparison is always surjective, the full
base-change theorem is reduced exactly to its injectivity.  This isolates the
single remaining algebraic statement and removes all Kähler-instance
engineering from the production frontier. -/
theorem omegaBaseChangeMap_isBaseChange_iff_comparison_injective
    (A : AugmentedAlgebra.{u, v} R)
    (S : Type w) [CommRing S] [Algebra R S] :
    IsBaseChange S (omegaBaseChangeMap A S) ↔
      Function.Injective (omegaBaseChangeComparison A S) := by
  constructor
  · intro h
    have he : h.equiv.toLinearMap = omegaBaseChangeComparison A S := by
      ext x
      simp [omegaBaseChangeComparison_tmul]
    rw [← he]
    exact h.equiv.injective
  · intro hinj
    let e : TensorProduct R S A.omega ≃ₗ[S] (A.baseChange S).omega :=
      LinearEquiv.ofBijective (omegaBaseChangeComparison A S)
        ⟨hinj, omegaBaseChangeComparison_surjective A S⟩
    apply IsBaseChange.of_equiv e
    intro x
    change omegaBaseChangeComparison A S (1 ⊗ₜ[R] x) = _
    rw [omegaBaseChangeComparison_tmul, one_smul]

/-! ### Finiteness over a noetherian base -/

/-- If the coordinate ring is noetherian, the conormal module at an
augmentation is finite over the base.  Indeed the augmentation ideal has
finitely many generators over the coordinate ring, and its action on
`I / I²` factors through the augmentation. -/
theorem omega_finite_of_noetherian_carrier
    (A : AugmentedAlgebra.{u, v} R) [IsNoetherianRing A.carrier] :
    Module.Finite R A.omega := by
  classical
  obtain ⟨n, s, hs⟩ :=
    Submodule.fg_iff_exists_fin_generating_family.mp A.augIdeal.fg_of_isNoetherianRing
  have hmem (i : Fin n) : s i ∈ A.augIdeal := by
    rw [← hs]
    exact Submodule.subset_span (Set.mem_range_self i)
  let t : Fin n → A.omega := fun i ↦
    A.augIdeal.toCotangent ⟨s i, hmem i⟩
  apply Module.Finite.of_fg_top
  refine ⟨Finset.univ.image t, ?_⟩
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hspan := A.span_toCotangent_eq_top (Set.range s) hs.symm
  have hsets : Set.range t =
      {m : A.omega | ∃ x : A.augIdeal,
        (x : A.carrier) ∈ Set.range s ∧ A.augIdeal.toCotangent x = m} := by
    ext m
    simp only [Set.mem_range, Set.mem_setOf_eq, t]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨⟨s i, hmem i⟩, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨i, hi⟩, rfl⟩
      refine ⟨i, congrArg A.augIdeal.toCotangent ?_⟩
      exact Subtype.ext hi
  rw [hsets]
  exact hspan

/-- Over a noetherian ring, the dual of a finite module is finite.  We apply
this to `omega`; the proof embeds the dual into the dual of a finite free
module along a finite free presentation. -/
theorem lieAlg_finite_of_omega_finite
    (A : AugmentedAlgebra.{u, v} R) [IsNoetherianRing R]
    [Module.Finite R A.omega] : Module.Finite R A.lieAlg := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R A.omega
  exact Module.Finite.of_injective f.dualMap
    (LinearMap.dualMap_injective_of_surjective hf)

/-- A noetherian augmented algebra over a noetherian base has finite Lie
algebra, without a smoothness hypothesis. -/
theorem lieAlg_finite_of_noetherian
    (A : AugmentedAlgebra.{u, v} R) [IsNoetherianRing R]
    [IsNoetherianRing A.carrier] : Module.Finite R A.lieAlg := by
  letI : Module.Finite R A.omega := omega_finite_of_noetherian_carrier A
  exact lieAlg_finite_of_omega_finite A

/-! ### The conormal module at a smooth augmented point -/

/-- **At a smooth augmented algebra, `I/I²` is the pullback of Kähler
differentials to the marked point.**

For the augmentation `A → R`, the conormal exact sequence gives
`I/I² → R ⊗_A Ω[A/R] → Ω[R/R]`.  Formal smoothness of `A/R`
makes the first map injective, while `Ω[R/R] = 0` makes it surjective.  The
result is the affine algebraic form of `e⁺Ω¹_{G/S} = I/I²`. -/
def omegaEquivKaehlerBaseChange (A : AugmentedAlgebra.{u, v} R)
    [Algebra.Smooth R A.carrier] :
    letI : Algebra A.carrier R := A.aug.toRingHom.toAlgebra
    letI : IsScalarTower R A.carrier R :=
      IsScalarTower.of_algebraMap_eq fun r => (A.aug.commutes r).symm
    A.omega ≃ₗ[R]
      TensorProduct A.carrier R (KaehlerDifferential R A.carrier) := by
  letI : Algebra A.carrier R := A.aug.toRingHom.toAlgebra
  letI : IsScalarTower R A.carrier R :=
    IsScalarTower.of_algebraMap_eq fun r => (A.aug.commutes r).symm
  have hsurj : Function.Surjective (algebraMap A.carrier R) := by
    intro r
    exact ⟨algebraMap R A.carrier r, A.aug.commutes r⟩
  let f : A.omega →ₗ[R]
      TensorProduct A.carrier R (KaehlerDifferential R A.carrier) :=
    (KaehlerDifferential.kerCotangentToTensor R A.carrier R).restrictScalars R
  have hinj : Function.Injective f := by
    exact (Algebra.FormallySmooth.kerCotangentToTensor_injective_iff hsurj).2
      inferInstance
  have hsurj_f : Function.Surjective f := by
    intro y
    have hy : y ∈ LinearMap.ker
        (KaehlerDifferential.mapBaseChange R A.carrier R) := by
      exact (LinearMap.mem_ker.mpr (Subsingleton.elim _ _))
    have hyrange : y ∈ LinearMap.range
        (KaehlerDifferential.kerCotangentToTensor R A.carrier R) := by
      rw [KaehlerDifferential.range_kerCotangentToTensor R A.carrier R hsurj]
      exact hy
    obtain ⟨x, hx⟩ := hyrange
    exact ⟨x, hx⟩
  exact LinearEquiv.ofBijective f ⟨hinj, hsurj_f⟩

/-- For a smooth augmented algebra, the conormal module `I/I²` at the marked
point is finite. -/
theorem omega_finite_of_smooth (A : AugmentedAlgebra.{u, v} R)
    [Algebra.Smooth R A.carrier] : Module.Finite R A.omega := by
  letI : Algebra A.carrier R := A.aug.toRingHom.toAlgebra
  letI : IsScalarTower R A.carrier R :=
    IsScalarTower.of_algebraMap_eq fun r => (A.aug.commutes r).symm
  let e := omegaEquivKaehlerBaseChange A
  exact Module.Finite.equiv e.symm

/-- For a smooth augmented algebra, the conormal module `I/I²` at the marked
point is projective. -/
theorem omega_projective_of_smooth (A : AugmentedAlgebra.{u, v} R)
    [Algebra.Smooth R A.carrier] : Module.Projective R A.omega := by
  letI : Algebra A.carrier R := A.aug.toRingHom.toAlgebra
  letI : IsScalarTower R A.carrier R :=
    IsScalarTower.of_algebraMap_eq fun r => (A.aug.commutes r).symm
  let e := omegaEquivKaehlerBaseChange A
  exact Module.Projective.of_equiv e.symm

/-- The coordinate-ring Lie algebra of a smooth augmented algebra is finite. -/
theorem lieAlg_finite_of_smooth (A : AugmentedAlgebra.{u, v} R)
    [Algebra.Smooth R A.carrier] : Module.Finite R A.lieAlg := by
  letI : Module.Finite R A.omega := omega_finite_of_smooth A
  letI : Module.Projective R A.omega := omega_projective_of_smooth A
  infer_instance

/-- The coordinate-ring Lie algebra of a smooth augmented algebra is
projective. -/
theorem lieAlg_projective_of_smooth (A : AugmentedAlgebra.{u, v} R)
    [Algebra.Smooth R A.carrier] : Module.Projective R A.lieAlg := by
  letI : Module.Finite R A.omega := omega_finite_of_smooth A
  letI : Module.Projective R A.omega := omega_projective_of_smooth A
  infer_instance

/-! ### Dualization after scalar extension

The cotangent calculation in the preceding section supplies the geometric
module which must be transported under base change.  This section discharges
the independent linear-algebra step: for a finite free conormal module,
scalar extension commutes with taking its dual. -/

variable (S : Type w) [CommRing S] [Algebra R S]

/-- The canonical comparison from the Lie algebra of an augmented algebra to
the `S`-dual of the scalar-extended conormal module.  It sends a functional
`f : omega(A) → R` to the functional characterized by
`(1 ⊗ f)(1 ⊗ x) = algebraMap R S (f x)`. -/
noncomputable def lieAlgBaseChangeToDualTensor
    (A : AugmentedAlgebra.{u, v} R) :
    A.lieAlg →ₗ[R] Module.Dual S (TensorProduct R S A.omega) :=
  (TensorProduct.isBaseChange R A.omega S).toDual

@[simp] theorem lieAlgBaseChangeToDualTensor_apply_tmul
    (A : AugmentedAlgebra.{u, v} R) (f : A.lieAlg) (x : A.omega) :
    lieAlgBaseChangeToDualTensor S A f (1 ⊗ₜ[R] x) =
      algebraMap R S (f x) := by
  exact (TensorProduct.isBaseChange R A.omega S).toDual_comp_apply f x

/-- **Duals commute with scalar extension for the conormal module.**

When `omega(A)` is finite free, the preceding canonical comparison exhibits
`Dual_S(S ⊗_R omega(A))` as the scalar extension of `Lie(A)`.  This is the
dualization half of smooth Lie base change; the remaining geometric half is
the identification of the scalar-extended conormal module with the conormal
module of the base-changed augmented algebra. -/
theorem lieAlgBaseChangeToDualTensor_isBaseChange
    (A : AugmentedAlgebra.{u, v} R) [Module.Free R A.omega]
    [Module.Finite R A.omega] :
    IsBaseChange S (lieAlgBaseChangeToDualTensor S A) :=
  (TensorProduct.isBaseChange R A.omega S).dual

/-- Over a principal ideal domain, the conormal module of a smooth augmented
algebra is finite free.  Smoothness gives finite projectivity; projectivity
gives torsion-freeness over the domain, and the PID structure theorem then
gives freeness. -/
theorem omega_freeFinite_of_smooth_pid
    (A : AugmentedAlgebra.{u, v} R) [IsDomain R]
    [IsPrincipalIdealRing R] [Algebra.Smooth R A.carrier] :
    Module.Free R A.omega ∧ Module.Finite R A.omega := by
  letI : Module.Finite R A.omega := omega_finite_of_smooth A
  letI : Module.Projective R A.omega := omega_projective_of_smooth A
  exact ⟨Module.free_of_finite_type_torsion_free', inferInstance⟩

/-- Smooth Lie dualization over a PID needs no separately supplied module
hypothesis: the conormal module is automatically finite free. -/
theorem lieAlgBaseChangeToDualTensor_isBaseChange_of_smooth_pid
    (A : AugmentedAlgebra.{u, v} R) [IsDomain R]
    [IsPrincipalIdealRing R] [Algebra.Smooth R A.carrier] :
    IsBaseChange S (lieAlgBaseChangeToDualTensor S A) := by
  let h := omega_freeFinite_of_smooth_pid A
  letI : Module.Free R A.omega := h.1
  letI : Module.Finite R A.omega := h.2
  exact lieAlgBaseChangeToDualTensor_isBaseChange S A

/-! ### The universal derivation at the augmented point -/

/-- The `R`-linear projection of an element of an augmented algebra to the
augmentation ideal, `a ↦ a - aug(a)`. -/
def toAugIdeal (A : AugmentedAlgebra.{u, v} R) :
    A.carrier →ₗ[R] A.augIdeal where
  toFun a := ⟨a - algebraMap R A.carrier (A.aug a), by simp [mem_augIdeal]⟩
  map_add' a b := by
    apply Subtype.ext
    simp only [map_add, Submodule.coe_add]
    abel
  map_smul' r a := by
    apply Subtype.ext
    simp [Algebra.smul_def]
    rw [mul_sub]

/-- The universal first-order derivation at the augmented point,
`A → I/I²`, `a ↦ [a - aug(a)]`. -/
def universalAugDerivation (A : AugmentedAlgebra.{u, v} R) :
    A.carrier →ₗ[R] A.omega :=
  (A.augIdeal.toCotangent.restrictScalars R).comp A.toAugIdeal

@[simp] lemma toAugIdeal_one (A : AugmentedAlgebra.{u, v} R) :
    A.toAugIdeal 1 = 0 := by
  apply Subtype.ext
  simp [toAugIdeal]

@[simp] lemma toAugIdeal_algebraMap (A : AugmentedAlgebra.{u, v} R) (r : R) :
    A.toAugIdeal (algebraMap R A.carrier r) = 0 := by
  apply Subtype.ext
  simp [toAugIdeal]

@[simp] lemma universalAugDerivation_one (A : AugmentedAlgebra.{u, v} R) :
    A.universalAugDerivation 1 = 0 := by
  simp [universalAugDerivation]

@[simp] lemma universalAugDerivation_algebraMap
    (A : AugmentedAlgebra.{u, v} R) (r : R) :
    A.universalAugDerivation (algebraMap R A.carrier r) = 0 := by
  simp [universalAugDerivation]

@[simp] lemma universalAugDerivation_apply (A : AugmentedAlgebra.{u, v} R)
    (a : A.carrier) :
    A.universalAugDerivation a = A.augIdeal.toCotangent (A.toAugIdeal a) := rfl

/-- **Leibniz rule for the universal augmented derivation.** -/
theorem universalAugDerivation_mul (A : AugmentedAlgebra.{u, v} R)
    (a b : A.carrier) :
    A.universalAugDerivation (a * b) =
      A.aug a • A.universalAugDerivation b +
        A.aug b • A.universalAugDerivation a := by
  have hinside : A.toAugIdeal (a * b) =
      a • A.toAugIdeal b +
        algebraMap R A.carrier (A.aug b) • A.toAugIdeal a := by
    apply Subtype.ext
    change a * b - algebraMap R A.carrier (A.aug (a * b)) =
      a * (b - algebraMap R A.carrier (A.aug b)) +
        algebraMap R A.carrier (A.aug b) *
          (a - algebraMap R A.carrier (A.aug a))
    rw [map_mul, map_mul]
    ring
  rw [universalAugDerivation_apply, hinside, map_add, map_smul, map_smul,
    A.smul_omega_eq]
  simp

/-- A functional on `I/I²` gives the corresponding first-order augmented
algebra point `A → R[ε]`. -/
def tangentAlgHom (A : AugmentedAlgebra.{u, v} R) (ell : A.lieAlg) :
    A.carrier →ₐ[R] TrivSqZeroExt R R where
  toFun a := TrivSqZeroExt.inl (A.aug a) +
    TrivSqZeroExt.inr (ell (A.universalAugDerivation a))
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp [universalAugDerivation]
  map_add' a b := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [A.universalAugDerivation_mul, TrivSqZeroExt.snd_mul,
        mul_comm, add_comm]
  commutes' r := by
    ext
    · simp [TrivSqZeroExt.algebraMap_eq_inl']
    · simp [TrivSqZeroExt.algebraMap_eq_inl']

@[simp] lemma tangentAlgHom_fst (A : AugmentedAlgebra.{u, v} R)
    (ell : A.lieAlg) (a : A.carrier) :
    TrivSqZeroExt.fst (A.tangentAlgHom ell a) = A.aug a := by simp [tangentAlgHom]

@[simp] lemma tangentAlgHom_snd (A : AugmentedAlgebra.{u, v} R)
    (ell : A.lieAlg) (a : A.carrier) :
    TrivSqZeroExt.snd (A.tangentAlgHom ell a) =
      ell (A.universalAugDerivation a) := by simp [tangentAlgHom]

/-- On the augmentation ideal, the universal augmented derivation is the
canonical quotient map to `I/I²`. -/
theorem universalAugDerivation_of_mem (A : AugmentedAlgebra.{u, v} R)
    (x : A.augIdeal) :
    A.universalAugDerivation x.1 = A.augIdeal.toCotangent x := by
  rw [universalAugDerivation_apply]
  congr 1
  apply Subtype.ext
  simp [toAugIdeal, mem_augIdeal.mp x.2]

/-- The dual-number algebra point constructed from `ell` recovers `ell` on
the conormal generators.  This is the algebraic right-inverse identity needed
by the affine intrinsic/coordinate Lie comparison. -/
theorem tangentAlgHom_snd_of_augIdeal (A : AugmentedAlgebra.{u, v} R)
    (ell : A.lieAlg) (x : A.augIdeal) :
    TrivSqZeroExt.snd (A.tangentAlgHom ell x.1) =
      ell (A.augIdeal.toCotangent x) := by
  rw [tangentAlgHom_snd, universalAugDerivation_of_mem]

/-! ### Injectivity of the conormal comparison under scalar extension

The surjection `S ⊗_R ω(A) → ω(A_S)` of `omegaBaseChangeComparison` is
inverted by base-changing the universal augmented derivation.  Concretely
`s ⊗ a ↦ s ⊗ [a - ε(a)]` satisfies the augmented Leibniz rule over the new
base, hence kills `I_S²` and factors through `ω(A_S)`; the resulting map is a
left inverse on generators. -/

section BaseChangeConormal

variable (A : AugmentedAlgebra.{u, v} R) (S : Type w) [CommRing S] [Algebra R S]

/-- The scalar extension of the universal augmented derivation:
`S ⊗_R A → S ⊗_R ω(A)`, `s ⊗ a ↦ s ⊗ [a - ε(a)]`. -/
noncomputable def baseChangeAugDerivation :
    (A.baseChange S).carrier →ₗ[S] TensorProduct R S A.omega :=
  LinearMap.baseChange S A.universalAugDerivation

@[simp] theorem baseChangeAugDerivation_tmul (s : S) (a : A.carrier) :
    baseChangeAugDerivation A S (s ⊗ₜ[R] a) =
      s ⊗ₜ[R] A.universalAugDerivation a := rfl

/-- **Leibniz rule over the new base** for the base-changed universal
augmented derivation: the coefficients are read off by the new
augmentation. -/
theorem baseChangeAugDerivation_mul (z w : (A.baseChange S).carrier) :
    baseChangeAugDerivation A S (z * w) =
      (A.baseChange S).aug z • baseChangeAugDerivation A S w +
        (A.baseChange S).aug w • baseChangeAugDerivation A S z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul s a =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul t b =>
          have key : ∀ (u : S) (c : A.carrier) (r : R),
              (u ⊗ₜ[R] (r • A.universalAugDerivation c) :
                  TensorProduct R S A.omega)
                = (algebraMap R S r * u) ⊗ₜ[R] A.universalAugDerivation c := by
            intro u c r
            rw [← TensorProduct.smul_tmul, Algebra.smul_def]
          erw [Algebra.TensorProduct.tmul_mul_tmul]
          rw [baseChangeAugDerivation_tmul, baseChangeAugDerivation_tmul,
            baseChangeAugDerivation_tmul, baseChange_aug_tmul,
            baseChange_aug_tmul, A.universalAugDerivation_mul]
          rw [TensorProduct.tmul_add]
          simp only [key]
          rw [show algebraMap R S (A.aug a) * (s * t)
                = (s * algebraMap R S (A.aug a)) • t from by
                  rw [smul_eq_mul]; ring,
            show algebraMap R S (A.aug b) * (s * t)
                = (t * algebraMap R S (A.aug b)) • s from by
                  rw [smul_eq_mul]; ring,
            TensorProduct.smul_tmul', TensorProduct.smul_tmul']
      | add x y hx hy =>
          rw [mul_add, map_add, map_add, map_add, hx, hy, smul_add, add_smul]
          abel
  | add x y hx hy =>
      rw [add_mul, map_add, map_add, map_add, hx, hy, smul_add, add_smul]
      abel

/-- The base-changed universal derivation kills products of two functions
vanishing at the base-changed marked point, i.e. it kills `I_S²`. -/
theorem baseChangeAugDerivation_mul_eq_zero :
    ∀ z ∈ (A.baseChange S).augIdeal, ∀ w ∈ (A.baseChange S).augIdeal,
      baseChangeAugDerivation A S (z * w) = 0 := by
  intro z hz w hw
  rw [baseChangeAugDerivation_mul, mem_augIdeal.mp hz, mem_augIdeal.mp hw,
    zero_smul, zero_smul, add_zero]

/-- The canonical retraction `ω(A_S) → S ⊗_R ω(A)` obtained from the
base-changed universal augmented derivation. -/
noncomputable def omegaBaseChangeRetraction :
    (A.baseChange S).omega →ₗ[S] TensorProduct R S A.omega :=
  omegaLift (A.baseChange S) (TensorProduct R S A.omega)
    (baseChangeAugDerivation A S) (baseChangeAugDerivation_mul_eq_zero A S)

@[simp] theorem omegaBaseChangeRetraction_toCotangent
    (x : (A.baseChange S).augIdeal) :
    omegaBaseChangeRetraction A S
        ((A.baseChange S).augIdeal.toCotangent x) =
      baseChangeAugDerivation A S x.1 := rfl

/-- The retraction is a left inverse of the conormal comparison. -/
theorem omegaBaseChangeRetraction_comparison
    (x : TensorProduct R S A.omega) :
    omegaBaseChangeRetraction A S (omegaBaseChangeComparison A S x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s m =>
      obtain ⟨y, rfl⟩ := A.augIdeal.toCotangent_surjective m
      rw [omegaBaseChangeComparison_tmul, map_smul,
        omegaBaseChangeMap_toCotangent, omegaBaseChangeRetraction_toCotangent]
      show s • baseChangeAugDerivation A S ((1 : S) ⊗ₜ[R] (y : A.carrier)) = _
      rw [baseChangeAugDerivation_tmul, A.universalAugDerivation_of_mem y,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- **Injectivity of the conormal base-change comparison.** -/
theorem omegaBaseChangeComparison_injective :
    Function.Injective (omegaBaseChangeComparison A S) :=
  Function.LeftInverse.injective (omegaBaseChangeRetraction_comparison A S)

/-- **Conormal base change at the marked point.**  For every augmented
algebra and every scalar extension `R → S`, the canonical map
`ω(A) → ω(A_S)` exhibits `ω(A_S)` as the base change of `ω(A)`:
`ω(A ⊗_R S) = S ⊗_R ω(A)`.

This is the affine, marked-point form of `e^*Ω¹` commuting with base change,
proved here without any smoothness or finiteness hypothesis. -/
theorem omegaBaseChangeMap_isBaseChange :
    IsBaseChange S (omegaBaseChangeMap A S) :=
  (omegaBaseChangeMap_isBaseChange_iff_comparison_injective A S).mpr
    (omegaBaseChangeComparison_injective A S)

/-- The conormal comparison is an `S`-linear equivalence
`S ⊗_R ω(A) ≃ ω(A_S)`. -/
noncomputable def omegaBaseChangeEquiv :
    TensorProduct R S A.omega ≃ₗ[S] (A.baseChange S).omega :=
  LinearEquiv.ofBijective (omegaBaseChangeComparison A S)
    ⟨omegaBaseChangeComparison_injective A S,
      omegaBaseChangeComparison_surjective A S⟩

@[simp] theorem omegaBaseChangeEquiv_tmul (s : S) (x : A.omega) :
    omegaBaseChangeEquiv A S (s ⊗ₜ[R] x) = s • omegaBaseChangeMap A S x := rfl

theorem omegaBaseChangeEquiv_symm_omegaBaseChangeMap (x : A.omega) :
    (omegaBaseChangeEquiv A S).symm (omegaBaseChangeMap A S x) =
      (1 : S) ⊗ₜ[R] x := by
  apply (omegaBaseChangeEquiv A S).injective
  rw [LinearEquiv.apply_symm_apply, omegaBaseChangeEquiv_tmul, one_smul]

/-! ### Lie algebras commute with scalar extension

Composing the conormal base-change equivalence with the dualization theorem
gives the geometric statement: for a smooth pointed affine scheme over a
principal ideal domain, `Lie` commutes with arbitrary base change. -/

/-- The canonical comparison `Lie(A) → Lie(A_S)`: a functional on `ω(A)` is
sent to the functional on `ω(A_S)` obtained by transporting along the
conormal base-change equivalence. -/
noncomputable def lieAlgBaseChangeMap :
    A.lieAlg →ₗ[R] (A.baseChange S).lieAlg :=
  (((omegaBaseChangeEquiv A S).symm.dualMap : Module.Dual S
        (TensorProduct R S A.omega) ≃ₗ[S]
      Module.Dual S (A.baseChange S).omega).toLinearMap.restrictScalars R).comp
    (lieAlgBaseChangeToDualTensor S A)

/-- The defining formula: on the image of the conormal comparison the
base-changed functional is the scalar image of the original value. -/
@[simp] theorem lieAlgBaseChangeMap_apply_omegaBaseChangeMap
    (f : A.lieAlg) (x : A.omega) :
    lieAlgBaseChangeMap A S f (omegaBaseChangeMap A S x) =
      algebraMap R S (f x) := by
  show lieAlgBaseChangeToDualTensor S A f
      ((omegaBaseChangeEquiv A S).symm (omegaBaseChangeMap A S x)) = _
  rw [omegaBaseChangeEquiv_symm_omegaBaseChangeMap,
    lieAlgBaseChangeToDualTensor_apply_tmul]

/-- **Lie algebras commute with scalar extension** whenever the conormal
module is finite free: the canonical map exhibits `Lie(A_S)` as
`S ⊗_R Lie(A)`. -/
theorem lieAlgBaseChangeMap_isBaseChange
    [Module.Free R A.omega] [Module.Finite R A.omega] :
    IsBaseChange S (lieAlgBaseChangeMap A S) := by
  refine IsBaseChange.of_equiv
    ((lieAlgBaseChangeToDualTensor_isBaseChange S A).equiv ≪≫ₗ
      (omegaBaseChangeEquiv A S).symm.dualMap) ?_
  intro f
  show ((omegaBaseChangeEquiv A S).symm.dualMap)
      ((lieAlgBaseChangeToDualTensor_isBaseChange S A).equiv (1 ⊗ₜ[R] f)) = _
  rw [IsBaseChange.equiv_tmul, one_smul]
  rfl

/-- **Lie base change for smooth pointed affine schemes over a PID.**  No
module hypothesis is needed: smoothness over a principal ideal domain forces
the conormal module to be finite free. -/
theorem lieAlgBaseChangeMap_isBaseChange_of_smooth_pid
    [IsDomain R] [IsPrincipalIdealRing R] [Algebra.Smooth R A.carrier] :
    IsBaseChange S (lieAlgBaseChangeMap A S) := by
  let h := omega_freeFinite_of_smooth_pid A
  letI : Module.Free R A.omega := h.1
  letI : Module.Finite R A.omega := h.2
  exact lieAlgBaseChangeMap_isBaseChange A S

/-! ### Transport along an identification of the scalar extension

In geometry the scalar-extended chart is not literally `S ⊗_R A`; it is an
augmented `S`-algebra isomorphic to it.  These transported statements are the
form in which the theorems above are consumed. -/

/-- Transported conormal base change: if an augmented `S`-algebra `B` is
identified with the scalar extension of `A`, then `ω(B) = S ⊗_R ω(A)`. -/
noncomputable def omegaBaseChangeEquivOf
    (B : AugmentedAlgebra.{w, max v w} S) (e : Equiv (A.baseChange S) B) :
    TensorProduct R S A.omega ≃ₗ[S] B.omega :=
  (omegaBaseChangeEquiv A S).trans e.omegaEquiv

@[simp] theorem omegaBaseChangeEquivOf_tmul
    (B : AugmentedAlgebra.{w, max v w} S) (e : Equiv (A.baseChange S) B)
    (s : S) (x : A.omega) :
    omegaBaseChangeEquivOf A S B e (s ⊗ₜ[R] x) =
      e.omegaEquiv (s • omegaBaseChangeMap A S x) := rfl

/-- Transported Lie base change for a finite free conormal module. -/
noncomputable def lieAlgBaseChangeEquivOf
    (B : AugmentedAlgebra.{w, max v w} S) (e : Equiv (A.baseChange S) B)
    [Module.Free R A.omega] [Module.Finite R A.omega] :
    TensorProduct R S A.lieAlg ≃ₗ[S] B.lieAlg :=
  ((lieAlgBaseChangeMap_isBaseChange A S).equiv).trans
    e.omegaEquiv.symm.dualMap

@[simp] theorem omegaBaseChangeEquivOf_one_tmul
    (B : AugmentedAlgebra.{w, max v w} S) (e : Equiv (A.baseChange S) B)
    (x : A.omega) :
    omegaBaseChangeEquivOf A S B e ((1 : S) ⊗ₜ[R] x) =
      e.omegaEquiv (omegaBaseChangeMap A S x) := by
  rw [omegaBaseChangeEquivOf_tmul, one_smul]

/-- Evaluation formula for the transported Lie base change on the canonical
generators: the base-changed functional is the scalar image of the original
value. -/
theorem lieAlgBaseChangeEquivOf_one_tmul_apply
    (B : AugmentedAlgebra.{w, max v w} S) (e : Equiv (A.baseChange S) B)
    [Module.Free R A.omega] [Module.Finite R A.omega]
    (f : A.lieAlg) (x : A.omega) :
    lieAlgBaseChangeEquivOf A S B e ((1 : S) ⊗ₜ[R] f)
        (e.omegaEquiv (omegaBaseChangeMap A S x)) =
      algebraMap R S (f x) := by
  show ((lieAlgBaseChangeMap_isBaseChange A S).equiv ((1 : S) ⊗ₜ[R] f))
      (e.omegaEquiv.symm (e.omegaEquiv (omegaBaseChangeMap A S x))) = _
  rw [LinearEquiv.symm_apply_apply, IsBaseChange.equiv_tmul, one_smul,
    lieAlgBaseChangeMap_apply_omegaBaseChangeMap]

/-- Transported Lie base change for a smooth augmented algebra over a
principal ideal domain: no module hypothesis is needed. -/
noncomputable def lieAlgBaseChangeEquivOf_of_smooth_pid
    (B : AugmentedAlgebra.{w, max v w} S) (e : Equiv (A.baseChange S) B)
    [IsDomain R] [IsPrincipalIdealRing R] [Algebra.Smooth R A.carrier] :
    TensorProduct R S A.lieAlg ≃ₗ[S] B.lieAlg :=
  letI h := omega_freeFinite_of_smooth_pid A
  letI : Module.Free R A.omega := h.1
  letI : Module.Finite R A.omega := h.2
  lieAlgBaseChangeEquivOf A S B e

theorem lieAlgBaseChangeEquivOf_of_smooth_pid_one_tmul_apply
    (B : AugmentedAlgebra.{w, max v w} S) (e : Equiv (A.baseChange S) B)
    [IsDomain R] [IsPrincipalIdealRing R] [Algebra.Smooth R A.carrier]
    (f : A.lieAlg) (x : A.omega) :
    lieAlgBaseChangeEquivOf_of_smooth_pid A S B e ((1 : S) ⊗ₜ[R] f)
        (e.omegaEquiv (omegaBaseChangeMap A S x)) =
      algebraMap R S (f x) := by
  letI h := omega_freeFinite_of_smooth_pid A
  letI : Module.Free R A.omega := h.1
  letI : Module.Finite R A.omega := h.2
  exact lieAlgBaseChangeEquivOf_one_tmul_apply A S B e f x

end BaseChangeConormal

end AugmentedAlgebra

/-! ### The Lie algebra of a vector group

The vector group `V(O_S^σ) = 𝔸(σ; S)` of
`RequestProject/Crystalline/VectorGroupScheme.lean` has, over an affine base
`S = Spec R`, coordinate ring the polynomial algebra `R[x_i : i ∈ σ]`, and its
identity section is the origin.  We compute `ω` and `Lie` of that augmented
algebra: `ω = R^σ` and `Lie = (R^σ)^∨`, the expected answer (Messing, LNM 264,
Ch. I: `Lie V(M) = M^∨`). -/

section VectorGroup

open MvPolynomial

variable (σ : Type v) (R : Type u) [CommRing R]

/-- **The augmented algebra of the vector group `V(O^σ) = 𝔸(σ)`**: the
polynomial algebra `R[x_i : i ∈ σ]` with the augmentation "evaluate at the
origin", i.e. the identity section of the additive group law.  For
`σ = PUnit` this is `𝔾ₐ`. -/
def mvPolynomialAug : AugmentedAlgebra.{u, max u v} R where
  carrier := MvPolynomial σ R
  aug := MvPolynomial.aeval 0

@[simp] lemma mvPolynomialAug_aug (f : MvPolynomial σ R) :
    (mvPolynomialAug σ R).aug f = MvPolynomial.constantCoeff f := by
  simp [mvPolynomialAug, show (0 : σ → R) = fun _ => 0 from rfl, MvPolynomial.aeval_zero']

lemma X_mem_augIdeal (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R) ∈ (mvPolynomialAug σ R).augIdeal := by
  rw [AugmentedAlgebra.mem_augIdeal, mvPolynomialAug_aug]
  simp

/-- **The augmentation ideal of the polynomial algebra is generated by the
coordinates.** -/
lemma augIdeal_mvPolynomialAug :
    (mvPolynomialAug σ R).augIdeal
      = Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ R)) := by
  apply le_antisymm
  · intro f hf
    have hf0 : MvPolynomial.constantCoeff f = 0 := by
      simpa using! (AugmentedAlgebra.mem_augIdeal.mp hf)
    rw [← MvPolynomial.support_sum_monomial_coeff f]
    refine Ideal.sum_mem _ ?_
    intro m hm
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact (MvPolynomial.mem_support_iff.mp hm) hf0
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm0
    have hle : Finsupp.single i 1 ≤ m := by
      rw [Finsupp.single_le_iff]
      simp only [Finsupp.coe_zero, Pi.zero_apply] at hi
      omega
    have heq : MvPolynomial.monomial m (f.coeff m)
        = MvPolynomial.X i * MvPolynomial.monomial (m - Finsupp.single i 1)
            (f.coeff m) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, add_tsub_cancel_of_le hle]
    rw [heq]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact X_mem_augIdeal σ R i

/-- **The linear part of a polynomial**: the tuple of its partial derivatives at
the origin.  This is the derivation at the marked point which computes `ω`. -/
def linearPart : MvPolynomial σ R →ₗ[R] (σ → R) :=
  LinearMap.pi fun i => (MvPolynomial.lcoeff R 0).comp (MvPolynomial.pderiv i).toLinearMap

@[simp] lemma linearPart_apply (f : MvPolynomial σ R) (i : σ) :
    linearPart σ R f i = MvPolynomial.constantCoeff (MvPolynomial.pderiv i f) := rfl

@[simp] lemma linearPart_X [DecidableEq σ] (j : σ) :
    linearPart σ R (MvPolynomial.X j) = Pi.single j 1 := by
  classical
  funext i
  rw [linearPart_apply, MvPolynomial.pderiv_X]
  by_cases h : i = j
  · subst h; simp
  · rw [Pi.single_eq_of_ne (Ne.symm h), Pi.single_eq_of_ne h]
    simp

/-- The linear part kills products of functions vanishing at the origin, so it
descends to `ω`. -/
lemma linearPart_mul_eq_zero (a : MvPolynomial σ R)
    (ha : a ∈ (mvPolynomialAug σ R).augIdeal) (b : MvPolynomial σ R)
    (hb : b ∈ (mvPolynomialAug σ R).augIdeal) : linearPart σ R (a * b) = 0 := by
  have ha' : MvPolynomial.constantCoeff a = 0 := by
    simpa using! (AugmentedAlgebra.mem_augIdeal.mp ha)
  have hb' : MvPolynomial.constantCoeff b = 0 := by
    simpa using! (AugmentedAlgebra.mem_augIdeal.mp hb)
  funext i
  -- Mathlib Dec 2026: the derivation form times out searching for a `ℚ≥0`-module, so use the
  -- product rule for partial derivatives directly.
  rw [linearPart_apply, MvPolynomial.pderiv_mul, Pi.zero_apply, RingHom.map_add, RingHom.map_mul,
    RingHom.map_mul, ha', hb',
    zero_mul, mul_zero, add_zero]

/-- The `R`-linear map `ω(R[x_i]) → R^σ` induced by the linear part. -/
def coordsOfOmega : (mvPolynomialAug σ R).omega →ₗ[R] (σ → R) :=
  AugmentedAlgebra.omegaLift _ _ (linearPart σ R)
    (fun a ha b hb => linearPart_mul_eq_zero σ R a ha b hb)

variable [Fintype σ]

/-- The `R`-linear map `R^σ → ω(R[x_i])` sending the `i`-th basis vector to the
class of the coordinate `x_i`. -/
def omegaOfCoords : (σ → R) →ₗ[R] (mvPolynomialAug σ R).omega :=
  Fintype.linearCombination R
    (fun i => (mvPolynomialAug σ R).augIdeal.toCotangent ⟨MvPolynomial.X i, X_mem_augIdeal σ R i⟩)

/-- **The module of invariant differentials of a vector group.**

`ω(V(O^σ)) = I/I² ≅ R^σ` for a finite index set `σ`: the classes of the
coordinates `x_i` form a basis.  Dually (see `lieMvPolynomialEquiv`) the Lie
algebra of the vector group `V(O^σ)` is `(R^σ)^∨`, as in Messing, LNM 264,
Ch. I. -/
def omegaMvPolynomialEquiv : (mvPolynomialAug σ R).omega ≃ₗ[R] (σ → R) := by
  classical
  refine LinearEquiv.ofLinear (coordsOfOmega σ R) (omegaOfCoords σ R) ?_ ?_
  · refine LinearMap.ext fun c => ?_
    funext i
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      omegaOfCoords, Fintype.linearCombination_apply, map_sum, map_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · have h1 : linearPart σ R (MvPolynomial.X i) i = 1 := by
        rw [linearPart_apply, MvPolynomial.pderiv_X, Pi.single_eq_same]; simp
      show c i * linearPart σ R (MvPolynomial.X i) i = c i
      rw [h1, mul_one]
    · intro j _ hj
      have h0 : linearPart σ R (MvPolynomial.X j) i = 0 := by
        rw [linearPart_apply, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hj]; simp
      show c j * linearPart σ R (MvPolynomial.X j) i = 0
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  · refine LinearMap.ext_on (AugmentedAlgebra.span_toCotangent_eq_top _ _
      (augIdeal_mvPolynomialAug σ R)) ?_
    rintro _ ⟨x, ⟨i, hi⟩, rfl⟩
    obtain ⟨x, hx⟩ := x
    dsimp only at hi
    subst hi
    have hcoords : coordsOfOmega σ R
        ((mvPolynomialAug σ R).augIdeal.toCotangent ⟨MvPolynomial.X i, hx⟩)
        = Pi.single i 1 := by
      show linearPart σ R (MvPolynomial.X i) = _
      exact linearPart_X σ R i
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq, hcoords,
      omegaOfCoords, Fintype.linearCombination_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ i) h

/-- **The Lie algebra of a vector group**: `Lie(V(O^σ)) = (R^σ)^∨`. -/
def lieMvPolynomialEquiv :
    (mvPolynomialAug σ R).lieAlg ≃ₗ[R] Module.Dual R (σ → R) :=
  (omegaMvPolynomialEquiv σ R).dualMap.symm

end VectorGroup

/-! ### `𝔾ₐ`, products and base change -/

section Compatibilities

variable (R : Type u) [CommRing R]

/-- **The augmented algebra of `𝔾ₐ`**: `R[x]` with evaluation at the origin.
This is `mvPolynomialAug` for a one-element index set, matching
`VasiuICM.VectorGroup.Ga`. -/
abbrev gaAug : AugmentedAlgebra.{u, u} R := mvPolynomialAug PUnit.{u + 1} R

/-- **The module of invariant differentials of `𝔾ₐ` is `R`**, so
`Lie 𝔾ₐ = R^∨ ≅ R`. -/
def omegaGaEquiv : (gaAug R).omega ≃ₗ[R] R :=
  (omegaMvPolynomialEquiv PUnit.{u + 1} R).trans (LinearEquiv.funUnique _ _ _)

/-- **Compatibility of `ω` with products of vector groups.**

`ω(V(O^{σ ⊕ τ})) ≅ ω(V(O^σ)) × ω(V(O^τ))`.  On the scheme side this is the
isomorphism `VasiuICM.VectorGroup.prodIso`, `𝔸(σ ⊕ τ; S) ≅ 𝔸(σ; S) ×_S 𝔸(τ; S)`;
here it is the induced statement about invariant differentials. -/
def omegaMvPolynomialProd (σ τ : Type v) [Fintype σ] [Fintype τ] :
    (mvPolynomialAug (σ ⊕ τ) R).omega
      ≃ₗ[R] (mvPolynomialAug σ R).omega × (mvPolynomialAug τ R).omega :=
  (omegaMvPolynomialEquiv (σ ⊕ τ) R).trans
    ((LinearEquiv.sumArrowLequivProdArrow σ τ R R).trans
      ((omegaMvPolynomialEquiv σ R).symm.prodCongr (omegaMvPolynomialEquiv τ R).symm))

/-- **Compatibility of `ω` with base change.**

For an `R`-algebra `R'`, `ω` of the vector group over `R'` is the base change of
`ω` of the vector group over `R`:
`R' ⊗_R R^σ ≅ ω(V_{R'}(O^σ))`.  This is the base-change clause of §4 for vector
groups; on the scheme side it corresponds to
`VasiuICM.VectorGroup.baseChangeIso`. -/
def omegaMvPolynomialBaseChange (σ : Type v) [Fintype σ] [DecidableEq σ]
    (R' : Type w) [CommRing R'] [Algebra R R'] :
    TensorProduct R R' (σ → R) ≃ₗ[R'] (mvPolynomialAug σ R').omega :=
  (TensorProduct.piScalarRight R R' R' σ).trans (omegaMvPolynomialEquiv σ R').symm

end Compatibilities

end Lie
end Va3
