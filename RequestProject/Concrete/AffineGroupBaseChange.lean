import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import RequestProject.Concrete.AffineClosedSubgroup

set_option backward.isDefEq.respectTransparency false

/-!
# Base change of affine groups, morphisms and closed subgroups

This file makes the *generic fibre* (and more generally any scalar extension) of
an affine group of `RequestProject/Concrete/AffineGroupHopf.lean` an actual
**construction** rather than a caller-supplied Hopf algebra.  It implements
Prompt 2 of the current round; the exact pinned-Mathlib API used is recorded in
`AFFINE_GROUP_BASE_CHANGE_API_AUDIT.md`.

Contents:

* `AffineGroupHopf.baseChange G S` — the affine `S`-group `G_S = G ×_R S`, whose
  coordinate algebra is the actual tensor product `S ⊗[R] O(G)`.  Its Hopf
  structure is Mathlib's base-change Hopf structure and its finite type is
  *derived* from `Algebra.FiniteType.baseChange`; nothing is added as a
  hypothesis.
* `AffineGroupHopf.toBaseChange` — the canonical coordinate map
  `O(G) → O(G_S)`, `a ↦ 1 ⊗ a`, together with its counit and antipode
  compatibilities, which are theorems here.
* `AffineGroupHopf.Hom.baseChange` — base change of a morphism of affine
  groups, with `id_baseChange` and `comp_baseChange`.
* `AffineGroupHopf.pointsBaseChangeEquiv` — the point-level universal property:
  for an `S`-algebra `B` there is a group isomorphism
  `(G_S)(B) ≃* G(B)`, where the right-hand side views `B` as an `R`-algebra.
  Scalar extension does not change the functor of points on `S`-algebras.
* `HopfIdeal.baseChange` and `ClosedSubgroup.baseChange` — base change of Hopf
  ideals and of closed subgroups, with the point-level compatibility.
* `AffineGroupHopf.genericFibre` — for a domain `R` with fraction field `K`,
  the generic fibre `G_K := G ×_R K`.  This, and not a separately supplied
  coordinate Hopf algebra, is the object that later AE.3 work must use.
-/

namespace VasiuICM

universe u v w u₂ w₂

open TensorProduct

set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000

/-- A ring homomorphism between algebras whose base rings differ by scalar
extension.  This is the correctly typed replacement for forcing quotient
chart restriction maps into a common-base `AlgHom`. -/
structure ScalarExtensionAlgHom
    (R : Type u) (S : Type u₂) (A : Type v) (B : Type w₂)
    [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra S B] (baseMap : R →+* S) where
  toRingHom : A →+* B
  commutes' : ∀ r : R,
    toRingHom (algebraMap R A r) = algebraMap S B (baseMap r)

namespace ScalarExtensionAlgHom

variable {R : Type u} {S : Type u₂} {A : Type v} {B : Type w₂}
variable [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra S B] (baseMap : R →+* S)

instance : CoeFun (ScalarExtensionAlgHom R S A B baseMap) (fun _ ↦ A → B) :=
  ⟨fun f ↦ f.toRingHom⟩

@[simp]
theorem commutes (f : ScalarExtensionAlgHom R S A B baseMap) (r : R) :
    f (algebraMap R A r) = algebraMap S B (baseMap r) :=
  f.commutes' r

/-- Extend a cross-base algebra homomorphism to the tensor base change.  The
explicit equality records that its base map is the installed `R`-algebra map
on `S`; no `R`-algebra structure on `B` is exposed or chosen by callers. -/
noncomputable def baseChange [Algebra R S]
    (f : ScalarExtensionAlgHom R S A B baseMap)
    (hbase : baseMap = algebraMap R S) :
    S ⊗[R] A →ₐ[S] B := by
  let composite : R →+* B := (algebraMap S B).comp (algebraMap R S)
  letI : Algebra R B := composite.toAlgebra
  letI : IsScalarTower R S B :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let g : A →ₐ[R] B :=
    { toRingHom := f.toRingHom
      commutes' := fun r => by
        change f.toRingHom (algebraMap R A r) =
          algebraMap S B (algebraMap R S r)
        rw [f.commutes', hbase] }
  exact Algebra.TensorProduct.lift (Algebra.ofId S B) g
    (fun _ _ => Commute.all _ _)

@[simp]
theorem baseChange_tmul [Algebra R S]
    (f : ScalarExtensionAlgHom R S A B baseMap)
    (hbase : baseMap = algebraMap R S) (s : S) (a : A) :
    f.baseChange baseMap hbase (s ⊗ₜ[R] a) =
      algebraMap S B s * f a := by
  simp [baseChange]

end ScalarExtensionAlgHom

/-! ## Base change at the level of plain algebras

These two facts are about Mathlib objects only; they are the algebraic content
of the point-level universal property proved further below. -/

namespace AffineGroupBaseChange

variable {R : Type u} [CommRing R] (S : Type u₂) [CommRing S] [Algebra R S]
  (A : Type v) [CommRing A] [Algebra R A]
  (B : Type w) [CommRing B] [Algebra S B] [Algebra R B] [IsScalarTower R S B]

/-- Scalar extension commutes canonically with taking an algebra tensor
square.  This is the comparison used by quotient-chart Hopf descent. -/
noncomputable def tensorSquareBaseChangeEquiv :
    S ⊗[R] (A ⊗[R] A) ≃ₐ[S] (S ⊗[R] A) ⊗[S] (S ⊗[R] A) :=
  ((Algebra.TensorProduct.cancelBaseChange R S S (S ⊗[R] A) A).trans
    (Algebra.TensorProduct.assoc R R S S A A)).symm

@[simp]
theorem tensorSquareBaseChangeEquiv_tmul (s : S) (a b : A) :
    tensorSquareBaseChangeEquiv S A (s ⊗ₜ[R] (a ⊗ₜ[R] b)) =
      (s ⊗ₜ[R] a) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] b) :=
  rfl

/-- **Tensor-hom adjunction for a base-changed algebra.**

`Hom_S(S ⊗_R A, B) ≃ Hom_R(A, B)`: an `S`-algebra homomorphism out of the base
change is the same thing as an `R`-algebra homomorphism out of `A`.  The forward
map is restriction along the canonical map `a ↦ 1 ⊗ a`. -/
noncomputable def algHomEquiv : ((S ⊗[R] A) →ₐ[S] B) ≃ (A →ₐ[R] B) where
  toFun f := (f.restrictScalars R).comp Algebra.TensorProduct.includeRight
  invFun g := Algebra.TensorProduct.lift (Algebra.ofId S B) g fun _ _ => Commute.all _ _
  left_inv f := by
    apply Algebra.TensorProduct.ext'
    intro s a
    have h : (s ⊗ₜ[R] a : S ⊗[R] A) = (algebraMap S (S ⊗[R] A)) s * ((1 : S) ⊗ₜ[R] a) := by
      simp [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]
    conv_rhs => rw [h, map_mul, AlgHom.commutes]
    simp [Algebra.ofId_apply]
  right_inv g := by ext a; simp

@[simp]
theorem algHomEquiv_apply (f : (S ⊗[R] A) →ₐ[S] B) (a : A) :
    algHomEquiv S A B f a = f ((1 : S) ⊗ₜ[R] a) := rfl

@[simp]
theorem algHomEquiv_symm_apply (g : A →ₐ[R] B) (s : S) (a : A) :
    (algHomEquiv S A B).symm g (s ⊗ₜ[R] a) = algebraMap S B s * g a := rfl

variable (A' : Type v) [CommRing A'] [HopfAlgebra R A']

/-- **The convolution product is computed by the same formula before and after
base change.**  For `S`-algebra homomorphisms `f, g : S ⊗_R A → B`, evaluating
their convolution product on `1 ⊗ a` gives the convolution product of the
restricted `R`-algebra homomorphisms evaluated on `a`.

This is the computational heart of the point-level universal property: the
comultiplication of the base-changed Hopf algebra on `1 ⊗ a` is the image of the
comultiplication of `a`. -/
theorem mul_map_comul_one_tmul (f g : (S ⊗[R] A') →ₐ[S] B) (a : A') :
    (LinearMap.mul' S B) (TensorProduct.map (f : (S ⊗[R] A') →ₗ[S] B) (g : (S ⊗[R] A') →ₗ[S] B)
        (Coalgebra.comul (R := S) ((1 : S) ⊗ₜ[R] a)))
      = (LinearMap.mul' R B) (TensorProduct.map
          ((algHomEquiv S A' B f : A' →ₐ[R] B) : A' →ₗ[R] B)
          ((algHomEquiv S A' B g : A' →ₐ[R] B) : A' →ₗ[R] B)
          (Coalgebra.comul (R := R) a)) := by
  have h : Coalgebra.comul (R := S) ((1 : S) ⊗ₜ[R] a : S ⊗[R] A') =
      (AlgebraTensorModule.tensorTensorTensorComm R S R S S S A' A')
        ((Coalgebra.comul (R := S) (1 : S)) ⊗ₜ[R] (Coalgebra.comul (R := R) a)) := rfl
  rw [h]
  have h1 : Coalgebra.comul (R := S) (1 : S) = (1 : S) ⊗ₜ[S] (1 : S) := by simp
  rw [h1]
  induction Coalgebra.comul (R := R) a using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add p q hp hq => simp [hp, hq, tmul_add]

end AffineGroupBaseChange

/-! ## Kernel of base change along a surjective base map -/

section SurjectiveBaseChangeKernel

variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] [Algebra R A]
variable (S : Type u₂) [CommRing S] [Algebra R S]

/-- **Base change along a surjective base map is a quotient.**

If `R → S` is surjective with kernel `K`, then the canonical algebra map
`A → S ⊗[R] A` has kernel exactly the extension `K · A`.  This is the
ring-theoretic content of "restricting a chart to a closed subscheme of the
base kills exactly the equations of that closed subscheme". -/
theorem ker_includeRight (hS : Function.Surjective (algebraMap R S)) :
    RingHom.ker (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom =
      Ideal.map (algebraMap R A) (RingHom.ker (algebraMap R S)) := by
  classical
  have hfac :
      (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A) =
        (Algebra.TensorProduct.map (Algebra.ofId R S) (AlgHom.id R A)).comp
          (Algebra.TensorProduct.lid R A).symm.toAlgHom := by
    apply AlgHom.ext; intro a; simp
  have hkerR :
      RingHom.ker (Algebra.TensorProduct.map (Algebra.ofId R S) (AlgHom.id R A)).toRingHom =
        Ideal.map (Algebra.TensorProduct.includeLeft :
            R →ₐ[R] R ⊗[R] A).toRingHom (RingHom.ker (Algebra.ofId R S).toRingHom) :=
    Algebra.TensorProduct.rTensor_ker (Algebra.ofId R S) hS
  have hcomp :
      ((Algebra.TensorProduct.lid R A).toAlgHom.comp
          (Algebra.TensorProduct.includeLeft : R →ₐ[R] R ⊗[R] A)) =
        Algebra.ofId R A := by
    apply AlgHom.ext; intro r
    simp [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
  apply le_antisymm
  · intro a ha
    simp only [RingHom.mem_ker] at ha
    simp only [hfac, AlgHom.comp_apply] at ha
    have h2 : (Algebra.TensorProduct.lid R A).symm a ∈
        Ideal.map (Algebra.TensorProduct.includeLeft : R →ₐ[R] R ⊗[R] A).toRingHom
          (RingHom.ker (Algebra.ofId R S).toRingHom) := by
      rw [← hkerR]; exact ha
    have hle :
        Ideal.map (Algebra.TensorProduct.includeLeft : R →ₐ[R] R ⊗[R] A).toRingHom
            (RingHom.ker (Algebra.ofId R S).toRingHom) ≤
          Ideal.comap (Algebra.TensorProduct.lid R A).toAlgHom.toRingHom
            (Ideal.map (algebraMap R A) (RingHom.ker (algebraMap R S))) := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      simp only [Ideal.mem_comap]
      have hr' : (Algebra.TensorProduct.lid R A).toAlgHom.toRingHom
          ((Algebra.TensorProduct.includeLeft : R →ₐ[R] R ⊗[R] A) r) =
          algebraMap R A r :=
        congrArg (fun φ : R →ₐ[R] A => φ r) hcomp
      erw [hr']
      exact Ideal.mem_map_of_mem _ hr
    have h3 := hle h2
    simp only [Ideal.mem_comap] at h3
    simpa using! h3
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    simp only [Ideal.mem_comap, RingHom.mem_ker] at *
    show (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A)
      (algebraMap R A r) = 0
    have hcm : (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A)
        (algebraMap R A r) = algebraMap R (S ⊗[R] A) r := by
      rw [AlgHom.commutes]
    rw [hcm, IsScalarTower.algebraMap_apply R S (S ⊗[R] A), hr, map_zero]

end SurjectiveBaseChangeKernel


/-! ## Base change of Hopf ideals -/

namespace HopfIdeal

variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] [HopfAlgebra R A]
  (S : Type u₂) [CommRing S] [Algebra R S]

/-- The ideal of `S ⊗[R] A` generated by the image of an ideal `I` of `A` under
the canonical map `a ↦ 1 ⊗ a`. -/
noncomputable def baseChangeIdeal (I : Ideal A) : Ideal (S ⊗[R] A) :=
  Ideal.map (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A) I

theorem one_tmul_mem_baseChangeIdeal {I : Ideal A} {a : A} (ha : a ∈ I) :
    (1 : S) ⊗ₜ[R] a ∈ baseChangeIdeal S I :=
  Ideal.mem_map_of_mem _ ha

/-- Left range summand of the coideal tensor transport; isolated so its
finite tensor induction has its own fixed elaboration budget. -/
theorem tensorTensorTensorComm_mem_idealTensorSum_left {I : Ideal A}
    (u : (I.restrictScalars R) ⊗[R] A) :
    (AlgebraTensorModule.tensorTensorTensorComm R S R S S S A A)
      (((1 : S) ⊗ₜ[S] (1 : S)) ⊗ₜ[R]
        (TensorProduct.map (I.restrictScalars R).subtype
          (LinearMap.id (R := R) (M := A)) u))
      ∈ idealTensorSum S (baseChangeIdeal S I) := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero, tmul_zero, Submodule.zero_mem]
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
      Submodule.coe_subtype, AlgebraTensorModule.tensorTensorTensorComm_tmul]
    exact tmul_mem_idealTensorSum_left (one_tmul_mem_baseChangeIdeal S a.2) _
  | add p q hp hq =>
    rw [map_add, tmul_add, map_add]
    exact Submodule.add_mem _ hp hq

/-- Right range summand of the same actual coideal transport. -/
theorem tensorTensorTensorComm_mem_idealTensorSum_right {I : Ideal A}
    (u : A ⊗[R] (I.restrictScalars R)) :
    (AlgebraTensorModule.tensorTensorTensorComm R S R S S S A A)
      (((1 : S) ⊗ₜ[S] (1 : S)) ⊗ₜ[R]
        (TensorProduct.map (LinearMap.id (R := R) (M := A))
          (I.restrictScalars R).subtype u))
      ∈ idealTensorSum S (baseChangeIdeal S I) := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero, tmul_zero, Submodule.zero_mem]
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
      Submodule.coe_subtype, AlgebraTensorModule.tensorTensorTensorComm_tmul]
    exact tmul_mem_idealTensorSum_right _ (one_tmul_mem_baseChangeIdeal S b.2)
  | add p q hp hq =>
    rw [map_add, tmul_add, map_add]
    exact Submodule.add_mem _ hp hq

/-- Transport of the coideal condition through the same native tensor
reassociation, assembled from its two independently checked range summands. -/
theorem tensorTensorTensorComm_mem_idealTensorSum {I : Ideal A} {t : A ⊗[R] A}
    (ht : t ∈ idealTensorSum R I) :
    (AlgebraTensorModule.tensorTensorTensorComm R S R S S S A A)
        (((1 : S) ⊗ₜ[S] (1 : S)) ⊗ₜ[R] t)
      ∈ idealTensorSum S (baseChangeIdeal S I) := by
  obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := Submodule.mem_sup.mp ht
  obtain ⟨u₁, rfl⟩ := ht₁
  obtain ⟨u₂, rfl⟩ := ht₂
  rw [tmul_add, map_add]
  exact Submodule.add_mem _
    (tensorTensorTensorComm_mem_idealTensorSum_left S u₁)
    (tensorTensorTensorComm_mem_idealTensorSum_right S u₂)

/-- **Base change of a Hopf ideal.**

The extension of a Hopf ideal `I ⊆ A` to the base-changed Hopf algebra
`S ⊗[R] A` is again a Hopf ideal: all three conditions are *proved* from the
corresponding conditions for `I` and the explicit formulas for the
comultiplication, counit and antipode of a base-changed Hopf algebra. -/
noncomputable def baseChange (I : HopfIdeal R A) : HopfIdeal S (S ⊗[R] A) where
  toIdeal := baseChangeIdeal (R := R) S I.toIdeal
  comul_mem := by
    have h : baseChangeIdeal (R := R) S I.toIdeal
        ≤ comulPreimageIdeal S (baseChangeIdeal (R := R) S I.toIdeal) := by
      refine Ideal.map_le_iff_le_comap.mpr ?_
      intro b hb
      simp only [Ideal.mem_comap, mem_comulPreimageIdeal]
      have hcomul : Coalgebra.comul (R := S)
            (Algebra.TensorProduct.includeRight b : S ⊗[R] A)
          = (AlgebraTensorModule.tensorTensorTensorComm R S R S S S A A)
            (((1 : S) ⊗ₜ[S] (1 : S)) ⊗ₜ[R] (Coalgebra.comul (R := R) b)) := by
        show Coalgebra.comul (R := S) ((1 : S) ⊗ₜ[R] b) = _
        rw [TensorProduct.comul_tmul]
        congr 1
      erw [hcomul]
      exact tensorTensorTensorComm_mem_idealTensorSum S (I.comul_mem b hb)
    exact fun a ha => h ha
  counit_zero := by
    have h : baseChangeIdeal (R := R) S I.toIdeal ≤ augmentationIdeal S (S ⊗[R] A) := by
      refine Ideal.map_le_iff_le_comap.mpr ?_
      intro b hb
      simp only [Ideal.mem_comap, mem_augmentationIdeal]
      show Coalgebra.counit (R := S) ((1 : S) ⊗ₜ[R] b) = 0
      rw [TensorProduct.counit_tmul, I.counit_zero b hb]
      simp
    exact fun a ha => h ha
  antipode_mem := by
    have h : baseChangeIdeal (R := R) S I.toIdeal
        ≤ Ideal.comap (AffineGroupPoints.antipodeAlgHom S (S ⊗[R] A))
            (baseChangeIdeal (R := R) S I.toIdeal) := by
      refine Ideal.map_le_iff_le_comap.mpr ?_
      intro b hb
      simp only [Ideal.mem_comap, AffineGroupPoints.antipodeAlgHom_apply]
      have hS : HopfAlgebra.antipode S ((1 : S) ⊗ₜ[R] b)
          = (1 : S) ⊗ₜ[R] HopfAlgebra.antipode R b := by
        rw [TensorProduct.antipode_def]
        simp
      show HopfAlgebra.antipode S ((1 : S) ⊗ₜ[R] b) ∈ _
      rw [hS]
      exact one_tmul_mem_baseChangeIdeal (R := R) S (I.antipode_mem b hb)
    exact fun a ha => h ha

@[simp]
theorem baseChange_toIdeal (I : HopfIdeal R A) :
    (I.baseChange S).toIdeal = baseChangeIdeal S I.toIdeal := rfl

/-- Base change commutes with sums of Hopf ideals.  Geometrically, scalar
extension preserves the scheme-theoretic intersection of the corresponding
closed subgroups. -/
theorem baseChange_sup (I J : HopfIdeal R A) :
    (HopfIdeal.sup I J).baseChange S =
      HopfIdeal.sup (I.baseChange S) (J.baseChange S) := by
  apply HopfIdeal.ext
  simp [baseChangeIdeal, HopfIdeal.sup, Ideal.map_sup]

/-- Hopf-ideal extension/contraction descent for scalar extension.  This is the
algebraic form of descent for arbitrary closed subgroups after base change:
every Hopf ideal in `S ⊗[R] A` is the scalar extension of a Hopf ideal in `A`.
-/
structure BaseChangeDescent where
  contract : HopfIdeal S (S ⊗[R] A) → HopfIdeal R A
  baseChange_contract :
    ∀ J : HopfIdeal S (S ⊗[R] A), (contract J).baseChange S = J

end HopfIdeal

namespace AffineGroupHopf

variable {R : Type u} [CommRing R]

/-! ## The base-changed affine group -/

/-- **Base change of an affine group along `R → S`.**

The coordinate algebra of `G_S = G ×_R S` is the actual tensor product
`S ⊗[R] O(G)`; its commutative-ring, Hopf-algebra and finite-type structures are
all *derived* (Mathlib's `TensorProduct.instHopfAlgebra` and
`Algebra.FiniteType.baseChange`), never supplied by the caller. -/
noncomputable def baseChange (G : AffineGroupHopf.{u, v} R) (S : Type u₂) [CommRing S]
    [Algebra R S] : AffineGroupHopf.{u₂, max u₂ v} S where
  Coord := S ⊗[R] G.Coord

@[simp]
theorem baseChange_Coord (G : AffineGroupHopf.{u, v} R) (S : Type u₂) [CommRing S] [Algebra R S] :
    (G.baseChange S).Coord = (S ⊗[R] G.Coord) := rfl

section Instances

variable (G : AffineGroupHopf.{u, v} R) (S : Type u₂) [CommRing S] [Algebra R S]

/-- The coordinate algebra of `G_S` is an `R`-algebra: the base-changed
coordinate algebra is a tensor product over `R`. -/
instance : Algebra R (G.baseChange S).Coord :=
  inferInstanceAs (Algebra R (S ⊗[R] G.Coord))

/-- The `R`- and `S`-algebra structures on `O(G_S)` are compatible. -/
instance : IsScalarTower R S (G.baseChange S).Coord :=
  inferInstanceAs (IsScalarTower R S (S ⊗[R] G.Coord))

end Instances

/-- **The canonical coordinate map `O(G) → O(G_S)`**, `a ↦ 1 ⊗ a`.  This is the
actual base-change map; it is an `R`-algebra homomorphism. -/
def toBaseChange (G : AffineGroupHopf.{u, v} R) (S : Type u₂) [CommRing S] [Algebra R S] :
    G.Coord →ₐ[R] (G.baseChange S).Coord :=
  Algebra.TensorProduct.includeRight

@[simp]
theorem toBaseChange_apply (G : AffineGroupHopf.{u, v} R) (S : Type u₂) [CommRing S] [Algebra R S]
    (a : G.Coord) : G.toBaseChange S a = (1 : S) ⊗ₜ[R] a := rfl

/-- Faithfully flat scalar extension makes the canonical coordinate map
`O(G) → O(G_S)` injective. -/
theorem toBaseChange_injective_of_faithfullyFlat
    (G : AffineGroupHopf.{u, v} R) (S : Type u₂) [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] :
    Function.Injective (G.toBaseChange S) :=
  Module.FaithfullyFlat.tensorProduct_mk_injective G.Coord

/-! ## Structure compatibilities of the canonical map -/

section Compat

variable (G : AffineGroupHopf.{u, v} R) (S : Type u₂) [CommRing S] [Algebra R S]

/-- **The canonical map is compatible with the counits**: `ε_S(1 ⊗ a) = ε_R(a)`
in `S`.  This is a theorem about the actual base change, not a field. -/
theorem counit_toBaseChange (a : G.Coord) :
    Coalgebra.counit (R := S) (G.toBaseChange S a)
      = algebraMap R S (Coalgebra.counit (R := R) a) := by
  show Coalgebra.counit (R := S) ((1 : S) ⊗ₜ[R] a) = _
  rw [TensorProduct.counit_tmul]
  simp [Algebra.smul_def]

/-- **The canonical map is compatible with the antipodes**:
`S_S(1 ⊗ a) = 1 ⊗ S_R(a)`.  This is a theorem about the actual base change, not
a field. -/
theorem antipode_toBaseChange (a : G.Coord) :
    HopfAlgebra.antipode S (G.toBaseChange S a)
      = G.toBaseChange S (HopfAlgebra.antipode R a) := by
  show HopfAlgebra.antipode S ((1 : S) ⊗ₜ[R] a) = (1 : S) ⊗ₜ[R] HopfAlgebra.antipode R a
  rw [TensorProduct.antipode_def]
  simp

end Compat

/-! ## Base change of morphisms -/

namespace Hom

variable {G : AffineGroupHopf.{u, v} R} {H : AffineGroupHopf.{u, w} R}
  {K : AffineGroupHopf.{u, w₂} R} (S : Type u₂) [CommRing S] [Algebra R S]

/-- **Base change of a morphism of affine groups** along `R → S`.

Contravariantly this is `id_S ⊗ φ` on coordinate algebras, which is Mathlib's
`Bialgebra.TensorProduct.map`; in particular it is again a bialgebra
homomorphism, so it is again a morphism of affine groups. -/
noncomputable def baseChange (φ : AffineGroupHopf.Hom G H) :
    AffineGroupHopf.Hom (G.baseChange S) (H.baseChange S) :=
  Bialgebra.TensorProduct.map (BialgHom.id S S) φ

@[simp]
theorem baseChange_tmul (φ : AffineGroupHopf.Hom G H) (s : S) (b : H.Coord) :
    (φ.baseChange S) (s ⊗ₜ[R] b) = s ⊗ₜ[R] φ b :=
  Bialgebra.TensorProduct.map_tmul _ _ _ _

/-- Base change commutes with inversion on canonical coordinate generators.
This is the scalar-extension form of antipode compatibility needed when
comparing the inverse factor in a conjugation map. -/
theorem baseChange_antipode_toBaseChange (φ : AffineGroupHopf.Hom G H) (b : H.Coord) :
    (φ.baseChange S) (HopfAlgebra.antipode S (H.toBaseChange S b)) =
      G.toBaseChange S (HopfAlgebra.antipode R (φ b)) := by
  show (φ.baseChange S) (HopfAlgebra.antipode S ((1 : S) ⊗ₜ[R] b)) =
    (1 : S) ⊗ₜ[R] HopfAlgebra.antipode R (φ b)
  rw [TensorProduct.antipode_def]
  simp
  calc
    (φ.baseChange S) ((1 : S) ⊗ₜ[R] HopfAlgebra.antipode R b) =
        (1 : S) ⊗ₜ[R] φ (HopfAlgebra.antipode R b) :=
      baseChange_tmul S φ 1 (HopfAlgebra.antipode R b)
    _ = (1 : S) ⊗ₜ[R] HopfAlgebra.antipode R (φ b) := by
      congr 1
      exact LinearMap.congr_fun (bialgHom_comp_antipode φ) b

/-- Base change of the canonical coordinate map: `φ_S ∘ (1 ⊗ ·) = (1 ⊗ ·) ∘ φ`. -/
theorem baseChange_toBaseChange (φ : AffineGroupHopf.Hom G H) (b : H.Coord) :
    (φ.baseChange S) (H.toBaseChange S b) = G.toBaseChange S (φ b) :=
  baseChange_tmul S φ 1 b

/-- **Base change preserves identities.** -/
@[simp]
theorem id_baseChange (G : AffineGroupHopf.{u, v} R) :
    (AffineGroupHopf.Hom.id G).baseChange S = AffineGroupHopf.Hom.id (G.baseChange S) := by
  refine AffineGroupHopf.Hom.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul s a =>
    rw [baseChange_tmul]
    rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq]

/-- **Base change preserves composition.** -/
@[simp]
theorem comp_baseChange (ψ : AffineGroupHopf.Hom H K) (φ : AffineGroupHopf.Hom G H) :
    (AffineGroupHopf.Hom.comp ψ φ).baseChange S
      = AffineGroupHopf.Hom.comp (ψ.baseChange S) (φ.baseChange S) := by
  refine AffineGroupHopf.Hom.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul s a =>
    show (AffineGroupHopf.Hom.comp ψ φ).baseChange S (s ⊗ₜ[R] a) = _
    rw [baseChange_tmul]
    show _ = (φ.baseChange S) ((ψ.baseChange S) (s ⊗ₜ[R] a))
    rw [baseChange_tmul, baseChange_tmul]
    rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq]

end Hom

/-! ## The point-level universal property of base change -/

section Points

variable (G : AffineGroupHopf.{u, v} R) (S : Type u₂) [CommRing S] [Algebra R S]
  (B : Type w) [CommRing B] [Algebra S B] [Algebra R B] [IsScalarTower R S B]

/-- **The point functor is unchanged by base change.**

For every `S`-algebra `B` the `B`-points of the base-changed group `G_S` are the
`B`-points of `G` itself, `B` being viewed as an `R`-algebra:

```text
(G ×_R S)(B)  ≃*  G(B).
```

The underlying bijection is the tensor-hom adjunction
`Hom_S(S ⊗_R O(G), B) ≃ Hom_R(O(G), B)`; multiplicativity says that the
convolution product — that is, the group law — is respected. -/
noncomputable def pointsBaseChangeEquiv : (G.baseChange S).Points B ≃* G.Points B where
  toFun f := Points.ofAlgHom
    (AffineGroupBaseChange.algHomEquiv S G.Coord B (Points.toAlgHom f))
  invFun g := Points.ofAlgHom
    ((AffineGroupBaseChange.algHomEquiv S G.Coord B).symm (Points.toAlgHom g))
  left_inv f := by
    apply Points.toAlgHom_injective
    exact (AffineGroupBaseChange.algHomEquiv S G.Coord B).left_inv (Points.toAlgHom f)
  right_inv g := by
    apply Points.toAlgHom_injective
    exact (AffineGroupBaseChange.algHomEquiv S G.Coord B).right_inv (Points.toAlgHom g)
  map_mul' f g := by
    apply Points.ext
    intro a
    show ((f * g) ((1 : S) ⊗ₜ[R] a) : B) = _
    rw [Points.mul_apply, Points.mul_apply]
    exact AffineGroupBaseChange.mul_map_comul_one_tmul (S := S) (A' := G.Coord) (B := B)
      (Points.toAlgHom f) (Points.toAlgHom g) a

@[simp]
theorem pointsBaseChangeEquiv_apply (f : (G.baseChange S).Points B) (a : G.Coord) :
    (pointsBaseChangeEquiv G S B f) a = f (G.toBaseChange S a) := rfl

@[simp]
theorem pointsBaseChangeEquiv_symm_apply (g : G.Points B) (s : S) (a : G.Coord) :
    ((pointsBaseChangeEquiv G S B).symm g) (s ⊗ₜ[R] a) = algebraMap S B s * g a := rfl

/-- **Compatibility of the point universal property with the functor of
points.**  Base change of a morphism induces, on `B`-points, the same map as the
original morphism under the identification `(G_S)(B) ≃ G(B)`. -/
theorem pointsBaseChangeEquiv_naturality {H : AffineGroupHopf.{u, v} R}
    (φ : AffineGroupHopf.Hom G H) (f : (G.baseChange S).Points B) :
    pointsBaseChangeEquiv H S B (Hom.pointsMap (A := B) (φ.baseChange S) f)
      = Hom.pointsMap (A := B) φ (pointsBaseChangeEquiv G S B f) := by
  refine Points.ext fun b => ?_
  show f ((φ.baseChange S) ((1 : S) ⊗ₜ[R] b)) = f ((1 : S) ⊗ₜ[R] φ b)
  rw [Hom.baseChange_tmul]

end Points

/-! ## Base change of closed subgroups -/

namespace ClosedSubgroup

variable {G : AffineGroupHopf.{u, v} R} (H : G.ClosedSubgroup)
  (S : Type u₂) [CommRing S] [Algebra R S]

/-- **Base change of a closed subgroup.**

The closed subgroup `H_S ⊆ G_S` is cut out by the extension of the Hopf ideal of
`H` along the canonical map `O(G) → O(G_S)`; that this extension is again a Hopf
ideal is `HopfIdeal.baseChange`, proved above. -/
noncomputable def baseChange : (G.baseChange S).ClosedSubgroup :=
  ⟨HopfIdeal.baseChange S H.ideal⟩

@[simp]
theorem baseChange_ideal :
    (H.baseChange S).ideal = HopfIdeal.baseChange S H.ideal := rfl

/-- **Point-level compatibility of base change of closed subgroups.**

For an `S`-algebra `B`, a `B`-point of `G_S` lies in `H_S` exactly when the
corresponding `B`-point of `G` (under `pointsBaseChangeEquiv`) lies in `H`. -/
theorem mem_baseChange_points_iff (B : Type w) [CommRing B] [Algebra S B] [Algebra R B]
    [IsScalarTower R S B] (f : (G.baseChange S).Points B) :
    f ∈ (H.baseChange S).points B ↔ pointsBaseChangeEquiv G S B f ∈ H.points B := by
  rw [ClosedSubgroup.mem_points_iff, ClosedSubgroup.mem_points_iff]
  constructor
  · intro h a ha
    have := h ((1 : S) ⊗ₜ[R] a)
      (HopfIdeal.one_tmul_mem_baseChangeIdeal (R := R) S ha)
    simpa using! this
  · intro h x hx
    have hle : HopfIdeal.baseChangeIdeal (R := R) S H.ideal.toIdeal
        ≤ RingHom.ker (Points.toAlgHom f).toRingHom := by
      refine Ideal.map_le_iff_le_comap.mpr ?_
      intro a ha
      simp only [Ideal.mem_comap, RingHom.mem_ker]
      show (Points.toAlgHom f) ((1 : S) ⊗ₜ[R] a) = 0
      exact h a ha
    exact hle hx

/-! ### Comparison of quotient and base change -/

theorem baseChange_toAffineGroup_Coord :
    ((H.toAffineGroup).baseChange S).Coord = (S ⊗[R] (G.Coord ⧸ H.ideal.toIdeal)) := rfl

theorem toAffineGroup_baseChange_Coord :
    ((H.baseChange S).toAffineGroup).Coord
      = ((S ⊗[R] G.Coord) ⧸ HopfIdeal.baseChangeIdeal (R := R) S H.ideal.toIdeal) := rfl

/-- The quotient of the base-changed coordinate algebra by the base-changed
Hopf ideal, i.e. `O(H_S)` computed as a quotient. -/
abbrev BaseChangeQuot : Type max u₂ v :=
  (S ⊗[R] G.Coord) ⧸ HopfIdeal.baseChangeIdeal (R := R) S H.ideal.toIdeal

/-- `O(G)/I → (S ⊗ O(G))/I(S ⊗ O(G))`, the `R`-algebra map induced by the
canonical map `a ↦ 1 ⊗ a`. -/
noncomputable def quotToBaseChangeQuot :
    (G.Coord ⧸ H.ideal.toIdeal) →ₐ[R] BaseChangeQuot H S :=
  Ideal.Quotient.liftₐ H.ideal.toIdeal
    (((Ideal.Quotient.mkₐ S
        (HopfIdeal.baseChangeIdeal (R := R) S H.ideal.toIdeal)).restrictScalars R).comp
      (Algebra.TensorProduct.includeRight : G.Coord →ₐ[R] S ⊗[R] G.Coord))
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr
      (HopfIdeal.one_tmul_mem_baseChangeIdeal (R := R) S ha))

/-- The quotient-to-base-change map carries a scalar from the original base
to the corresponding scalar from the extension base. -/
theorem quotToBaseChangeQuot_algebraMap (r : R) :
    quotToBaseChangeQuot H S
        (algebraMap R (G.Coord ⧸ H.ideal.toIdeal) r) =
      algebraMap S (BaseChangeQuot H S) (algebraMap R S r) := by
  rw [(quotToBaseChangeQuot H S).commutes,
    IsScalarTower.algebraMap_apply R S]

/-- Scalar compatibility remains true after any `S`-algebra equivalence out
of the quotient of the base-changed coordinate algebra. -/
theorem algEquiv_quotToBaseChangeQuot_algebraMap
    {B : Type w₂} [CommRing B] [Algebra S B]
    (e : BaseChangeQuot H S ≃ₐ[S] B) (r : R) :
    e (quotToBaseChangeQuot H S
        (algebraMap R (G.Coord ⧸ H.ideal.toIdeal) r)) =
      algebraMap S B (algebraMap R S r) := by
  rw [quotToBaseChangeQuot_algebraMap H S r, e.commutes]

/-- If the scalar-extension map is surjective, then the canonical map from a
closed subgroup's coordinate algebra to its base-changed coordinate algebra
is surjective.  This is the quotient-chart input used in two-component
Milnor patching. -/
theorem quotToBaseChangeQuot_surjective
    (hS : Function.Surjective (algebraMap R S)) :
    Function.Surjective (quotToBaseChangeQuot H S) := by
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul s a =>
      obtain ⟨r, rfl⟩ := hS s
      refine ⟨algebraMap R (G.Coord ⧸ H.ideal.toIdeal) r *
        Ideal.Quotient.mk H.ideal.toIdeal a, ?_⟩
      rw [map_mul, quotToBaseChangeQuot_algebraMap]
      change algebraMap S (BaseChangeQuot H S) (algebraMap R S r) *
          Ideal.Quotient.mk _ ((1 : S) ⊗ₜ[R] a) = _
      rw [show algebraMap S (BaseChangeQuot H S) (algebraMap R S r) =
          Ideal.Quotient.mk _
            (algebraMap S (S ⊗[R] G.Coord) (algebraMap R S r)) from rfl,
        ← map_mul]
      congr 1
      simp [Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      refine ⟨a + b, ?_⟩
      calc
        (quotToBaseChangeQuot H S) (a + b) =
            (quotToBaseChangeQuot H S) a + (quotToBaseChangeQuot H S) b :=
          (quotToBaseChangeQuot H S).map_add a b
        _ = Ideal.Quotient.mk _ x + Ideal.Quotient.mk _ y := congrArg₂ (.+.) ha hb
        _ = Ideal.Quotient.mk _ (x + y) :=
          (Ideal.Quotient.mk
            (HopfIdeal.baseChangeIdeal S H.ideal.toIdeal)).map_add x y |>.symm

/-- The quotient/base-change restriction, packaged over the actual map of
base rings. -/
noncomputable def quotientScalarExtensionHom
    {B : Type w₂} [CommRing B] [Algebra S B]
    (e : BaseChangeQuot H S ≃ₐ[S] B) :
    ScalarExtensionAlgHom R S (G.Coord ⧸ H.ideal.toIdeal) B (algebraMap R S) where
  toRingHom := e.toRingEquiv.toRingHom.comp (quotToBaseChangeQuot H S).toRingHom
  commutes' := algEquiv_quotToBaseChangeQuot_algebraMap H S e

/-- Naturality of quotient restriction on an ambient coordinate function. -/
@[simp]
theorem quotientScalarExtensionHom_mkAlgHom
    {B : Type w₂} [CommRing B] [Algebra S B]
    (e : BaseChangeQuot H S ≃ₐ[S] B) (a : G.Coord) :
    quotientScalarExtensionHom H S e (H.ideal.mkAlgHom a) =
      e (Ideal.Quotient.mk _ ((1 : S) ⊗ₜ[R] a)) :=
  rfl

/-- The quotient-chart restriction is surjective whenever its base-ring map
is surjective. -/
theorem quotientScalarExtensionHom_surjective
    {B : Type w₂} [CommRing B] [Algebra S B]
    (e : BaseChangeQuot H S ≃ₐ[S] B)
    (hS : Function.Surjective (algebraMap R S)) :
    Function.Surjective (quotientScalarExtensionHom H S e) :=
  e.surjective.comp (quotToBaseChangeQuot_surjective H S hS)

/-- **The quotient/base-change restriction kills exactly the base equations.**

If the base map `R → S` is surjective, then an element of `O(G)/I` that dies in
the base-changed quotient already lies in the ideal generated by the image of
`ker (R → S)`.  This is the ring-theoretic form of "the chart restricted to a
closed subscheme of the base is the reduction of the chart modulo the equations
of that closed subscheme". -/
theorem ker_quotToBaseChangeQuot_le
    (hS : Function.Surjective (algebraMap R S)) :
    RingHom.ker (quotToBaseChangeQuot H S).toRingHom ≤
      Ideal.map (algebraMap R (G.Coord ⧸ H.ideal.toIdeal))
        (RingHom.ker (algebraMap R S)) := by
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hx' : (Ideal.Quotient.mk
      (HopfIdeal.baseChangeIdeal (R := R) S H.ideal.toIdeal))
      ((1 : S) ⊗ₜ[R] a) = 0 := hx
  have h1 : (1 : S) ⊗ₜ[R] a ∈
      HopfIdeal.baseChangeIdeal (R := R) S H.ideal.toIdeal :=
    Ideal.Quotient.eq_zero_iff_mem.mp hx'
  have h2 : a ∈ H.ideal.toIdeal ⊔ Ideal.comap
      (Algebra.TensorProduct.includeRight : G.Coord →ₐ[R] S ⊗[R] G.Coord).toRingHom ⊥ := by
    rw [← Ideal.comap_map_of_surjective _
      (Algebra.TensorProduct.includeRight_surjective (S := S) G.Coord hS)]
    exact h1
  have hkerEq : Ideal.comap
      (Algebra.TensorProduct.includeRight : G.Coord →ₐ[R] S ⊗[R] G.Coord).toRingHom ⊥ =
      Ideal.map (algebraMap R G.Coord) (RingHom.ker (algebraMap R S)) :=
    ker_includeRight S hS
  rw [hkerEq] at h2
  obtain ⟨i, hi, m, hm, hsum⟩ := Submodule.mem_sup.mp h2
  have hmk : Ideal.Quotient.mk H.ideal.toIdeal a =
      Ideal.Quotient.mk H.ideal.toIdeal m := by
    rw [← hsum, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hi, zero_add]
  rw [hmk]
  have hle : Ideal.map (algebraMap R G.Coord) (RingHom.ker (algebraMap R S)) ≤
      Ideal.comap (Ideal.Quotient.mk H.ideal.toIdeal)
        (Ideal.map (algebraMap R (G.Coord ⧸ H.ideal.toIdeal))
          (RingHom.ker (algebraMap R S))) := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    simp only [Ideal.mem_comap]
    have hq : Ideal.Quotient.mk H.ideal.toIdeal (algebraMap R G.Coord r)
        = algebraMap R (G.Coord ⧸ H.ideal.toIdeal) r := rfl
    rw [hq]
    exact Ideal.mem_map_of_mem _ hr
  exact hle hm

/-- The same kernel bound for the packaged quotient-chart restriction. -/
theorem ker_quotientScalarExtensionHom_le
    {B : Type w₂} [CommRing B] [Algebra S B]
    (e : BaseChangeQuot H S ≃ₐ[S] B)
    (hS : Function.Surjective (algebraMap R S)) :
    RingHom.ker (quotientScalarExtensionHom H S e).toRingHom ≤
      Ideal.map (algebraMap R (G.Coord ⧸ H.ideal.toIdeal))
        (RingHom.ker (algebraMap R S)) := by
  intro x hx
  refine ker_quotToBaseChangeQuot_le H S hS ?_
  have hx' : e (quotToBaseChangeQuot H S x) = 0 := hx
  simp only [RingHom.mem_ker]
  exact (map_eq_zero_iff e.toRingEquiv e.toRingEquiv.injective).mp hx'


/-- The forward comparison map `S ⊗_R (O(G)/I) → (S ⊗_R O(G))/I(S ⊗_R O(G))`. -/
noncomputable def baseChangeQuotForward :
    (S ⊗[R] (G.Coord ⧸ H.ideal.toIdeal)) →ₐ[S] BaseChangeQuot H S :=
  Algebra.TensorProduct.lift (Algebra.ofId S (BaseChangeQuot H S))
    (quotToBaseChangeQuot H S) fun x y =>
      mul_comm ((Algebra.ofId S (BaseChangeQuot H S)) x) ((quotToBaseChangeQuot H S) y)

/-- The backward comparison map `(S ⊗_R O(G))/I(S ⊗_R O(G)) → S ⊗_R (O(G)/I)`. -/
noncomputable def baseChangeQuotBackward :
    BaseChangeQuot H S →ₐ[S] (S ⊗[R] (G.Coord ⧸ H.ideal.toIdeal)) :=
  Ideal.Quotient.liftₐ (HopfIdeal.baseChangeIdeal (R := R) S H.ideal.toIdeal)
    (Algebra.TensorProduct.map (AlgHom.id S S) (Ideal.Quotient.mkₐ R H.ideal.toIdeal))
    (by
      intro x hx
      have hle : HopfIdeal.baseChangeIdeal (R := R) S H.ideal.toIdeal
          ≤ RingHom.ker (Algebra.TensorProduct.map (AlgHom.id S S)
              (Ideal.Quotient.mkₐ R H.ideal.toIdeal)).toRingHom := by
        refine Ideal.map_le_iff_le_comap.mpr ?_
        intro a ha
        simp only [Ideal.mem_comap, RingHom.mem_ker]
        show (Algebra.TensorProduct.map (AlgHom.id S S)
            (Ideal.Quotient.mkₐ R H.ideal.toIdeal)) ((1 : S) ⊗ₜ[R] a) = 0
        rw [Algebra.TensorProduct.map_tmul]
        simp [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact hle hx)

@[simp]
theorem baseChangeQuotForward_tmul (s : S) (a : G.Coord) :
    baseChangeQuotForward H S (s ⊗ₜ[R] (Ideal.Quotient.mk H.ideal.toIdeal a))
      = Ideal.Quotient.mk _ (s ⊗ₜ[R] a) := by
  show (Algebra.ofId S (BaseChangeQuot H S)) s
      * (quotToBaseChangeQuot H S) (Ideal.Quotient.mk H.ideal.toIdeal a) = _
  show (algebraMap S (BaseChangeQuot H S)) s
      * (Ideal.Quotient.mk (HopfIdeal.baseChangeIdeal (R := R) S H.ideal.toIdeal))
          ((1 : S) ⊗ₜ[R] a) = _
  have halg : (algebraMap S (BaseChangeQuot H S)) s
      = Ideal.Quotient.mk (HopfIdeal.baseChangeIdeal (R := R) S H.ideal.toIdeal)
          (algebraMap S (S ⊗[R] G.Coord) s) := rfl
  rw [halg, ← map_mul]
  congr 1
  simp [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]

@[simp]
theorem baseChangeQuotBackward_mk (x : S ⊗[R] G.Coord) :
    baseChangeQuotBackward H S (Ideal.Quotient.mk _ x)
      = Algebra.TensorProduct.map (AlgHom.id S S) (Ideal.Quotient.mkₐ R H.ideal.toIdeal) x :=
  rfl

/-- **Comparison of quotient and base change.**

`S ⊗_R (O(G)/I) ≅ (S ⊗_R O(G)) / I(S ⊗_R O(G))` as `S`-algebras.  By the two
`rfl` lemmas above the left side is `((H.toAffineGroup).baseChange S).Coord` and
the right side is `((H.baseChange S).toAffineGroup).Coord`, so this is the
comparison of "base change of the subgroup" with "subgroup cut out by the
base-changed Hopf ideal", at the algebra level. -/
noncomputable def baseChangeQuotAlgEquiv :
    (S ⊗[R] (G.Coord ⧸ H.ideal.toIdeal)) ≃ₐ[S] BaseChangeQuot H S :=
  AlgEquiv.ofAlgHom (baseChangeQuotForward H S) (baseChangeQuotBackward H S)
    (by
      apply AlgHom.ext
      intro x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul s a =>
        show baseChangeQuotForward H S
            (baseChangeQuotBackward H S (Ideal.Quotient.mk _ (s ⊗ₜ[R] a))) = _
        rw [baseChangeQuotBackward_mk, Algebra.TensorProduct.map_tmul]
        show baseChangeQuotForward H S (s ⊗ₜ[R] (Ideal.Quotient.mk H.ideal.toIdeal a)) = _
        rw [baseChangeQuotForward_tmul]
        rfl
      | add p q hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq])
    (by
      apply AlgHom.ext
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul s a =>
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
        show baseChangeQuotBackward H S
            (baseChangeQuotForward H S (s ⊗ₜ[R] (Ideal.Quotient.mk H.ideal.toIdeal b))) = _
        rw [baseChangeQuotForward_tmul, baseChangeQuotBackward_mk,
          Algebra.TensorProduct.map_tmul]
        rfl
      | add p q hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq])

/-- Base-changing the quotient-chart restriction recovers the canonical
quotient/base-change equivalence. -/
theorem quotientScalarExtensionHom_baseChange_eq
    {B : Type w₂} [CommRing B] [Algebra S B]
    (e : BaseChangeQuot H S ≃ₐ[S] B) :
    (quotientScalarExtensionHom H S e).baseChange (algebraMap R S) rfl =
      ((baseChangeQuotAlgEquiv H S).trans e).toAlgHom := by
  letI : Algebra R B := ((algebraMap S B).comp (algebraMap R S)).toAlgebra
  letI : IsScalarTower R S B :=
    IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  apply Algebra.TensorProduct.ext'
  intro s a
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [ScalarExtensionAlgHom.baseChange_tmul]
  rw [show (s ⊗ₜ[R] (Ideal.Quotient.mk H.ideal.toIdeal x) :
      S ⊗[R] (G.Coord ⧸ H.ideal.toIdeal)) =
        algebraMap S _ s *
          ((1 : S) ⊗ₜ[R] (Ideal.Quotient.mk H.ideal.toIdeal x)) by simp,
    map_mul, AlgHom.commutes]
  change algebraMap S B s * e (quotToBaseChangeQuot H S
      (Ideal.Quotient.mk H.ideal.toIdeal x)) =
    algebraMap S B s * e (baseChangeQuotForward H S
      ((1 : S) ⊗ₜ[R] (Ideal.Quotient.mk H.ideal.toIdeal x)))
  rw [baseChangeQuotForward_tmul]
  rfl

/-- Consequently the base-changed quotient restriction is bijective. -/
theorem quotientScalarExtensionHom_baseChange_bijective
    {B : Type w₂} [CommRing B] [Algebra S B]
    (e : BaseChangeQuot H S ≃ₐ[S] B) :
    Function.Bijective
      ((quotientScalarExtensionHom H S e).baseChange (algebraMap R S) rfl) := by
  rw [quotientScalarExtensionHom_baseChange_eq]
  exact ((baseChangeQuotAlgEquiv H S).trans e).bijective

/-- **Flatness of a closed subgroup is preserved by base change.**

The coordinate algebra of `H.baseChange S` is the base change of the
coordinate algebra of `H`, via `baseChangeQuotAlgEquiv`; hence flatness over
the original base implies flatness over the new base. -/
theorem baseChange_toAffineGroup_flat
    (hflat : Module.Flat R H.toAffineGroup.Coord) :
    Module.Flat S (H.baseChange S).toAffineGroup.Coord := by
  change Module.Flat R (G.Coord ⧸ H.ideal.toIdeal) at hflat
  letI := hflat
  letI : Module.Flat S (S ⊗[R] (G.Coord ⧸ H.ideal.toIdeal)) :=
    Module.Flat.baseChange R S (G.Coord ⧸ H.ideal.toIdeal)
  change Module.Flat S (BaseChangeQuot H S)
  exact Module.Flat.of_linearEquiv (baseChangeQuotAlgEquiv H S).symm.toLinearEquiv

end ClosedSubgroup

/-! ## The generic fibre -/

section GenericFibre

variable (G : AffineGroupHopf.{u, v} R)

/-- **The generic fibre `G_K = G ×_R K` of an affine group over a domain `R`
with fraction field `K`.**

This is *the* generic fibre object of the development: it is the actual base
change of `G` along `R → K`, not a separately supplied coordinate Hopf algebra.
The canonical coordinate map is `G.toBaseChange K` and the point-level
universal property is `pointsBaseChangeEquiv`. -/
noncomputable abbrev genericFibre [IsDomain R] (K : Type u₂) [Field K] [Algebra R K]
    [IsFractionRing R K] : AffineGroupHopf.{u₂, max u₂ v} K :=
  G.baseChange K

@[simp]
theorem genericFibre_Coord [IsDomain R] (K : Type u₂) [Field K] [Algebra R K]
    [IsFractionRing R K] : (G.genericFibre K).Coord = (K ⊗[R] G.Coord) := rfl

/-- The canonical coordinate map `O(G_R) → O(G_K)` into the generic fibre. -/
noncomputable abbrev toGenericFibre [IsDomain R] (K : Type u₂) [Field K] [Algebra R K]
    [IsFractionRing R K] : G.Coord →ₐ[R] (G.genericFibre K).Coord :=
  G.toBaseChange K

end GenericFibre

end AffineGroupHopf

end VasiuICM

#print axioms VasiuICM.AffineGroupHopf.baseChange
#print axioms VasiuICM.AffineGroupHopf.toBaseChange_injective_of_faithfullyFlat

#print axioms VasiuICM.HopfIdeal.tensorTensorTensorComm_mem_idealTensorSum
