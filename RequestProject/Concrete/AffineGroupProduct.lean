import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.RingTheory.Bialgebra.TensorProduct
import RequestProject.Concrete.AffineGroupHopf
import Mathlib.RingTheory.FiniteStability

/-!
# Products of represented affine groups

The coordinate algebra of a product of affine group schemes is the tensor
product of their coordinate algebras.  This file constructs that product as an
actual `AffineGroupHopf`, including the finite-type proof.  It is the concrete
carrier needed for the ordered products of root subgroups in the SGA 3 big
cell.
-/

namespace VasiuICM

universe u v w x

open TensorProduct

namespace AffineGroupHopf

variable {k : Type u} [CommRing k]

/-- The product of two finite-type affine group schemes, represented by the
tensor product of their coordinate Hopf algebras. -/
noncomputable def prod (G : AffineGroupHopf.{u, v} k)
    (H : AffineGroupHopf.{u, w} k) : AffineGroupHopf k where
  Coord := G.Coord ⊗[k] H.Coord
  finiteTypeCoord := Algebra.FiniteType.trans G.finiteTypeCoord
    (inferInstance : Algebra.FiniteType G.Coord (G.Coord ⊗[k] H.Coord))

@[simp]
theorem prod_Coord (G : AffineGroupHopf.{u, v} k)
    (H : AffineGroupHopf.{u, w} k) : (prod G H).Coord = G.Coord ⊗[k] H.Coord := rfl

/-! ## The two projections

Because affine groups are represented contravariantly, the first projection
`G × H → G` is the Hopf map `O(G) → O(G) ⊗ O(H)`, `a ↦ a ⊗ 1`.
We construct it from bialgebra tensor functoriality and the unit object rather
than postulating preservation of the Hopf operations. -/

/-- First projection `G × H → G`. -/
noncomputable def fst (G : AffineGroupHopf.{u, v} k)
    (H : AffineGroupHopf.{u, w} k) : AffineGroupHopf.Hom (prod G H) G :=
  (Bialgebra.TensorProduct.map (BialgHom.id k G.Coord)
      (Bialgebra.unitBialgHom k H.Coord)).comp
    (Bialgebra.TensorProduct.rid k k G.Coord).symm.toBialgHom

/-- Second projection `G × H → H`. -/
noncomputable def snd (G : AffineGroupHopf.{u, v} k)
    (H : AffineGroupHopf.{u, w} k) : AffineGroupHopf.Hom (prod G H) H :=
  (Bialgebra.TensorProduct.map (Bialgebra.unitBialgHom k G.Coord)
      (BialgHom.id k H.Coord)).comp
    (Bialgebra.TensorProduct.lid k H.Coord).symm.toBialgHom

@[simp]
theorem fst_apply (G : AffineGroupHopf.{u, v} k)
    (H : AffineGroupHopf.{u, w} k) (a : G.Coord) :
    fst G H a = a ⊗ₜ[k] (1 : H.Coord) := by
  simp [fst]

@[simp]
theorem snd_apply (G : AffineGroupHopf.{u, v} k)
    (H : AffineGroupHopf.{u, w} k) (b : H.Coord) :
    snd G H b = (1 : G.Coord) ⊗ₜ[k] b := by
  simp [snd]

/-! ## Pairing and the universal property -/

/-- The tensor lift of two Hopf maps into a commutative coordinate algebra.
On pure tensors it is `(a ⊗ b) ↦ f(a)g(b)`.  The two bialgebra laws are
proved on pure tensors from the corresponding laws for `f` and `g`. -/
noncomputable def tensorLift {A : Type v} {B : Type w} {C : Type x}
    [CommRing A] [CommRing B] [CommRing C]
    [HopfAlgebra k A] [HopfAlgebra k B] [HopfAlgebra k C]
    (f : A →ₐc[k] C) (g : B →ₐc[k] C) : A ⊗[k] B →ₐc[k] C :=
  let F : A ⊗[k] B →ₐ[k] C :=
    Algebra.TensorProduct.lift (f : A →ₐ[k] C) (g : B →ₐ[k] C)
      (fun _ _ => Commute.all _ _)
  BialgHom.ofAlgHom F
    (by
      apply Algebra.TensorProduct.ext'
      intro a b
      simp [F, Bialgebra.TensorProduct.counitAlgHom_def, mul_comm])
    (by
      apply Algebra.TensorProduct.ext'
      intro a b
      simp only [Bialgebra.TensorProduct.comulAlgHom_def, AlgHom.comp_apply,
        Algebra.TensorProduct.map_tmul]
      have shuffle (xA : A ⊗[k] A) (xB : B ⊗[k] B) :
          Algebra.TensorProduct.map F F
              ((Algebra.TensorProduct.tensorTensorTensorComm k k k k A A B B)
                (xA ⊗ₜ[k] xB)) =
            Algebra.TensorProduct.map (f : A →ₐ[k] C) (f : A →ₐ[k] C) xA *
              Algebra.TensorProduct.map (g : B →ₐ[k] C) (g : B →ₐ[k] C) xB := by
        induction xA using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy =>
            rw [add_tmul, map_add, map_add, hx, hy]
            simp only [map_add, add_mul]
        | tmul a₁ a₂ =>
            induction xB using TensorProduct.induction_on with
            | zero => simp
            | add x y hx hy =>
                rw [tmul_add, map_add, map_add, hx, hy]
                simp only [map_add, mul_add]
            | tmul b₁ b₂ => simp [F]
      have hfcomul :
          Algebra.TensorProduct.map (f : A →ₐ[k] C) (f : A →ₐ[k] C)
              (Bialgebra.comulAlgHom k A a) =
            Bialgebra.comulAlgHom k C (f a) :=
        AlgHom.congr_fun (BialgHomClass.map_comp_comulAlgHom f) a
      have hgcomul :
          Algebra.TensorProduct.map (g : B →ₐ[k] C) (g : B →ₐ[k] C)
              (Bialgebra.comulAlgHom k B b) =
            Bialgebra.comulAlgHom k C (g b) :=
        AlgHom.congr_fun (BialgHomClass.map_comp_comulAlgHom g) b
      rw [show F (a ⊗ₜ[k] b) = f a * g b by simp [F], map_mul,
        ← hfcomul, ← hgcomul]
      exact shuffle _ _)

@[simp]
theorem tensorLift_tmul {A : Type v} {B : Type w} {C : Type x}
    [CommRing A] [CommRing B] [CommRing C]
    [HopfAlgebra k A] [HopfAlgebra k B] [HopfAlgebra k C]
    (f : A →ₐc[k] C) (g : B →ₐc[k] C) (a : A) (b : B) :
    tensorLift f g (a ⊗ₜ[k] b) = f a * g b := by
  rfl

/-- Pair two affine-group morphisms `L → G` and `L → H` to obtain the
actual morphism `L → G × H`. -/
noncomputable def pair {L : AffineGroupHopf.{u, x} k}
    (G : AffineGroupHopf.{u, v} k) (H : AffineGroupHopf.{u, w} k)
    (f : AffineGroupHopf.Hom L G) (g : AffineGroupHopf.Hom L H) :
    AffineGroupHopf.Hom L (prod G H) :=
  tensorLift f g

@[simp]
theorem pair_tmul {L : AffineGroupHopf.{u, x} k}
    (G : AffineGroupHopf.{u, v} k) (H : AffineGroupHopf.{u, w} k)
    (f : AffineGroupHopf.Hom L G) (g : AffineGroupHopf.Hom L H)
    (a : G.Coord) (b : H.Coord) :
    pair G H f g (a ⊗ₜ[k] b) = f a * g b := by
  rfl

@[simp]
theorem fst_comp_pair {L : AffineGroupHopf.{u, x} k}
    (G : AffineGroupHopf.{u, v} k) (H : AffineGroupHopf.{u, w} k)
    (f : AffineGroupHopf.Hom L G) (g : AffineGroupHopf.Hom L H) :
    AffineGroupHopf.Hom.comp (fst G H) (pair G H f g) = f := by
  apply AffineGroupHopf.Hom.ext
  intro a
  rw [show AffineGroupHopf.Hom.comp (fst G H) (pair G H f g) a =
    pair G H f g (fst G H a) by rfl, fst_apply, pair_tmul]
  simp

@[simp]
theorem snd_comp_pair {L : AffineGroupHopf.{u, x} k}
    (G : AffineGroupHopf.{u, v} k) (H : AffineGroupHopf.{u, w} k)
    (f : AffineGroupHopf.Hom L G) (g : AffineGroupHopf.Hom L H) :
    AffineGroupHopf.Hom.comp (snd G H) (pair G H f g) = g := by
  apply AffineGroupHopf.Hom.ext
  intro b
  rw [show AffineGroupHopf.Hom.comp (snd G H) (pair G H f g) b =
    pair G H f g (snd G H b) by rfl, snd_apply, pair_tmul]
  simp

/-- Uniqueness in the product universal property. -/
theorem hom_ext {L : AffineGroupHopf.{u, x} k}
    (G : AffineGroupHopf.{u, v} k) (H : AffineGroupHopf.{u, w} k)
    {h₁ h₂ : AffineGroupHopf.Hom L (prod G H)}
    (hfst : AffineGroupHopf.Hom.comp (fst G H) h₁ =
      AffineGroupHopf.Hom.comp (fst G H) h₂)
    (hsnd : AffineGroupHopf.Hom.comp (snd G H) h₁ =
      AffineGroupHopf.Hom.comp (snd G H) h₂) : h₁ = h₂ := by
  apply AffineGroupHopf.Hom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
      have ha := BialgHom.congr_fun hfst a
      have hb := BialgHom.congr_fun hsnd b
      change h₁ (fst G H a) = h₂ (fst G H a) at ha
      change h₁ (snd G H b) = h₂ (snd G H b) at hb
      rw [fst_apply] at ha
      rw [snd_apply] at hb
      rw [show a ⊗ₜ[k] b =
        (a ⊗ₜ[k] (1 : H.Coord)) * ((1 : G.Coord) ⊗ₜ[k] b) by simp,
        map_mul, map_mul]
      exact congrArg₂ (fun x y => x * y) ha hb
  | add x y hx hy => simpa using! congrArg₂ (fun a b => a + b) hx hy

/-! ## Finite powers

The SGA 3 big cell uses ordered finite products of root groups.  Once an order
of the roots has been chosen, its parameter scheme is a finite power of
`𝔾ₐ`.  The recursive construction below provides that represented group
without introducing a detached `RootProduct : Type`. -/

/-- The `m`-fold product of a represented affine group.  The zeroth power is
the terminal (trivial) group and the successor power uses the actual binary
product above. -/
noncomputable def pow (G : AffineGroupHopf.{u, u} k) :
    (m : ℕ) → AffineGroupHopf.{u, u} k
  | 0 => trivial k
  | m + 1 => prod G (pow G m)

@[simp]
theorem pow_zero (G : AffineGroupHopf.{u, u} k) :
    (pow G 0).Coord = k := rfl

@[simp]
theorem pow_succ_Coord (G : AffineGroupHopf.{u, u} k) (m : ℕ) :
    (pow G (m + 1)).Coord = G.Coord ⊗[k] (pow G m).Coord := rfl

end AffineGroupHopf
end VasiuICM

#print axioms VasiuICM.AffineGroupHopf.prod
#print axioms VasiuICM.AffineGroupHopf.tensorLift
#print axioms VasiuICM.AffineGroupHopf.hom_ext
