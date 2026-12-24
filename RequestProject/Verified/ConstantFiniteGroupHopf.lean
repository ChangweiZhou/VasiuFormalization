import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Tactic.Abel

/-!
# The constant finite group scheme, as a Hopf algebra

For a finite abelian group `G` and a commutative ring `R`, the constant group
scheme `G_R` is the affine `R`-scheme `Spec (G → R)`, the disjoint union of `|G|`
copies of `Spec R`, with the group law induced by that of `G`.  Its coordinate
algebra is the algebra of `R`-valued functions on `G`, with comultiplication,
counit and antipode

`Δ f = ∑_{g,h} f (g + h) · δ_g ⊗ δ_h`,  `ε f = f 0`,  `S f = f ∘ (-·)`.

Mathlib has the Hopf algebra structure of a *group algebra* `R[G]` (whose
spectrum is the diagonalisable group `D(G)`), and the pointwise coalgebra
structure of a product; it does not have the Hopf algebra of functions on a
finite group, which is the one representing the constant group scheme.  This
module supplies it, on the type synonym `ConstantGroupHopf.Coord R G`, together
with functoriality in `G`: a homomorphism of finite abelian groups induces a
bialgebra homomorphism in the opposite direction, and an isomorphism of groups
induces an isomorphism of Hopf algebras.

## Main declarations

* `VasiuICM.ConstantGroupHopf.Coord`: the coordinate algebra;
* `VasiuICM.ConstantGroupHopf.instHopfAlgebra`: its Hopf algebra structure;
* `VasiuICM.ConstantGroupHopf.comap`: functoriality, as a bialgebra map;
* `VasiuICM.ConstantGroupHopf.congr`: the Hopf algebra isomorphism attached to
  an isomorphism of groups.
-/

open TensorProduct

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

universe u v w

namespace VasiuICM
namespace ConstantGroupHopf

/-- The coordinate algebra of the constant group scheme `G_R`: the `R`-algebra
of all functions `G → R`, with pointwise operations. -/
def Coord (R : Type u) (G : Type v) : Type max u v := G → R

variable {R : Type u} [CommRing R] {G : Type v} [AddCommGroup G] [Fintype G] [DecidableEq G]

instance : CommRing (Coord R G) := inferInstanceAs (CommRing (G → R))
instance : Algebra R (Coord R G) := inferInstanceAs (Algebra R (G → R))
instance : Module.Finite R (Coord R G) := inferInstanceAs (Module.Finite R (G → R))

/-- The characteristic function of `g`. -/
def delta (g : G) : Coord R G := (Pi.single g 1 : G → R)

theorem delta_apply (g h : G) : (delta (R := R) g) h = if h = g then 1 else 0 := by
  simp [delta, Pi.single_apply, eq_comm]

@[simp] theorem delta_self (g : G) : (delta (R := R) g) g = 1 := by
  simp [delta_apply]

theorem delta_of_ne {g h : G} (hgh : h ≠ g) : (delta (R := R) g) h = 0 := by
  simp [delta_apply, hgh]

theorem sum_smul_delta (f : Coord R G) : ∑ g : G, f g • (delta (R := R) g) = f := by
  have h1 : ∀ g : G, f g • (delta (R := R) g) = (Pi.single g (f g) : G → R) := by
    intro g
    funext x
    show f g * (Pi.single g (1 : R) : G → R) x = _
    by_cases hx : x = g <;> simp [Pi.single_apply, hx]
  rw [Finset.sum_congr rfl fun g _ => h1 g]
  exact Finset.univ_sum_single f

/-- Two `R`-linear maps out of the coordinate algebra agree as soon as they
agree on the characteristic functions. -/
theorem linear_ext {M : Type w} [AddCommMonoid M] [Module R M]
    {p q : Coord R G →ₗ[R] M} (h : ∀ g, p (delta g) = q (delta g)) : p = q := by
  refine LinearMap.ext fun f => ?_
  rw [← sum_smul_delta f]
  simp [map_sum, h]

/-- Two `R`-bilinear maps out of the coordinate algebra agree as soon as they
agree on pairs of characteristic functions. -/
theorem bilinear_ext {M : Type w} [AddCommMonoid M] [Module R M]
    {p q : Coord R G →ₗ[R] Coord R G →ₗ[R] M}
    (h : ∀ g g', p (delta g) (delta g') = q (delta g) (delta g')) : p = q :=
  linear_ext fun g => linear_ext fun g' => h g g'

theorem delta_mul (g h : G) :
    (delta (R := R) g) * (delta (R := R) h) = if g = h then delta g else 0 := by
  funext x
  show (delta (R := R) g) x * (delta (R := R) h) x = _
  by_cases hgh : g = h
  · subst hgh
    rw [if_pos rfl]
    by_cases hx : x = g <;> simp [delta_apply, hx]
  · rw [if_neg hgh]
    show _ = (0 : G → R) x
    by_cases hx : x = g
    · have hxh : ¬ x = h := fun hh => hgh (hx ▸ hh)
      rw [delta_apply, delta_apply, if_neg hxh, mul_zero]
      rfl
    · rw [delta_apply, if_neg hx, zero_mul]
      rfl

theorem sum_delta : ∑ g : G, (delta (R := R) g) = 1 := by
  have h := sum_smul_delta (1 : Coord R G)
  have e : ∀ g : G, ((1 : Coord R G) g • (delta (R := R) g)) = delta g := by
    intro g
    show (1 : R) • (delta (R := R) g) = delta g
    exact one_smul R _
  have h2 : (∑ g : G, (1 : Coord R G) g • (delta (R := R) g))
      = ∑ g : G, (delta (R := R) g) := Finset.sum_congr rfl fun g _ => e g
  rw [h2] at h
  exact h

/-! ## The Hopf structure -/

/-- Evaluation at `g`, as an `R`-linear map. -/
def evalL (g : G) : Coord R G →ₗ[R] R where
  toFun f := f g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem evalL_apply (g : G) (f : Coord R G) : evalL (R := R) g f = f g := rfl

/-- The comultiplication `Δ f = ∑_{g,h} f (g + h) · δ_g ⊗ δ_h`: the group law of
`G`. -/
noncomputable def comulL : Coord R G →ₗ[R] Coord R G ⊗[R] Coord R G :=
  ∑ g : G, ∑ h : G, LinearMap.smulRight (evalL (g + h)) (delta g ⊗ₜ[R] delta h)

/-- The counit `ε f = f 0`: the identity section. -/
def counitL : Coord R G →ₗ[R] R := evalL 0

/-- The antipode `S f = f ∘ (-·)`: inversion. -/
def antipodeL : Coord R G →ₗ[R] Coord R G where
  toFun f := (fun g => f (-g) : G → R)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem comulL_apply (f : Coord R G) :
    comulL (R := R) f = ∑ g : G, ∑ h : G, f (g + h) • (delta g ⊗ₜ[R] delta h) := by
  simp [comulL]

theorem comulL_delta (a : G) :
    comulL (R := R) (delta (R := R) a) = ∑ g : G, (delta g ⊗ₜ[R] delta (a - g)) := by
  rw [comulL_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single (a - g)]
  · rw [show g + (a - g) = a by abel, delta_self, one_smul]
  · intro b _ hb
    have hne : ¬ (g + b = a) := fun h => hb (by rw [← h]; abel)
    rw [delta_apply, if_neg hne, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

@[simp] theorem counitL_delta (a : G) :
    counitL (R := R) (delta (R := R) a) = if a = 0 then 1 else 0 := by
  show (delta (R := R) a) 0 = _
  rw [delta_apply]
  by_cases h : a = 0 <;> simp [h, eq_comm]

@[simp] theorem antipodeL_delta (a : G) :
    antipodeL (R := R) (delta (R := R) a) = delta (-a) := by
  funext g
  show (delta (R := R) a) (-g) = _
  rw [delta_apply, delta_apply]
  by_cases h : g = -a
  · rw [if_pos (by rw [h]; abel), if_pos h]
  · rw [if_neg, if_neg h]
    intro hc
    exact h (by rw [← hc]; abel)

noncomputable instance instCoalgebraStruct : CoalgebraStruct R (Coord R G) where
  comul := comulL
  counit := counitL

@[simp] theorem comul_eq : (Coalgebra.comul : Coord R G →ₗ[R] _) = comulL := rfl

@[simp] theorem counit_eq : (Coalgebra.counit : Coord R G →ₗ[R] R) = counitL := rfl

theorem coassoc_delta (a : G) :
    (TensorProduct.assoc R (Coord R G) (Coord R G) (Coord R G))
        (LinearMap.rTensor (Coord R G) comulL (comulL (R := R) (delta (R := R) a)))
      = LinearMap.lTensor (Coord R G) comulL (comulL (R := R) (delta (R := R) a)) := by
  rw [comulL_delta]
  rw [map_sum, map_sum, map_sum]
  have hl : ∀ g : G,
      (TensorProduct.assoc R (Coord R G) (Coord R G) (Coord R G))
          (LinearMap.rTensor (Coord R G) comulL
            ((delta (R := R) g) ⊗ₜ[R] delta (a - g)))
        = ∑ b : G, (delta (R := R) b) ⊗ₜ[R] ((delta (g - b)) ⊗ₜ[R] delta (a - g)) := by
    intro g
    rw [LinearMap.rTensor_tmul, comulL_delta, TensorProduct.sum_tmul, map_sum]
    exact Finset.sum_congr rfl fun b _ => rfl
  have hr : ∀ g : G,
      LinearMap.lTensor (Coord R G) comulL ((delta (R := R) g) ⊗ₜ[R] delta (a - g))
        = ∑ c : G, (delta (R := R) g) ⊗ₜ[R] ((delta c) ⊗ₜ[R] delta (a - g - c)) := by
    intro g
    rw [LinearMap.lTensor_tmul, comulL_delta, TensorProduct.tmul_sum]
  rw [Finset.sum_congr rfl fun g _ => hl g, Finset.sum_congr rfl fun g _ => hr g,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Fintype.sum_equiv (Equiv.subRight b) _ _ fun c => ?_
  show (delta (R := R) b) ⊗ₜ[R] ((delta (c - b)) ⊗ₜ[R] delta (a - c))
    = (delta (R := R) b) ⊗ₜ[R] ((delta (c - b)) ⊗ₜ[R] delta (a - b - (c - b)))
  rw [show a - b - (c - b) = a - c by abel]

noncomputable instance instCoalgebra : Coalgebra R (Coord R G) where
  coassoc := by
    refine linear_ext fun a => ?_
    exact coassoc_delta a
  rTensor_counit_comp_comul := by
    refine linear_ext fun a => ?_
    show LinearMap.rTensor (Coord R G) counitL (comulL (R := R) (delta a)) = _
    rw [comulL_delta, map_sum]
    rw [Finset.sum_eq_single (0 : G)]
    · rw [LinearMap.rTensor_tmul, counitL_delta, if_pos rfl, sub_zero]
      rfl
    · intro b _ hb
      rw [LinearMap.rTensor_tmul, counitL_delta, if_neg hb, TensorProduct.zero_tmul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  lTensor_counit_comp_comul := by
    refine linear_ext fun a => ?_
    show LinearMap.lTensor (Coord R G) counitL (comulL (R := R) (delta a)) = _
    rw [comulL_delta, map_sum]
    rw [Finset.sum_eq_single a]
    · rw [LinearMap.lTensor_tmul, sub_self, counitL_delta, if_pos rfl]
      rfl
    · intro b _ hb
      rw [LinearMap.lTensor_tmul, counitL_delta, if_neg (fun hc =>
        hb (sub_eq_zero.mp hc).symm), TensorProduct.tmul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem comulL_one : comulL (R := R) (1 : Coord R G) = 1 := by
  have e : ∀ g : G,
      (∑ h : G, (1 : Coord R G) (g + h) •
        ((delta (R := R) g) ⊗ₜ[R] (delta (R := R) h)))
        = (delta (R := R) g) ⊗ₜ[R] (1 : Coord R G) := by
    intro g
    have step : ∀ h : G, (1 : Coord R G) (g + h) •
        ((delta (R := R) g) ⊗ₜ[R] (delta (R := R) h))
          = (delta (R := R) g) ⊗ₜ[R] (delta (R := R) h) := fun h => one_smul R _
    have h2 : (∑ h : G, (1 : Coord R G) (g + h) •
          ((delta (R := R) g) ⊗ₜ[R] (delta (R := R) h)))
        = ∑ h : G, ((delta (R := R) g) ⊗ₜ[R] (delta (R := R) h)) :=
      Finset.sum_congr rfl fun h _ => step h
    rw [h2, ← TensorProduct.tmul_sum, sum_delta]
  rw [comulL_apply]
  have h1 : (∑ g : G, ∑ h : G,
        (1 : Coord R G) (g + h) • ((delta (R := R) g) ⊗ₜ[R] (delta (R := R) h)))
      = ∑ g : G, ((delta (R := R) g) ⊗ₜ[R] (1 : Coord R G)) :=
    Finset.sum_congr rfl fun g _ => e g
  rw [h1]
  have hs : ∑ g : G, ((delta (R := R) g) ⊗ₜ[R] (1 : Coord R G))
      = (∑ g : G, delta (R := R) g) ⊗ₜ[R] (1 : Coord R G) :=
    (TensorProduct.sum_tmul _ _ _).symm
  rw [hs, sum_delta]
  rfl

theorem comulL_mul (f f' : Coord R G) : comulL (R := R) (f * f') = comulL (R := R) f * comulL (R := R) f' := by
  have hterm : ∀ a b g h : G,
      ((delta g ⊗ₜ[R] delta (a - g) : Coord R G ⊗[R] Coord R G) *
          (delta h ⊗ₜ[R] delta (b - h) : Coord R G ⊗[R] Coord R G))
        = if g = h then
            (if a - g = b - g then
              (delta g ⊗ₜ[R] delta (a - g) : Coord R G ⊗[R] Coord R G) else 0)
          else 0 := by
    intro a b g h
    rw [Algebra.TensorProduct.tmul_mul_tmul, delta_mul, delta_mul]
    by_cases hgh : g = h
    · subst hgh
      rw [if_pos rfl, if_pos rfl]
      by_cases hab : a - g = b - g
      · rw [if_pos hab, if_pos hab]
      · rw [if_neg hab, if_neg hab, TensorProduct.tmul_zero]
    · rw [if_neg hgh, if_neg hgh, TensorProduct.zero_tmul]
  have hinner : ∀ a b g : G,
      (∑ h : G, if g = h then
          (if a - g = b - g then
            (delta g ⊗ₜ[R] delta (a - g) : Coord R G ⊗[R] Coord R G) else 0) else 0)
        = if a = b then (delta g ⊗ₜ[R] delta (a - g) : Coord R G ⊗[R] Coord R G)
          else 0 := by
    intro a b g
    rw [Finset.sum_ite_eq Finset.univ g
      (fun _ => if a - g = b - g then
        (delta g ⊗ₜ[R] delta (a - g) : Coord R G ⊗[R] Coord R G) else 0),
      if_pos (Finset.mem_univ g)]
    by_cases hab : a = b
    · rw [if_pos hab, if_pos (by rw [hab])]
    · rw [if_neg hab, if_neg]
      intro hc
      apply hab
      have h2 := congrArg (fun x => x + g) hc
      simpa using! h2
  have key : (LinearMap.mul R (Coord R G)).compr₂ comulL
      = (LinearMap.mul R (Coord R G ⊗[R] Coord R G)).compl₁₂ comulL comulL := by
    refine bilinear_ext fun a b => ?_
    show comulL (R := R) ((delta (R := R) a) * delta b) = comulL (R := R) (delta a) * comulL (R := R) (delta b)
    rw [delta_mul, comulL_delta, comulL_delta, Finset.sum_mul_sum,
      Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => hterm a b g h,
      Finset.sum_congr rfl fun g _ => hinner a b g]
    by_cases hab : a = b
    · rw [if_pos hab, comulL_delta]
      exact Finset.sum_congr rfl fun g _ => (if_pos hab).symm
    · rw [if_neg hab, map_zero,
        Finset.sum_congr rfl fun g _ => if_neg hab, Finset.sum_const_zero]
  have h := LinearMap.congr_fun (LinearMap.congr_fun key f) f'
  simpa using! h

noncomputable instance instBialgebra : Bialgebra R (Coord R G) :=
  Bialgebra.mk' R (Coord R G) rfl (fun {_ _} => rfl) comulL_one
    (fun {a b} => comulL_mul a b)

theorem antipode_rTensor_delta (a : G) :
    LinearMap.mul' R (Coord R G)
        (LinearMap.rTensor (Coord R G) antipodeL (comulL (R := R) (delta (R := R) a)))
      = Algebra.linearMap R (Coord R G) (counitL (R := R) (delta (R := R) a)) := by
  rw [comulL_delta, map_sum, map_sum]
  have hterm : ∀ g : G,
      LinearMap.mul' R (Coord R G)
          (LinearMap.rTensor (Coord R G) antipodeL
            ((delta (R := R) g) ⊗ₜ[R] delta (a - g)))
        = if a = 0 then delta (R := R) (-g) else 0 := by
    intro g
    rw [LinearMap.rTensor_tmul, antipodeL_delta, LinearMap.mul'_apply, delta_mul]
    by_cases ha : a = 0
    · rw [if_pos ha, if_pos (by rw [ha]; abel)]
    · rw [if_neg ha, if_neg]
      intro hc
      apply ha
      have h2 := congrArg (fun x => x + g) hc
      have h3 : (0 : G) = a := by simpa using! h2
      exact h3.symm
  rw [Finset.sum_congr rfl fun g _ => hterm g]
  by_cases ha : a = 0
  · have hsum : ∑ g : G, (delta (R := R) (-g)) = ∑ g : G, (delta (R := R) g) :=
      Fintype.sum_equiv (Equiv.neg G) _ _ fun g => rfl
    rw [Finset.sum_congr rfl fun g _ => if_pos ha, hsum, sum_delta, counitL_delta,
      if_pos ha]
    simp
  · rw [Finset.sum_congr rfl fun g _ => if_neg ha, Finset.sum_const_zero,
      counitL_delta, if_neg ha]
    simp

theorem antipode_lTensor_delta (a : G) :
    LinearMap.mul' R (Coord R G)
        (LinearMap.lTensor (Coord R G) antipodeL (comulL (R := R) (delta (R := R) a)))
      = Algebra.linearMap R (Coord R G) (counitL (R := R) (delta (R := R) a)) := by
  rw [comulL_delta, map_sum, map_sum]
  have hterm : ∀ g : G,
      LinearMap.mul' R (Coord R G)
          (LinearMap.lTensor (Coord R G) antipodeL
            ((delta (R := R) g) ⊗ₜ[R] delta (a - g)))
        = if a = 0 then delta (R := R) g else 0 := by
    intro g
    rw [LinearMap.lTensor_tmul, antipodeL_delta, LinearMap.mul'_apply, delta_mul]
    by_cases ha : a = 0
    · rw [if_pos ha, if_pos (by rw [ha]; abel)]
    · rw [if_neg ha, if_neg]
      intro hc
      apply ha
      have h2 := congrArg (fun x => x - g) hc
      have h3 : (0 : G) = -a := by simpa using! h2
      have h4 : a = 0 := by
        have := congrArg (fun x : G => -x) h3
        simpa using! this.symm
      exact h4
  rw [Finset.sum_congr rfl fun g _ => hterm g]
  by_cases ha : a = 0
  · rw [Finset.sum_congr rfl fun g _ => if_pos ha, sum_delta, counitL_delta, if_pos ha]
    simp
  · rw [Finset.sum_congr rfl fun g _ => if_neg ha, Finset.sum_const_zero,
      counitL_delta, if_neg ha]
    simp

noncomputable instance instHopfAlgebraStruct : HopfAlgebraStruct R (Coord R G) where
  antipode := antipodeL

@[simp] theorem antipode_eq : (HopfAlgebra.antipode R : Coord R G →ₗ[R] _) = antipodeL := rfl

/-- **The functions on a finite abelian group form a Hopf algebra**: the
coordinate algebra of the constant group scheme `G_R`. -/
noncomputable instance instHopfAlgebra : HopfAlgebra R (Coord R G) where
  mul_antipode_rTensor_comul := by
    refine linear_ext fun a => ?_
    exact antipode_rTensor_delta a
  mul_antipode_lTensor_comul := by
    refine linear_ext fun a => ?_
    exact antipode_lTensor_delta a

instance : Algebra.FiniteType R (Coord R G) := Module.Finite.finiteType (Coord R G)

/-! ## Functoriality along an isomorphism of groups -/

section Congr

variable {H : Type w} [AddCommGroup H] [Fintype H] [DecidableEq H]

/-- An isomorphism `e : G ≃+ H` of finite abelian groups induces an isomorphism
`Coord R H ≃ₐ[R] Coord R G` of the coordinate algebras, by composition. -/
def congrAlg (e : G ≃+ H) : Coord R H ≃ₐ[R] Coord R G where
  toFun f := (fun g => f (e g) : G → R)
  invFun f := (fun h => f (e.symm h) : H → R)
  left_inv f := by
    funext h
    show f (e (e.symm h)) = f h
    rw [e.apply_symm_apply]
  right_inv f := by
    funext g
    show f (e.symm (e g)) = f g
    rw [e.symm_apply_apply]
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  -- Mathlib Dec 2026: algebra equivalences record scalar compatibility instead of `commutes'`.
  map_smul' _ _ := rfl

@[simp] theorem congrAlg_apply (e : G ≃+ H) (f : Coord R H) (g : G) :
    congrAlg (R := R) e f g = f (e g) := rfl

@[simp] theorem congrAlg_delta (e : G ≃+ H) (a : H) :
    congrAlg (R := R) e (delta a) = delta (e.symm a) := by
  funext g
  rw [congrAlg_apply, delta_apply, delta_apply]
  by_cases h : g = e.symm a
  · rw [if_pos h, if_pos (by rw [h, e.apply_symm_apply])]
  · rw [if_neg h, if_neg]
    intro hc
    exact h (by rw [← hc, e.symm_apply_apply])

theorem congrAlg_counit (e : G ≃+ H) (f : Coord R H) :
    counitL (R := R) (congrAlg (R := R) e f) = counitL (R := R) f := by
  show f (e 0) = f 0
  rw [map_zero]

theorem congrAlg_comul (e : G ≃+ H) (f : Coord R H) :
    TensorProduct.map (congrAlg (R := R) e).toLinearMap (congrAlg (R := R) e).toLinearMap
        (comulL (R := R) f)
      = comulL (R := R) (congrAlg (R := R) e f) := by
  have key : (TensorProduct.map (congrAlg (R := R) e).toLinearMap
        (congrAlg (R := R) e).toLinearMap).comp comulL
      = comulL.comp (congrAlg (R := R) e).toLinearMap := by
    refine linear_ext fun a => ?_
    show TensorProduct.map _ _ (comulL (R := R) (delta (R := R) a))
      = comulL (R := R) (congrAlg (R := R) e (delta a))
    rw [comulL_delta, congrAlg_delta, comulL_delta, map_sum]
    refine (Fintype.sum_equiv e.toEquiv _ _ fun g => ?_).symm
    show (delta (R := R) g) ⊗ₜ[R] delta (e.symm a - g)
      = TensorProduct.map _ _ ((delta (R := R) (e g)) ⊗ₜ[R] delta (a - e g))
    rw [TensorProduct.map_tmul]
    show _ = (congrAlg (R := R) e (delta (e g))) ⊗ₜ[R] (congrAlg (R := R) e (delta (a - e g)))
    rw [congrAlg_delta, congrAlg_delta, e.symm_apply_apply, map_sub, e.symm_apply_apply]
  exact LinearMap.congr_fun key f

/-- **The Hopf algebra map attached to an isomorphism of finite abelian
groups.**  Contravariantly, `e : G ≃+ H` induces the morphism of constant group
schemes `G_R ⟶ H_R`. -/
noncomputable def congrBialg (e : G ≃+ H) : Coord R H →ₐc[R] Coord R G where
  toFun := congrAlg (R := R) e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  counit_comp := by
    refine LinearMap.ext fun f => ?_
    exact congrAlg_counit e f
  map_comp_comul := by
    refine LinearMap.ext fun f => ?_
    exact congrAlg_comul e f

@[simp] theorem congrBialg_apply (e : G ≃+ H) (f : Coord R H) :
    congrBialg (R := R) e f = congrAlg (R := R) e f := rfl

theorem congrBialg_bijective (e : G ≃+ H) :
    Function.Bijective (congrBialg (R := R) e) :=
  (congrAlg (R := R) e).bijective

end Congr

end ConstantGroupHopf
end VasiuICM

