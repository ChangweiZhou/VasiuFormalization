import Mathlib

/-!
# `F`–`V` modules: a target category for semilinear-Frobenius realizations

Informal source references (Vasiu, `Va3_src/Va3_2003.tex`).

* Va3 §5.2.2: "`(M, Φ_M, ∇)` is the evaluation at the thickening ... of the
  Frobenius crystal ... defined by taking the dual of the Lie algebra of the
  universal vector extension".  Vasiu's object carries a `Φ`-linear Frobenius
  and a filtration; it carries **no Verschiebung** (over the ring `R_e` of
  §5.2.1 there is none).  A Verschiebung with `F V = V F = p` appears only for
  the classical Dieudonné module over a perfect field (§5.2.2.1's
  specialization `(M_0, φ_0)`).
* Va3 §5.2.3–§5.2.4 and §5.4.1: the `σ`-semilinearity of `Φ` is used throughout;
  the *dual* appears because Vasiu's conventions are **contravariant**.

## Convention

The construction formalised in
`RequestProject/Crystalline/HomWittCandidateModule.lean` is the `Hom`-into-Witt
**candidate**

```text
D_cand(G) = lim_n Hom_{S-groups}(G_n, W_n)
```

so that

* `F` on `D_cand(G)` is induced by the coefficient **Frobenius** and is
  `σ`-linear;
* `V` on `D_cand(G)` is induced by the coefficient **Verschiebung** and is
  `σ⁻¹`-linear;
* `F V = V F = p`.

These directions are proved *of the candidate*; they are not certified of
Vasiu's crystal, and indeed the coefficient axioms are invariant under swapping
`F` and `V` (see `RequestProject/Audit/DieudonneSourceFidelityGuards.lean`).

`FVModule Λ σ p` below is a **target category** only: an object of it is not
thereby a Dieudonné module of anything.  `Va3.Dieudonne.homWittCandidateModule`
produces an object of it from an actual `VasiuICM.PDivisibleGroup` and actual
coefficient data.

## Main declarations

* `Va3.Dieudonne.FVModule` — a `Λ`-module with `σ`-linear `F`, `σ⁻¹`-linear `V`
  and `F V = V F = p`.
* `Va3.Dieudonne.FVModule.Hom` — morphisms, with identity and composition.
* `Va3.Dieudonne.FVModule.zero` — the zero object (non-vacuity).
* `Va3.Dieudonne.FVModule.dual` — the actual dual `F`-`V` module, with `F` and
  `V` exchanged; this is what makes duals of the crystalline realisation
  meaningful (§9 of the round instructions).
* `Va3.Dieudonne.FVModule.IsFiniteFree` — the finiteness/freeness predicate used
  to state the classification boundary.
-/

universe u v w

namespace Va3
namespace Dieudonne

/-- **An `F`-`V` module over `(Λ, σ)`** (`p` a natural number).

This is the object Vasiu's §5.2 evaluation produces at the trivial PD
thickening `W(k) ↠ k`: an actual `Λ`-module `carrier` equipped with

* a `σ`-semilinear additive endomorphism `F` (the Frobenius `Φ_M` of §5.2.2);
* a `σ⁻¹`-semilinear additive endomorphism `V` (the Verschiebung);
* the actual relations `F ∘ V = V ∘ F = p`.

All four axioms are actual equalities of functions, not predicates chosen by
the caller. -/
structure FVModule (Λ : Type u) [CommRing Λ] (sigma : Λ ≃+* Λ) (p : ℕ) where
  /-- The underlying `Λ`-module. -/
  carrier : Type v
  [addCommGroup : AddCommGroup carrier]
  [isModule : Module Λ carrier]
  /-- The Frobenius, `σ`-semilinear. -/
  F : carrier →+ carrier
  /-- The Verschiebung, `σ⁻¹`-semilinear. -/
  V : carrier →+ carrier
  /-- `F` is `σ`-semilinear: `F (a • m) = σ a • F m`. -/
  F_semilinear : ∀ (a : Λ) (m : carrier), F (a • m) = sigma a • F m
  /-- `V` is `σ⁻¹`-semilinear: `V (σ a • m) = a • V m`. -/
  V_semilinear : ∀ (a : Λ) (m : carrier), V (sigma a • m) = a • V m
  /-- `F V = p`. -/
  F_V : ∀ m, F (V m) = (p : Λ) • m
  /-- `V F = p`. -/
  V_F : ∀ m, V (F m) = (p : Λ) • m

namespace FVModule

attribute [instance] FVModule.addCommGroup FVModule.isModule

variable {Λ : Type u} [CommRing Λ] {sigma : Λ ≃+* Λ} {p : ℕ}

/-- The `σ⁻¹`-semilinearity of `V` in the form `V (a • m) = σ⁻¹ a • V m`. -/
theorem V_semilinear' (M : FVModule.{u, v} Λ sigma p) (a : Λ) (m : M.carrier) :
    M.V (a • m) = sigma.symm a • M.V m := by
  have := M.V_semilinear (sigma.symm a) m
  rwa [sigma.apply_symm_apply] at this

/-! ### Morphisms -/

/-- **A morphism of `F`-`V` modules**: a `Λ`-linear map commuting with `F` and
with `V`.  This is the morphism notion in which the candidate realisation is
functorial. -/
structure Hom (M N : FVModule.{u, v} Λ sigma p) where
  /-- The underlying `Λ`-linear map. -/
  toLinearMap : M.carrier →ₗ[Λ] N.carrier
  /-- Compatibility with `F`. -/
  map_F : ∀ m, toLinearMap (M.F m) = N.F (toLinearMap m)
  /-- Compatibility with `V`. -/
  map_V : ∀ m, toLinearMap (M.V m) = N.V (toLinearMap m)

namespace Hom

/-- The identity morphism of `F`-`V` modules. -/
def id (M : FVModule.{u, v} Λ sigma p) : Hom M M where
  toLinearMap := LinearMap.id
  map_F _ := rfl
  map_V _ := rfl

/-- Composition of morphisms of `F`-`V` modules. -/
def comp {M N P : FVModule.{u, v} Λ sigma p} (g : Hom N P) (f : Hom M N) : Hom M P where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_F m := by
    simp only [LinearMap.comp_apply, f.map_F, g.map_F]
  map_V m := by
    simp only [LinearMap.comp_apply, f.map_V, g.map_V]

@[simp] theorem id_toLinearMap (M : FVModule.{u, v} Λ sigma p) :
    (Hom.id M).toLinearMap = LinearMap.id := rfl

@[simp] theorem comp_toLinearMap {M N P : FVModule.{u, v} Λ sigma p}
    (g : Hom N P) (f : Hom M N) :
    (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap := rfl

/-- Composition is associative. -/
theorem comp_assoc {M N P Q : FVModule.{u, v} Λ sigma p}
    (h : Hom P Q) (g : Hom N P) (f : Hom M N) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

end Hom

/-! ### The zero object -/

/-- **The zero `F`-`V` module.**  It witnesses that `FVModule` is inhabited; it
is the candidate module of the trivial `p`-divisible group, and also the
candidate module of *any* `p`-divisible group for degenerate coefficient data
(see the hostile guards). -/
def zero (Λ : Type u) [CommRing Λ] (sigma : Λ ≃+* Λ) (p : ℕ) :
    FVModule.{u, v} Λ sigma p where
  carrier := PUnit
  F := 0
  V := 0
  F_semilinear _ _ := rfl
  V_semilinear _ _ := rfl
  F_V _ := rfl
  V_F _ := rfl

/-! ### Duality (round instruction §9) -/

/-- The `F` operator of the dual: `f ↦ σ ∘ f ∘ V`.  Well defined because `V` is
`σ⁻¹`-semilinear. -/
def dualF (M : FVModule.{u, v} Λ sigma p) :
    (M.carrier →ₗ[Λ] Λ) →+ (M.carrier →ₗ[Λ] Λ) where
  toFun f :=
    { toFun := fun m => sigma (f (M.V m))
      map_add' := fun m n => by simp
      map_smul' := fun a m => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [M.V_semilinear' a m, map_smul, smul_eq_mul, map_mul, sigma.apply_symm_apply] }
  map_zero' := by ext m; simp
  map_add' f g := by ext m; simp

/-- The `V` operator of the dual: `f ↦ σ⁻¹ ∘ f ∘ F`.  Well defined because `F`
is `σ`-semilinear. -/
def dualV (M : FVModule.{u, v} Λ sigma p) :
    (M.carrier →ₗ[Λ] Λ) →+ (M.carrier →ₗ[Λ] Λ) where
  toFun f :=
    { toFun := fun m => sigma.symm (f (M.F m))
      map_add' := fun m n => by simp
      map_smul' := fun a m => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [M.F_semilinear a m, map_smul, smul_eq_mul, map_mul, sigma.symm_apply_apply] }
  map_zero' := by ext m; simp
  map_add' f g := by ext m; simp

/-- **The dual `F`-`V` module** `M^∨ = Hom_Λ(M, Λ)` with `F` and `V` exchanged:
`F_{M^∨} = σ ∘ (−) ∘ V_M` and `V_{M^∨} = σ⁻¹ ∘ (−) ∘ F_M`.

This is the actual construction that makes the *contravariant/covariant* flip of
Va3 §5.2 available, and is the reason duals of the crystalline realisation are
meaningful (round instruction §9). -/
def dual (M : FVModule.{u, v} Λ sigma p) : FVModule.{u, max u v} Λ sigma p where
  carrier := M.carrier →ₗ[Λ] Λ
  F := M.dualF
  V := M.dualV
  F_semilinear a f := by
    ext m
    show sigma ((a • f) (M.V m)) = (sigma a • M.dualF f) m
    simp only [LinearMap.smul_apply, smul_eq_mul, map_mul]
    rfl
  V_semilinear a f := by
    ext m
    show sigma.symm ((sigma a • f) (M.F m)) = (a • M.dualV f) m
    simp only [LinearMap.smul_apply, smul_eq_mul, map_mul, sigma.symm_apply_apply]
    rfl
  F_V f := by
    ext m
    show sigma (sigma.symm (f (M.F (M.V m)))) = ((p : Λ) • f) m
    rw [sigma.apply_symm_apply, M.F_V]
    simp [smul_eq_mul]
  V_F f := by
    ext m
    show sigma.symm (sigma (f (M.V (M.F m)))) = ((p : Λ) • f) m
    rw [sigma.symm_apply_apply, M.V_F]
    simp [smul_eq_mul]

/-! ### Finiteness -/

/-- **Finite freeness of an `F`-`V` module.**  Va3 §5.2.2 states that its `M` is
a free module of rank `dim_ℚ(W)`; for the candidate this is a property to be
proved, not data, and it is false for degenerate coefficient data. -/
def IsFiniteFree (M : FVModule.{u, v} Λ sigma p) : Prop :=
  Module.Free Λ M.carrier ∧ Module.Finite Λ M.carrier

/-- The zero module is finite free. -/
theorem zero_isFiniteFree (Λ : Type u) [CommRing Λ] (sigma : Λ ≃+* Λ) (p : ℕ) :
    (zero.{u, v} Λ sigma p).IsFiniteFree :=
  ⟨Module.Free.of_subsingleton Λ PUnit.{v + 1}, by
    constructor
    refine ⟨∅, ?_⟩
    apply Submodule.eq_top_iff'.2
    intro x
    have : x = 0 := rfl
    simp [this]⟩

end FVModule

end Dieudonne
end Va3
