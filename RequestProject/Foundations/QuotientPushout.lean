import RequestProject.Foundations.InvariantsFlatBaseChange
import Mathlib.RingTheory.IsTensorProduct

/-!
# Invariant rings under flat base change (pushout form)

A pushout square of rings `A → B`, `A → A'`, `B → B'`, `A' → B'` with `A'` flat over `A`, a compact
group `H` acting on `B` by `A`-algebra maps with open stabilisers, `B^H = A` and `A → B` injective, and
an action on `B'` by `A'`-algebra maps extending it. Then `A' → B'` is injective, stabilisers in `B'`
are open, and `B'^H = A'` (`QuotientPushout.injective`, `isOpen_stab`, `exists_of_invariant`).
Ring-theoretic core of OPEN-10 (level quotients commute with flat base change).
-/

namespace VasiuICM.Foundations.QuotientPushout

open TensorProduct

variable {A A' B B' : Type*} [CommRing A] [CommRing A'] [CommRing B] [CommRing B']
  [Algebra A A'] [Algebra A B] [Algebra A' B'] [Algebra B B'] [Algebra A B']
  [IsScalarTower A A' B'] [IsScalarTower A B B'] [Algebra.IsPushout A A' B B']
  {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  (σ : H →* (B →ₐ[A] B)) (σ' : H →* (B' →ₐ[A'] B'))
  (hcomp : ∀ h b, σ' h (algebraMap B B' b) = algebraMap B B' (σ h b))

variable (A A' B B') in
/-- The pushout identification `A' ⊗ B ≃ B'`. -/
noncomputable abbrev eqv : A' ⊗[A] B ≃ₐ[A'] B' := Algebra.IsPushout.equiv A A' B B'

local notation "𝔢" => eqv A A' B B'

theorem e_tmul (a : A') (b : B) : 𝔢 (a ⊗ₜ[A] b) = algebraMap A' B' a * algebraMap B B' b := by
  simp [Algebra.IsPushout.equiv_tmul]

/-- The linear action on `B`. -/
def σL : H →* Module.End A B where
  toFun h := (σ h).toLinearMap
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

include hcomp in
theorem σ'_e (h : H) (x : A' ⊗[A] B) : σ' h (𝔢 x) = 𝔢 ((σL σ h).lTensor A' x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [σL, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
      e_tmul, map_mul, AlgHom.commutes, hcomp]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem algebraMap_eq (a : A') :
    algebraMap A' B' a = 𝔢 ((Algebra.linearMap A B).lTensor A' ((TensorProduct.rid A A').symm a)) := by
  simp [e_tmul]

variable [Module.Flat A A']

/-- **`A' → B'` is injective.** -/
theorem injective (hinj : Function.Injective (algebraMap A B)) : Function.Injective (algebraMap A' B') := by
  intro a₁ a₂ h
  rw [algebraMap_eq (A := A) (B := B), algebraMap_eq (A := A) (B := B)] at h
  have h2 := (eqv A A' B B').injective h
  have hfl : Function.Injective ((Algebra.linearMap A B).lTensor A') :=
    Module.Flat.lTensor_preserves_injective_linearMap _ hinj
  exact (TensorProduct.rid A A').symm.injective (hfl h2)

omit [Module.Flat A A'] in
include hcomp in
/-- **Stabilisers in `B'` are open.** -/
theorem isOpen_stab (hstab : ∀ b, IsOpen {h | σ h b = b}) (b' : B') : IsOpen {h | σ' h b' = b'} := by
  classical
  obtain ⟨x, rfl⟩ := (eqv A A' B B').surjective b'
  obtain ⟨S, y, rfl⟩ := exists_finset_mem_range x
  let U : Set H := ⋂ s ∈ S, {h | σ h s = s}
  have hU : IsOpen U := isOpen_biInter_finset fun s _ => hstab s
  have hUfix : ∀ u ∈ U, σ' u (𝔢 ((Submodule.span A (S : Set B)).subtype.lTensor A' y)) =
      𝔢 ((Submodule.span A (S : Set B)).subtype.lTensor A' y) := by
    intro u hu
    rw [σ'_e σ σ' hcomp, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    congr 3
    ext ⟨b, hb⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply]
    refine Submodule.span_induction (fun s hs => ?_) (by simp) (fun _ _ _ _ h1 h2 => ?_)
      (fun c _ _ h1 => ?_) hb
    · exact (Set.mem_iInter₂.1 hu s hs)
    · simp only [σL, MonoidHom.coe_mk, OneHom.coe_mk, AlgHom.toLinearMap_apply, map_add] at h1 h2 ⊢
      rw [h1, h2]
    · simp only [σL, MonoidHom.coe_mk, OneHom.coe_mk, AlgHom.toLinearMap_apply, map_smul] at h1 ⊢
      rw [h1]
  rw [isOpen_iff_forall_mem_open]
  intro h₀ hh₀
  refine ⟨(h₀ * ·) '' U, ?_, (isOpenMap_mul_left h₀) U hU, ⟨1, by simp [U], by simp⟩⟩
  rintro _ ⟨u, hu, rfl⟩
  show σ' (h₀ * u) _ = _
  rw [map_mul, AlgHom.mul_apply, hUfix u hu]
  exact hh₀

include hcomp in
/-- **`H`-invariants of `B'` come from `A'`.** -/
theorem exists_of_invariant (hstab : ∀ b, IsOpen {h | σ h b = b})
    (hinv : ∀ b, (∀ h, σ h b = b) → ∃ a, algebraMap A B a = b) (b' : B') (hb' : ∀ h, σ' h b' = b') :
    ∃ a', algebraMap A' B' a' = b' := by
  obtain ⟨x, rfl⟩ := (eqv A A' B B').surjective b'
  have hx : x ∈ fixed fun h => (σL σ h).lTensor A' := by
    rw [mem_fixed]
    intro h
    apply (eqv A A' B B').injective
    rw [← σ'_e σ σ' hcomp, hb']
  rw [← range_lTensor_fixed_of_isOpen (σL σ) (fun b => hstab b)] at hx
  obtain ⟨z, rfl⟩ := hx
  clear hb'
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul a b =>
    obtain ⟨c, hc⟩ := hinv b.1 fun h => (mem_fixed _).1 b.2 h
    refine ⟨a * algebraMap A A' c, ?_⟩
    simp only [LinearMap.lTensor_tmul, Submodule.subtype_apply, e_tmul, map_mul, ← hc]
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  | add x y hx hy =>
    obtain ⟨a₁, h₁⟩ := hx
    obtain ⟨a₂, h₂⟩ := hy
    exact ⟨a₁ + a₂, by rw [map_add, h₁, h₂, ← map_add, ← map_add]⟩

end VasiuICM.Foundations.QuotientPushout
