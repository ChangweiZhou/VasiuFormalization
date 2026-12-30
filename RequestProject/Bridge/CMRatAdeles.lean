import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Extension
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.Global.Adeles.FiniteBaseChange
import RequestProject.Bridge.TauCetiArtin

/-!
# The finite adeles of `ℚ` over `ℤ` and over `𝓞 ℚ`

The extension map `𝔸_f(ℤ, ℚ) → 𝔸_f(𝓞 ℚ, ℚ)` is bijective: transporting along the ring
isomorphism `𝓞 ℚ ≃+* ℤ` gives an algebra `𝓞 ℚ → ℤ`, and the two extension maps compose to the
identity both ways (`finiteAdeleExtension_comp`, `finiteAdeleExtension_self`). This lets the
base change theorem of TauCeti (stated over `𝓞 K`) apply to `𝔸_f ⊗[ℚ] E`.
-/

set_option backward.isDefEq.respectTransparency true

open IsDedekindDomain NumberField TensorProduct
open scoped FiniteAdeleExtension

namespace VasiuICM.TauCetiBridge.RatAdeles

local notation "𝒪N" => _root_.NumberField.RingOfIntegers

/-- The algebra `𝓞 ℚ → ℤ` along the isomorphism `𝓞 ℚ ≃+* ℤ`. -/
noncomputable local instance algebraRatInt : Algebra (𝒪N ℚ) ℤ :=
  (Rat.ringOfIntegersEquiv : 𝒪N ℚ →+* ℤ).toAlgebra

theorem algebraMap_ratInt (x : 𝒪N ℚ) : algebraMap (𝒪N ℚ) ℤ x = Rat.ringOfIntegersEquiv x := rfl

local instance : IsScalarTower (𝒪N ℚ) ℤ ℚ := IsScalarTower.of_algebraMap_eq fun x ↦ by
  rw [algebraMap_ratInt, eq_intCast, Rat.ringOfIntegersEquiv_apply_coe]

local instance : Algebra.IsIntegral (𝒪N ℚ) ℤ :=
  ⟨fun x ↦ ⟨Polynomial.X - Polynomial.C (Rat.ringOfIntegersEquiv.symm x),
    Polynomial.monic_X_sub_C _, by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, algebraMap_ratInt,
        RingEquiv.apply_symm_apply, sub_self]⟩⟩

local instance : IsScalarTower ℤ (𝒪N ℚ) ℤ := IsScalarTower.of_algebraMap_eq fun x ↦ by simp

local instance : IsScalarTower (𝒪N ℚ) ℤ (𝒪N ℚ) := IsScalarTower.of_algebraMap_eq fun x ↦ by
  rw [algebraMap_ratInt]
  exact (Rat.ringOfIntegersEquiv.symm_apply_apply x).symm.trans (by simp)

/-- **The finite adeles of `ℚ` over `ℤ` and over `𝓞 ℚ` agree.** -/
theorem finiteAdeleExtension_int_ratInt_bijective :
    Function.Bijective (finiteAdeleExtension ℤ ℚ (𝒪N ℚ) ℚ) := by
  refine Function.bijective_iff_has_inverse.2 ⟨finiteAdeleExtension (𝒪N ℚ) ℚ ℤ ℚ, ?_, ?_⟩
  · intro a
    have := congrArg (· a) (finiteAdeleExtension_comp ℤ ℚ (𝒪N ℚ) ℚ ℤ ℚ)
    simp only [RingHom.coe_comp, Function.comp_apply, finiteAdeleExtension_self] at this
    exact this
  · intro a
    have := congrArg (· a) (finiteAdeleExtension_comp (𝒪N ℚ) ℚ ℤ ℚ (𝒪N ℚ) ℚ)
    simp only [RingHom.coe_comp, Function.comp_apply, finiteAdeleExtension_self] at this
    exact this

variable (E : Type) [Field E] [NumberField E]

/-- **`𝔸_f ⊗[ℚ] E ≅ 𝔸_{E,f}`**: the comparison map of `TauCetiBridge.finiteAdeleTensorHom` is
bijective. -/
theorem finiteAdeleTensorHom_bijective : Function.Bijective (finiteAdeleTensorHom E) := by
  let e₀ : FiniteAdeleRing ℤ ℚ →ₗ[ℚ] FiniteAdeleRing (𝒪N ℚ) ℚ :=
    { toFun := finiteAdeleExtension ℤ ℚ (𝒪N ℚ) ℚ
      map_add' := map_add _
      map_smul' := fun q a ↦ by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, RingHom.id_apply,
          finiteAdeleExtension_algebraMap, Algebra.algebraMap_self, RingHom.id_apply] }
  let e : FiniteAdeleRing ℤ ℚ ≃ₗ[ℚ] FiniteAdeleRing (𝒪N ℚ) ℚ :=
    LinearEquiv.ofBijective e₀ finiteAdeleExtension_int_ratInt_bijective
  let f₁ := TensorProduct.congr e (LinearEquiv.refl ℚ E)
  have h : ∀ t, finiteAdeleTensorHom E t =
      TauCeti.GlobalNumberFields.finiteAdeleBaseChangeHom ℚ E (f₁ t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a x =>
      simp only [f₁, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
        TauCeti.GlobalNumberFields.finiteAdeleBaseChangeHom_tmul]
      change finiteAdeleExtension ℤ ℚ (𝒪N E) E a * algebraMap E _ x = _
      congr 1
      change _ = finiteAdeleExtension (𝒪N ℚ) ℚ (𝒪N E) E (finiteAdeleExtension ℤ ℚ (𝒪N ℚ) ℚ a)
      rw [← RingHom.comp_apply, finiteAdeleExtension_comp]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  have hfun : ⇑(finiteAdeleTensorHom E) =
      TauCeti.GlobalNumberFields.finiteAdeleBaseChangeHom ℚ E ∘ f₁ := funext h
  rw [hfun]
  exact (TauCeti.GlobalNumberFields.finiteAdeleBaseChangeHom_bijective ℚ E).comp f₁.bijective

end VasiuICM.TauCetiBridge.RatAdeles
