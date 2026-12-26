import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.Morphisms.Integral

/-!
# A cofiltered limit of integral transitions has integral projections

`D : I ⥤ Scheme`, `I` cofiltered, with integral transition maps, and `c` a limit cone. Each
projection `c.π.app i` is integral: it is affine (Mathlib `isAffineHom_π_app`), and every section
over the preimage of an affine open `U` of `D i` comes from some `D j`, `j → i`
(`exists_appTop_π_eq_of_isAffine_of_isLimit` applied to `isLimitOpensCone`), where it is integral
over `Γ(D i, U)` because the transition is.

Used for (G2) of the route to `IsGood`: the projections `M → M/K` of a full model whose levels have
finite transitions are integral, hence universally closed.
-/

noncomputable section

namespace VasiuICM.LimitIntegral

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u}) (c : Cone D)
  (hc : IsLimit c)

theorem appLE_congr {X Y : Scheme.{u}} {f f' : X ⟶ Y} (h : f = f') (U : Y.Opens) (V : X.Opens)
    (e e') : f.appLE U V e = f'.appLE U V e' := by
  subst h; rfl

include hc in
theorem isIntegralHom_π_app [hD : ∀ {i j} (f : i ⟶ j), IsIntegralHom (D.map f)] (i : I) :
    IsIntegralHom (c.π.app i) := by
  have hAff : IsAffineHom (c.π.app i) := isAffineHom_π_app D c hc i
  refine ⟨fun U hU => ?_⟩
  intro s
  have : ∀ j : Over i, IsAffine ((opensDiagram D i U).obj j) := fun j => hU.preimage _
  obtain ⟨j, t, ht⟩ := exists_appTop_π_eq_of_isAffine_of_isLimit _ _
    (isLimitOpensCone D c hc i U) ((c.π.app i ⁻¹ᵁ U).topIso.inv s)
  have e : c.π.app i ⁻¹ᵁ U ≤ c.π.app j.left ⁻¹ᵁ (D.map j.hom ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, c.w]
  have h1 : ((opensCone D c i U).π.app j).app ⊤ = (D.map j.hom ⁻¹ᵁ U).topIso.hom ≫
      (c.π.app j.left).appLE (D.map j.hom ⁻¹ᵁ U) (c.π.app i ⁻¹ᵁ U) e ≫
        (c.π.app i ⁻¹ᵁ U).topIso.inv :=
    Scheme.Hom.resLE_app_top _ _
  have ht' : ((opensCone D c i U).π.app j).app ⊤ t = (c.π.app i ⁻¹ᵁ U).topIso.inv s := ht
  rw [h1] at ht'
  simp only [CommRingCat.comp_apply] at ht'
  have hs := (ConcreteCategory.bijective_of_isIso (c.π.app i ⁻¹ᵁ U).topIso.inv).1 ht'
  have hcomp : (D.map j.hom).app U ≫
      (c.π.app j.left).appLE (D.map j.hom ⁻¹ᵁ U) (c.π.app i ⁻¹ᵁ U) e = (c.π.app i).app U := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.app_eq_appLE]
    exact appLE_congr (c.w j.hom) _ _ _ _
  obtain ⟨p, hp, hpt⟩ := ((D.map j.hom).isIntegral_app U hU)
    ((D.map j.hom ⁻¹ᵁ U).topIso.hom t)
  refine ⟨p, hp, ?_⟩
  rw [← hs, ← hcomp]
  have := Polynomial.hom_eval₂ p ((D.map j.hom).app U).hom
    ((c.π.app j.left).appLE (D.map j.hom ⁻¹ᵁ U) (c.π.app i ⁻¹ᵁ U) e).hom
    ((D.map j.hom ⁻¹ᵁ U).topIso.hom t)
  rw [hpt, map_zero] at this
  exact this.symm

end VasiuICM.LimitIntegral
