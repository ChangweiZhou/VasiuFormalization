import RequestProject.Vasiu.ModularCurveComplexUniformization

/-!
# Hecke correspondences on modular complex uniformizations

This module descends level inclusions and finite-adelic right translation to
the represented modular double quotients.  In particular, right translation
by `r` is an actual equivalence from level `K` to `r⁻¹ K r`, and it agrees
with the previously constructed right action on the full Shimura tower.
-/

namespace VasiuICM
namespace ModularCurveShimura

/-- The level obtained by conjugating `K` by right translation with `r`. -/
noncomputable def rightConjugateLevel (K : Subgroup FiniteAdelicGL2)
    (r : FiniteAdelicGL2) : Subgroup FiniteAdelicGL2 :=
  Subgroup.map (MulAut.conj r⁻¹).toMonoidHom K

/-- Inclusion of levels induces the canonical projection on double quotients. -/
noncomputable def levelProjection {K L : Subgroup FiniteAdelicGL2}
    (hKL : K ≤ L) : ComplexShimuraPoints K → ComplexShimuraPoints L :=
  Quotient.map id (by
    intro x y hxy
    obtain ⟨q, k, hX, hA⟩ := hxy
    exact ⟨q, ⟨k, hKL k.2⟩, hX, hA⟩)

/-- Right translation descends from level `K` to its conjugate level. -/
noncomputable def rightTranslateLevel
    (K : Subgroup FiniteAdelicGL2) (r : FiniteAdelicGL2) :
    ComplexShimuraPoints K → ComplexShimuraPoints (rightConjugateLevel K r) :=
  Quotient.map (fun x => (x.1, x.2 * r)) (by
    intro x y hxy
    obtain ⟨q, k, hX, hA⟩ := hxy
    let k' : rightConjugateLevel K r :=
      ⟨r⁻¹ * k * r, ⟨k, k.2, by
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]⟩⟩
    refine ⟨q, k', hX, ?_⟩
    change y.2 * r = rationalToFiniteAdeles q * (x.2 * r) *
      (r⁻¹ * (k : FiniteAdelicGL2) * r)
    rw [hA]
    simp only [mul_assoc, mul_inv_cancel_left])

/-- Translation by `r⁻¹` is the inverse fixed-level map. -/
noncomputable def rightTranslateLevelInv
    (K : Subgroup FiniteAdelicGL2) (r : FiniteAdelicGL2) :
    ComplexShimuraPoints (rightConjugateLevel K r) → ComplexShimuraPoints K :=
  Quotient.map (fun x => (x.1, x.2 * r⁻¹)) (by
    intro x y hxy
    obtain ⟨q, k', hX, hA⟩ := hxy
    obtain ⟨k, hk, hk'⟩ := k'.2
    refine ⟨q, ⟨k, hk⟩, hX, ?_⟩
    change y.2 * r⁻¹ = rationalToFiniteAdeles q * (x.2 * r⁻¹) * k
    rw [hA, ← hk']
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
      mul_assoc, mul_inv_cancel, mul_one])

/-- Right translation is an equivalence between a level and its conjugate. -/
noncomputable def rightTranslateLevelEquiv
    (K : Subgroup FiniteAdelicGL2) (r : FiniteAdelicGL2) :
    ComplexShimuraPoints K ≃ ComplexShimuraPoints (rightConjugateLevel K r) where
  toFun := rightTranslateLevel K r
  invFun := rightTranslateLevelInv K r
  left_inv x := by
    induction x using Quotient.inductionOn with
    | _ x =>
        change Quotient.mk _ (x.1, (x.2 * r) * r⁻¹) = Quotient.mk _ x
        simp
  right_inv x := by
    induction x using Quotient.inductionOn with
    | _ x =>
        change Quotient.mk _ (x.1, (x.2 * r⁻¹) * r) = Quotient.mk _ x
        simp

/-- Fixed-level right translation is induced from the actual full-tower
right action. -/
theorem rightTranslateLevel_towerToLevel
    (K : Subgroup FiniteAdelicGL2) (r : FiniteAdelicGL2)
    (x : ComplexShimuraTowerPoints) :
    rightTranslateLevel K r (towerToLevel K x) =
      towerToLevel (rightConjugateLevel K r) (towerRightTranslate r x) := by
  induction x using Quotient.inductionOn with
  | _ x => rfl

end ModularCurveShimura
end VasiuICM
