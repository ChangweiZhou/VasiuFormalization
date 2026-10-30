import RequestProject.Crystalline.DrinfeldSectionArithmetic

/-! Natural coefficient pairs evaluate in the ORIGINAL represented section
group without choosing new residue representatives or a point-group model. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
  (G : CommGroupSchemeOver (Spec (.of R)))
  {T : Scheme.{u}} (t : T ⟶ Spec (.of R))
  {n : ℕ} [NeZero n] (P Q : SchemeHomOver t G.hom)
  (hP : (schemeHomOverToOverHom P)^n=1)
  (hQ : (schemeHomOverToOverHom Q)^n=1)

theorem drinfeldIndexHom_nat_pair (a b : ℕ) :
    G.drinfeldIndexHom t P Q hP hQ (Multiplicative.ofAdd ((a : ZMod n),(b : ZMod n))) =
      (schemeHomOverToOverHom P)^a * (schemeHomOverToOverHom Q)^b := by
  rw [G.drinfeldIndexHom_apply, G.toAnthropicRelativeGroupLaw_linComb,
    ZMod.val_natCast, ZMod.val_natCast,
    ← pow_eq_pow_mod a hP, ← pow_eq_pow_mod b hQ]

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.drinfeldIndexHom_nat_pair
