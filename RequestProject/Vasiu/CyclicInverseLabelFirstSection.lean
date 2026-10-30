import RequestProject.Vasiu.IntrinsicCyclicInverseLabelSectionHom

/-! The inverse label -1 gives the literal first generator, including the
modular exponent readback. No choice of kernel enumeration is changed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
local notation "S" => Spec (CommRingCat.of R)
theorem cyclicInverseLabelSectionHom_first
    (n : ℕ) [NeZero n] (P Q : SchemeHomOver (𝟙 S) G.hom)
    (hP : (schemeHomOverToOverHom P)^n=1)
    (hQ : (schemeHomOverToOverHom Q)^n=1) :
    G.cyclicInverseLabelSectionHom n P Q hP hQ (Multiplicative.ofAdd (-1)) =
      schemeHomOverToOverHom P := by
  rw [cyclicInverseLabelSectionHom_apply]
  change G.drinfeldIndexHom (𝟙 S) P Q hP hQ
    (Multiplicative.ofAdd (-(-1 : ZMod n), 0)) = _
  rw [neg_neg]
  change (schemeHomOverToOverHom P)^(1 : ZMod n).val *
    (schemeHomOverToOverHom Q)^(0 : ZMod n).val = _
  simp only [ZMod.val_zero, pow_zero, mul_one]
  rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ hP, pow_one]
end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.cyclicInverseLabelSectionHom_first
