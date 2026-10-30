import RequestProject.Vasiu.IntrinsicCyclicInverseLabelSectionHom

/-! Exact inverse-labelled cyclic sections expressed in a normalized upper
basis. Only the first-generator equality [N]A=P is supplied; the inverse
label is retained as the natural representative of -c, not silently swapped. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
local notation "S" => Spec (CommRingCat.of R)

theorem cyclicInverseLabelSectionHom_upperIndex
    (d N : ℕ) [NeZero d] [NeZero N]
    (P Q A B : SchemeHomOver (𝟙 S) G.hom)
    (hP : (schemeHomOverToOverHom P)^d = 1)
    (hQ : (schemeHomOverToOverHom Q)^d = 1)
    (hA : (schemeHomOverToOverHom A)^(d*N) = 1)
    (hB : (schemeHomOverToOverHom B)^(d*N) = 1)
    (hAP : (schemeHomOverToOverHom A)^N = schemeHomOverToOverHom P)
    (c : Multiplicative (ZMod d)) :
    G.cyclicInverseLabelSectionHom d P Q hP hQ c =
      G.drinfeldIndexHom (𝟙 S) A B hA hB
        (Multiplicative.ofAdd
          ((N : ZMod (d*N)) * ((-c.toAdd).val : ZMod (d*N)), 0)) := by
  have hc : (N : ZMod (d*N)) * ((-c.toAdd).val : ZMod (d*N)) =
      ((N * (-c.toAdd).val : ℕ) : ZMod (d*N)) := by
    simp only [Nat.cast_mul]
  rw [hc]
  change (schemeHomOverToOverHom P)^(-c.toAdd).val *
      (schemeHomOverToOverHom Q)^(0 : ZMod d).val =
    (schemeHomOverToOverHom A)^((N * (-c.toAdd).val : ℕ) : ZMod (d*N)).val *
      (schemeHomOverToOverHom B)^(0 : ZMod (d*N)).val
  simp only [ZMod.val_zero, pow_zero, mul_one, ZMod.val_natCast]
  rw [← pow_eq_pow_mod _ hA, pow_mul, hAP]

 theorem cyclicInverseLabelSectionHom_upperIndex_left
    (d N : ℕ) [NeZero d] [NeZero N]
    (P Q A B : SchemeHomOver (𝟙 S) G.hom)
    (hP : (schemeHomOverToOverHom P)^d = 1)
    (hQ : (schemeHomOverToOverHom Q)^d = 1)
    (hA : (schemeHomOverToOverHom A)^(d*N) = 1)
    (hB : (schemeHomOverToOverHom B)^(d*N) = 1)
    (hAP : (schemeHomOverToOverHom A)^N = schemeHomOverToOverHom P)
    (c : Multiplicative (ZMod d)) :
    (G.cyclicInverseLabelSectionHom d P Q hP hQ c).left =
      G.toAnthropicRelativeGroupLaw.basisTupleOver (d*N) (𝟙 S) A B
        (DrinfeldIndex.pairEquiv
          ((N : ZMod (d*N)) * ((-c.toAdd).val : ZMod (d*N)), 0)) := by
  rw [G.cyclicInverseLabelSectionHom_upperIndex d N P Q A B hP hQ hA hB hAP]
  exact G.drinfeldIndexHom_left (𝟙 S) A B hA hB _

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.cyclicInverseLabelSectionHom_upperIndex_left
