import RequestProject.Vasiu.TensorInvariantActionEqualizer

/-! Flat base change of the actual finite-group invariant algebra, retaining
native scalars. This uses native flat equalizers and finite tensor products. -/
noncomputable section
open TensorProduct
namespace VasiuICM.FiniteGroupQuotient
variable (R S A H : Type*) [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra R A] [Group H] [MulSemiringAction H A] [SMulCommClass H R A]
  [Fintype H] [DecidableEq H] [Module.Flat R S]
local instance : MulSemiringAction H (S ⊗[R] A) := tensorInvariantAction R S A H
local instance : SMulCommClass H S (S ⊗[R] A) := tensorInvariantSMulCommClass R S A H

def flatTensorInvariantAlgEquiv :
    S ⊗[R] (FixedPoints.subalgebra R A H) ≃ₐ[S]
      FixedPoints.subalgebra S (S ⊗[R] A) H :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S)
    (Subalgebra.equivOfEq _ _ (invariantSubalgebra_eq_equalizer R A H))).trans
      ((flatTensorEqualizerAlgEquiv R S (invariantOrbitMap R A H)
        (Pi.constAlgHom R H A)).trans
          (Subalgebra.equivOfEq _ _ (tensorInvariantEqualizer_eq R S A H)))

@[simp] theorem flatTensorInvariantAlgEquiv_tmul
    (s : S) (a : FixedPoints.subalgebra R A H) :
    (flatTensorInvariantAlgEquiv R S A H (s ⊗ₜ[R] a)).val = s ⊗ₜ[R] (a : A) := by
  change (flatTensorEqualizerAlgEquiv R S (invariantOrbitMap R A H)
    (Pi.constAlgHom R H A) (s ⊗ₜ[R]
      (Subalgebra.equivOfEq _ _ (invariantSubalgebra_eq_equalizer R A H) a))).val = _
  exact flatTensorEqualizerAlgEquiv_tmul R S _ _ s _

end VasiuICM.FiniteGroupQuotient
#print axioms VasiuICM.FiniteGroupQuotient.flatTensorInvariantAlgEquiv
#print axioms VasiuICM.FiniteGroupQuotient.flatTensorInvariantAlgEquiv_tmul
