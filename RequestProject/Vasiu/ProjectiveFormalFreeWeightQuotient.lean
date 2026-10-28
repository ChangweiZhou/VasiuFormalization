import RequestProject.Vasiu.ProjectiveFormalFreeFinsuppQuotient
import Mathlib.Algebra.Algebra.Operations

/-! The coefficient-ideal quotient of the ACTUAL Laurent weight module is
the SAME exponent module over R/I. Infinite exponent sets are allowed;
the proof uses finite support, not finite generation of Laurent terms. -/
noncomputable section
universe u
namespace VasiuICM
variable (N : ℕ) (J : Finset (Fin N)) (R : Type u) [CommRing R] (n : ℤ) (I : Ideal R)

def partialLaurentWeightCoefficientQuotientEquiv :
    (partialLaurentWeightComponent N J R n ⧸
      (I • (⊤ : Submodule R (partialLaurentWeightComponent N J R n)))) ≃ₗ[R]
        partialLaurentWeightComponent N J (R ⧸ I) n := by
  let E := {e : partialLaurentExponent N J | partialLaurentWeight N J e = n}
  let eR := partialLaurentWeightComponentEquiv N J R n
  let eQ := (partialLaurentWeightComponentEquiv N J (R ⧸ I) n).restrictScalars R
  have hm : (I • (⊤ : Submodule R (partialLaurentWeightComponent N J R n))).map
      eR.toLinearMap = I • (⊤ : Submodule R (E →₀ R)) := by
    rw [Submodule.map_smul'',Submodule.map_top,eR.range]
  exact (Submodule.Quotient.equiv _ _ eR hm).trans
    ((finsuppCoefficientQuotientEquiv R E I).trans eQ.symm)

theorem partialLaurentWeightCoefficientQuotientEquiv_mk
    (p : partialLaurentWeightComponent N J R n) :
    partialLaurentWeightCoefficientQuotientEquiv N J R n I (Submodule.Quotient.mk p) =
      ⟨partialLaurentCoefficientRingMap (Ideal.Quotient.mk I) J p.val,
        partialLaurentCoefficientRingMap_weight (Ideal.Quotient.mk I) J n p.val p.property⟩ := by
  apply (partialLaurentWeightComponentEquiv N J (R ⧸ I) n).injective
  change (partialLaurentWeightComponentEquiv N J (R ⧸ I) n)
    ((partialLaurentWeightComponentEquiv N J (R ⧸ I) n).symm
      (finsuppCoefficientReduction R
        {e : partialLaurentExponent N J | partialLaurentWeight N J e = n} I
        (partialLaurentWeightComponentEquiv N J R n p))) = _
  rw [LinearEquiv.apply_symm_apply]
  apply Finsupp.ext
  intro e
  rfl

end VasiuICM
#print axioms VasiuICM.partialLaurentWeightCoefficientQuotientEquiv
#print axioms VasiuICM.partialLaurentWeightCoefficientQuotientEquiv_mk
