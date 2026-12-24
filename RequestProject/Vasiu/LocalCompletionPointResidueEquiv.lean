import RequestProject.Vasiu.LocalCompletionResiduePoint

/-! The localization at the produced completion residue point has exactly
the original residue field, with the literal evaluation-map readback. -/
noncomputable section
universe u
namespace VasiuICM
variable (B : Type u) [CommRing B] [IsLocalRing B]

def localCompletionPointResidueEquiv :
    IsLocalRing.ResidueField (LocalCompletionPointRing B) ≃+*
      (B ⧸ IsLocalRing.maximalIdeal B) :=
  (IsLocalization.AtPrime.equivQuotMaximalIdeal
    (localCompletionResiduePoint B) (LocalCompletionPointRing B)).toRingEquiv.symm.trans
      (RingHom.quotientKerEquivOfSurjective
        (AdicCompletion.evalOneₐ_surjective (IsLocalRing.maximalIdeal B)))

theorem localCompletionPointResidueEquiv_completion (x : LocalMaximalCompletion B) :
    localCompletionPointResidueEquiv B
      (IsLocalRing.residue (LocalCompletionPointRing B)
        (algebraMap (LocalMaximalCompletion B) (LocalCompletionPointRing B) x)) =
      localCompletionResidueMap B x := by
  have h := IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk
    (localCompletionResiduePoint B) (LocalCompletionPointRing B) x
  change (RingHom.quotientKerEquivOfSurjective
      (AdicCompletion.evalOneₐ_surjective (IsLocalRing.maximalIdeal B)))
    ((IsLocalization.AtPrime.equivQuotMaximalIdeal
      (localCompletionResiduePoint B) (LocalCompletionPointRing B)).symm
      (Ideal.Quotient.mk _ (algebraMap (LocalMaximalCompletion B)
        (LocalCompletionPointRing B) x))) = localCompletionResidueMap B x
  rw [← h, AlgEquiv.symm_apply_apply]
  rfl

def localCompletionPointResidueMap :
    LocalCompletionPointRing B →+* (B ⧸ IsLocalRing.maximalIdeal B) :=
  (localCompletionPointResidueEquiv B).toRingHom.comp
    (IsLocalRing.residue (LocalCompletionPointRing B))

@[simp] theorem localCompletionPointResidueMap_completion (x : LocalMaximalCompletion B) :
    localCompletionPointResidueMap B
      (algebraMap (LocalMaximalCompletion B) (LocalCompletionPointRing B) x) =
      localCompletionResidueMap B x :=
  localCompletionPointResidueEquiv_completion B x

theorem localCompletionPointResidueMap_surjective :
    Function.Surjective (localCompletionPointResidueMap B) :=
  (localCompletionPointResidueEquiv B).surjective.comp
    (Ideal.Quotient.mk_surjective)

theorem localCompletionPointResidueMap_ker :
    RingHom.ker (localCompletionPointResidueMap B) =
      IsLocalRing.maximalIdeal (LocalCompletionPointRing B) := by
  ext x
  change localCompletionPointResidueEquiv B
    (IsLocalRing.residue (LocalCompletionPointRing B) x) = 0 ↔ _
  rw [map_eq_zero]
  exact IsLocalRing.residue_eq_zero_iff x

@[simp] theorem localCompletionPointResidueMap_scalar (b : B) :
    localCompletionPointResidueMap B (algebraMap B (LocalCompletionPointRing B) b) =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal B) b := by
  rw [IsScalarTower.algebraMap_apply B (LocalMaximalCompletion B)
    (LocalCompletionPointRing B),localCompletionPointResidueMap_completion]
  exact (AdicCompletion.evalOneₐ (IsLocalRing.maximalIdeal B)).commutes b

end VasiuICM
#print axioms VasiuICM.localCompletionPointResidueEquiv
#print axioms VasiuICM.localCompletionPointResidueEquiv_completion
#print axioms VasiuICM.localCompletionPointResidueMap_surjective
#print axioms VasiuICM.localCompletionPointResidueMap_ker
#print axioms VasiuICM.localCompletionPointResidueMap_scalar
