import RequestProject.Reuse.ResiduePointLocalMap

noncomputable section
namespace VasiuICM
open IsLocalRing
variable {S R : Type*} [CommRing S] [CommRing R] [IsLocalRing R]
variable (f : S →+* R) (q : Ideal S) [q.IsMaximal]
variable (hq : q = RingHom.ker ((residue R).comp f))
variable (hs : Function.Surjective ((residue R).comp f))

def residuePointLocalResidueEquiv : ResidueField (Localization.AtPrime q) ≃+* ResidueField R :=
  (IsLocalization.AtPrime.equivQuotMaximalIdeal q (Localization.AtPrime q)).toRingEquiv.symm.trans
    ((Ideal.quotEquivOfEq hq).trans
      (((residue R).comp f).quotientKerEquivOfSurjective hs))

theorem residuePointLocalResidueEquiv_algebraMap (s : S) :
    residuePointLocalResidueEquiv f q hq hs
      (residue (Localization.AtPrime q) (algebraMap S (Localization.AtPrime q) s)) =
        residue R (f s) := by
  have h := IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk q
    (Localization.AtPrime q) s
  change _ = residue (Localization.AtPrime q) (algebraMap S (Localization.AtPrime q) s) at h
  rw [← h]
  change (((residue R).comp f).quotientKerEquivOfSurjective hs)
    ((Ideal.quotEquivOfEq hq)
      ((IsLocalization.AtPrime.equivQuotMaximalIdeal q (Localization.AtPrime q)).symm
        ((IsLocalization.AtPrime.equivQuotMaximalIdeal q (Localization.AtPrime q))
          (Ideal.Quotient.mk q s)))) = _
  rw [AlgEquiv.symm_apply_apply]
  rfl

theorem residuePointLocalResidueEquiv_residue (z : Localization.AtPrime q) :
    residuePointLocalResidueEquiv f q hq hs (residue (Localization.AtPrime q) z) =
      residue R (residuePointLocalMap f q hq z) := by
  have h : (residuePointLocalResidueEquiv f q hq hs).toRingHom.comp
      (residue (Localization.AtPrime q)) =
        (residue R).comp (residuePointLocalMap f q hq) := by
    apply IsLocalization.ringHom_ext q.primeCompl
    ext s
    exact (residuePointLocalResidueEquiv_algebraMap f q hq hs s).trans
      (congrArg (residue R) (residuePointLocalMap_algebraMap f q hq s).symm)
  exact RingHom.congr_fun h z
end VasiuICM
#print axioms VasiuICM.residuePointLocalResidueEquiv
#print axioms VasiuICM.residuePointLocalResidueEquiv_algebraMap
#print axioms VasiuICM.residuePointLocalResidueEquiv_residue
