import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! The original affine-chart generic pullback is canonically Spec A[1/pi].
The coefficient field is the ACTUAL FractionRing O, not a supplied substitute.
Both projection legs are retained. The DVR FractionRing-away proof is the same
argument as M1156 Va3FlatGenericFibreDensity (blob 27a63f4a503aa0b1269bf9e94672657552f4a35b).
No regularity, Noetherian A, or flatness premise is needed for this isomorphism. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace VasiuICM
variable (O A : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CommRing A] [Algebra O A]

theorem dvrFractionRing_isLocalizationAway (pi : O) (hpi : Irreducible pi) :
    IsLocalization.Away pi (FractionRing O) := by
  have hle : Submonoid.powers pi ≤ nonZeroDivisors O :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hpi.ne_zero
  have hdvd : ∀ n ∈ nonZeroDivisors O, ∃ m ∈ Submonoid.powers pi, n ∣ m := by
    intro n hn
    have hn0 : n ≠ 0 := nonZeroDivisors.ne_zero hn
    obtain ⟨k,u,rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hn0 hpi
    refine ⟨pi ^ k, ⟨k,rfl⟩, ⟨((u⁻¹ : Oˣ) : O), ?_⟩⟩
    rw [mul_comm ((u : O)) (pi ^ k), mul_assoc]
    simp
  exact (IsLocalization.iff_of_le_of_exists_dvd (M := Submonoid.powers pi)
    (S := FractionRing O) (nonZeroDivisors O) hle hdvd).2 inferInstance

def dvrGenericTensorAwayEquiv (pi : O) (hpi : Irreducible pi) :
    A ⊗[O] FractionRing O ≃ₐ[A] Localization.Away (algebraMap O A pi) := by
  letI := dvrFractionRing_isLocalizationAway O pi hpi
  exact IsLocalization.Away.tensorEquiv (R := O) (S := A) pi (FractionRing O)

def dvrGenericAffineAwayIso (pi : O) (hpi : Irreducible pi) :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap O A)))
      (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))) ≅
      Spec (CommRingCat.of (Localization.Away (algebraMap O A pi))) :=
  pullbackSpecIso O A (FractionRing O) ≪≫
    (Scheme.Spec.mapIso (dvrGenericTensorAwayEquiv O A pi hpi).toRingEquiv.toCommRingCatIso.op).symm

theorem dvrGenericAffineAwayIso_inv_fst (pi : O) (hpi : Irreducible pi) :
    (dvrGenericAffineAwayIso O A pi hpi).inv ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (algebraMap O A pi)))) := by
  simp only [dvrGenericAffineAwayIso, Iso.trans_inv, Iso.symm_inv, Category.assoc,
    pullbackSpecIso_inv_fst']
  change Spec.map (CommRingCat.ofHom (dvrGenericTensorAwayEquiv O A pi hpi).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[O] FractionRing O))) = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext a
  exact (dvrGenericTensorAwayEquiv O A pi hpi).commutes a

/-- The exact FractionRing O-structure on the Away presentation. -/
def dvrGenericAwayFieldMap (pi : O) (hpi : Irreducible pi) :
    FractionRing O →+* Localization.Away (algebraMap O A pi) :=
  (dvrGenericTensorAwayEquiv O A pi hpi).toRingHom.comp
    (Algebra.TensorProduct.includeRight : FractionRing O →ₐ[O]
      A ⊗[O] FractionRing O).toRingHom

theorem dvrGenericAffineAwayIso_inv_snd (pi : O) (hpi : Irreducible pi) :
    (dvrGenericAffineAwayIso O A pi hpi).inv ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (dvrGenericAwayFieldMap O A pi hpi)) := by
  simp only [dvrGenericAffineAwayIso, Iso.trans_inv, Iso.symm_inv, Category.assoc,
    pullbackSpecIso_inv_snd]
  change Spec.map (CommRingCat.ofHom (dvrGenericTensorAwayEquiv O A pi hpi).toRingHom) ≫
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : FractionRing O →ₐ[O]
        A ⊗[O] FractionRing O).toRingHom) = _
  rw [← Spec.map_comp]
  rfl

/-- A ring-map extension over the canonical Away chart is an extension of the
same actual generic-pullback morphism. No new generic comparison is assumed. -/
theorem dvrGenericAffine_extension_of_ringHom
    (pi : O) (hpi : Irreducible pi) (B : CommRingCat)
    (u : pullback (Spec.map (CommRingCat.ofHom (algebraMap O A)))
      (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))) ⟶ Spec B)
    (v : B →+* A)
    (hv : (algebraMap A (Localization.Away (algebraMap O A pi))).comp v =
      (Spec.preimage ((dvrGenericAffineAwayIso O A pi hpi).inv ≫ u)).hom) :
    pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap O A)))
        (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))) ≫
      Spec.map (CommRingCat.ofHom v) = u := by
  rw [← cancel_epi (dvrGenericAffineAwayIso O A pi hpi).inv]
  rw [← Category.assoc, dvrGenericAffineAwayIso_inv_fst, ← Spec.map_comp]
  have hcat : CommRingCat.ofHom v ≫
      CommRingCat.ofHom (algebraMap A (Localization.Away (algebraMap O A pi))) =
      Spec.preimage ((dvrGenericAffineAwayIso O A pi hpi).inv ≫ u) :=
    CommRingCat.hom_ext hv
  rw [hcat, Spec.map_preimage]

end VasiuICM
#print axioms VasiuICM.dvrFractionRing_isLocalizationAway
#print axioms VasiuICM.dvrGenericAffineAwayIso
#print axioms VasiuICM.dvrGenericAffineAwayIso_inv_fst
#print axioms VasiuICM.dvrGenericAffineAwayIso_inv_snd
#print axioms VasiuICM.dvrGenericAffine_extension_of_ringHom
