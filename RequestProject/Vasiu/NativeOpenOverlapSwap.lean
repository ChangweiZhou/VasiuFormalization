import Mathlib.AlgebraicGeometry.Restrict

/-! The canonical isomorphism between the two actual presentations of an
open overlap; its comparison to the original scheme is literal. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits
namespace VasiuICM
variable (X : Scheme.{u}) (U V : X.Opens)

def nativeOpenOverlapSwap :
    (U.ι ⁻¹ᵁ V).toScheme ≅ (V.ι ⁻¹ᵁ U).toScheme :=
  (pullbackRestrictIsoRestrict U.ι V).symm ≪≫
    pullbackSymmetry U.ι V.ι ≪≫ pullbackRestrictIsoRestrict V.ι U

@[reassoc] theorem nativeOpenOverlapSwap_over :
    (nativeOpenOverlapSwap X U V).hom ≫ (V.ι ⁻¹ᵁ U).ι ≫ V.ι =
      (U.ι ⁻¹ᵁ V).ι ≫ U.ι := by
  simp only [nativeOpenOverlapSwap, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, pullbackRestrictIsoRestrict_hom_ι_assoc,
    pullbackSymmetry_hom_comp_fst_assoc]
  rw [← pullback.condition, pullbackRestrictIsoRestrict_inv_fst_assoc]

theorem nativeOpenOverlapSwap_commutes (a : X ⟶ X)
    (k : (U.ι ⁻¹ᵁ V).toScheme ⟶ (U.ι ⁻¹ᵁ V).toScheme)
    (k' : (V.ι ⁻¹ᵁ U).toScheme ⟶ (V.ι ⁻¹ᵁ U).toScheme)
    (hk : k ≫ (U.ι ⁻¹ᵁ V).ι ≫ U.ι = (U.ι ⁻¹ᵁ V).ι ≫ U.ι ≫ a)
    (hk' : k' ≫ (V.ι ⁻¹ᵁ U).ι ≫ V.ι = (V.ι ⁻¹ᵁ U).ι ≫ V.ι ≫ a) :
    k ≫ (nativeOpenOverlapSwap X U V).hom =
      (nativeOpenOverlapSwap X U V).hom ≫ k' := by
  apply (cancel_mono ((V.ι ⁻¹ᵁ U).ι ≫ V.ι)).mp
  simp only [Category.assoc, nativeOpenOverlapSwap_over, hk',
    nativeOpenOverlapSwap_over_assoc, hk]

#print axioms nativeOpenOverlapSwap_over
#print axioms nativeOpenOverlapSwap_commutes
end VasiuICM
