import RequestProject.Vasiu.IdentityChartAugmentation
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-! # An original identity chart restricts to every affine base subopen -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM.IdentityChart

variable {X S : Scheme.{u}} [IsAffine S]

theorem isAffineOpen_inf_preimage (p : X ⟶ S)
    (U : X.affineOpens) (W : S.affineOpens) :
    IsAffineOpen (U.1 ⊓ p ⁻¹ᵁ W.1) := by
  letI : IsAffine U.1 := U.2
  have h := (W.2.preimage (U.1.ι ≫ p)).image_of_isOpenImmersion U.1.ι
  simpa only [Scheme.Hom.comp_preimage, Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι] using h

theorem exists_affine_identity_refinement
    (p : X ⟶ S) (e : S ⟶ X) (he : e ≫ p = 𝟙 S)
    (U : X.affineOpens) (V W : S.affineOpens)
    (hpre : e ⁻¹ᵁ U.1 = V.1) (hWV : W.1 ≤ V.1) :
    ∃ U' : X.affineOpens, U'.1 = U.1 ⊓ p ⁻¹ᵁ W.1 ∧
      U'.1 ≤ U.1 ∧ U'.1 ≤ p ⁻¹ᵁ W.1 ∧ e ⁻¹ᵁ U'.1 = W.1 := by
  let U' : X.affineOpens := ⟨U.1 ⊓ p ⁻¹ᵁ W.1, isAffineOpen_inf_preimage p U W⟩
  refine ⟨U', rfl, inf_le_left, inf_le_right, ?_⟩
  change e ⁻¹ᵁ (U.1 ⊓ p ⁻¹ᵁ W.1) = W.1
  rw [Scheme.Hom.preimage_inf, hpre, ← Scheme.Hom.comp_preimage, he,
    Scheme.Hom.id_preimage, inf_eq_right.mpr hWV]

end VasiuICM.IdentityChart

#print axioms VasiuICM.IdentityChart.isAffineOpen_inf_preimage
#print axioms VasiuICM.IdentityChart.exists_affine_identity_refinement
