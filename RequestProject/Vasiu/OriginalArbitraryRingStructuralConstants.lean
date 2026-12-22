import RequestProject.Vasiu.OriginalNoetherianPointedAbelianSchemeModel
import RequestProject.Vasiu.AbelianSchemeNoetherianUniversalBaseConstants

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Literal structural global functions over an arbitrary original base ring.
The noetherian model and its carrier comparison are produced, and the accepted
universal constants theorem allows an arbitrary, possibly nonflat and
nonreduced, coefficient extension. No rigidity theorem is asserted here. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore

theorem appTop_bijective_of_arbitrary_ring
    {R : Type u} [CommRing R]
    (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom] :
    Function.Bijective A.hom.appTop := by
  obtain ⟨B,hBR,hBN,A0,hsm,e,he,hpoint⟩ :=
    A.exists_noetherian_pointed_abelianScheme_relativeOne_model
  letI := hBR
  letI := hBN
  letI := hsm
  let q := Spec.map (CommRingCat.ofHom (algebraMap B R))
  letI : IsNoetherianRing Γ(Spec B,⊤) :=
    isNoetherianRing_of_ringEquiv B (Scheme.ΓSpecIso B).symm.commRingCatIsoToRingEquiv
  have hC : Function.Bijective (A0.baseChange q).hom.appTop :=
    A0.baseChange_appTop_bijective_of_noetherian_affine_source q
  letI : IsIso (A0.baseChange q).hom.appTop :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hC
  have hmap : A.hom.appTop = (A0.baseChange q).hom.appTop ≫ e.inv.appTop := by
    rw [← Scheme.Hom.comp_appTop]
    exact congrArg Scheme.Hom.appTop he.symm
  letI : IsIso A.hom.appTop := by
    rw [hmap]
    infer_instance
  exact ConcreteCategory.bijective_of_isIso A.hom.appTop

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.appTop_bijective_of_arbitrary_ring
