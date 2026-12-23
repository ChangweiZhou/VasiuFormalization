import RequestProject.Vasiu.OriginalNoetherianPointedAbelianSchemeModel
import RequestProject.Vasiu.AffineNeighborhoodOverModelOpen
import RequestProject.Vasiu.PointedModelNeighborhoodComparison
import RequestProject.Vasiu.PointedCubicModelCarrierTransport

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! CONDITIONAL assembly only: the remaining affine cubic scalar-base-change
producer is an explicit premise. All original-model descent, neighborhoods,
carrier comparisons, and identity preservation are produced here. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore

theorem exists_original_affine_local_pointed_cubic_of_scalar_baseChange
    (hBC : ∀ {S T : Scheme.{u}} [IsAffine S] [IsAffine T]
      (C : AbelianSchemeCore S) (g : T ⟶ S),
      HasPointedHomogeneousFilteredCubicModel C →
      HasPointedHomogeneousFilteredCubicModel (C.baseChange g))
    {R : Type u} [CommRing R]
    (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]
    (t : Spec (.of R)) :
    ∃ W : (Spec (.of R)).affineOpens, t ∈ W.1 ∧
      letI : IsAffine W.1.toScheme := W.2
      HasPointedHomogeneousFilteredCubicModel (A.baseChange W.1.ι) := by
  obtain ⟨B,alg,hnoeth,A0,hsm,e,he,hpoint⟩ :=
    A.exists_noetherian_pointed_abelianScheme_relativeOne_model
  letI := alg
  letI := hnoeth
  letI := hsm
  let q := Spec.map (CommRingCat.ofHom (algebraMap B R))
  have hover : e.hom ≫ A.hom = (A0.baseChange q).hom := by
    rw [← he]
    simp only [← Category.assoc,Iso.hom_inv_id,Category.id_comp]
    rfl
  have hlift : (A0.baseChange q).one =
      pullback.lift (q ≫ A0.one) (𝟙 _)
        (by simp [Category.assoc,A0.one_hom] <;> exact Category.comp_id _) := by
    apply pullback.hom_ext <;>
      simp only [baseChange_one_comp_fst,baseChange_one_comp_snd,
        pullback.lift_fst,pullback.lift_snd]
  have hpoint' : (A0.baseChange q).one ≫ e.hom = A.one := by
    rw [hlift]
    exact hpoint
  obtain ⟨U,htU,hmodel⟩ := A0.exists_localized_pointed_cubic_model_payload (q t)
  obtain ⟨W,htW,k,hk⟩ := exists_affine_neighborhood_over_model_open q t U.1 htU
  letI : IsAffine U.1.toScheme := U.2
  letI : IsAffine W.1.toScheme := W.2
  have hlocal := hBC (A0.baseChange U.1.ι) k hmodel
  obtain ⟨E,hE,hEpoint⟩ := exists_pointed_model_neighborhood_comparison A0 A q e
    hover hpoint' U.1.ι W.1.ι k hk
  refine ⟨W,htW,?_⟩
  apply (A.baseChange W.1.ι).pointedCubicModel_of_pointed_carrier_iso
    ((A0.baseChange U.1.ι).baseChange k) E.symm ?_ ?_ hlocal
  · change E.inv ≫ ((A0.baseChange U.1.ι).baseChange k).hom = _
    rw [← hE]
    simp only [← Category.assoc,Iso.inv_hom_id,Category.id_comp]
  · change (A.baseChange W.1.ι).one ≫ E.inv = _
    rw [← hEpoint]
    simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id]

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_original_affine_local_pointed_cubic_of_scalar_baseChange
