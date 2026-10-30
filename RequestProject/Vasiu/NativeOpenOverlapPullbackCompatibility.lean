import RequestProject.Vasiu.NativeOpenOverlapSwap

/-! Convert actual overlap-restriction equality to the literal pullback
cocycle needed by Scheme.OpenCover.glueMorphisms. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
universe u
variable {X Y : Scheme.{u}} (U V : X.Opens)

theorem nativeOpenOverlap_pullback_compatibility
    (f : U.toScheme ⟶ Y) (g : V.toScheme ⟶ Y)
    (h : (U.ι ⁻¹ᵁ V).ι ≫ f =
      (nativeOpenOverlapSwap X U V).hom ≫ (V.ι ⁻¹ᵁ U).ι ≫ g) :
    pullback.fst U.ι V.ι ≫ f = pullback.snd U.ι V.ι ≫ g := by
  have hh := congrArg (fun k => (pullbackRestrictIsoRestrict U.ι V).hom ≫ k) h
  simpa only [nativeOpenOverlapSwap, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.hom_inv_id_assoc,
    pullbackRestrictIsoRestrict_hom_ι_assoc,
    pullbackSymmetry_hom_comp_fst_assoc] using hh

end VasiuICM
#print axioms VasiuICM.nativeOpenOverlap_pullback_compatibility
