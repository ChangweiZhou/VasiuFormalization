import RequestProject.Reuse.NativeSourceAffinizationIso
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
theorem nativeSourceAffinization_hom_ext {D X Y : Scheme.{u}} [IsAffine Y]
    (e : X ≅ Spec Γ(D,⊤)) (r : D ⟶ X) (hr : r ≫ e.hom = D.toSpecΓ)
    {f g : X ⟶ Y} (h : r ≫ f = r ≫ g) : f = g := by
  apply (cancel_epi e.inv).mp
  apply nativeAffinization_hom_ext
  rw [← hr]
  simpa only [Category.assoc, Iso.hom_inv_id_assoc] using! h
end VasiuICM
#print axioms VasiuICM.nativeSourceAffinization_hom_ext
