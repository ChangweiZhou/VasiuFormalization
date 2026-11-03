import RequestProject.Reuse.NativeGlobalSpecMorphism
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable (A : CommRingCat.{u}) {X : Scheme.{u}} (e : A ≃+* Γ(X,⊤))
def nativeSourceAffinizationIso : Spec A ≅ Spec Γ(X,⊤) :=
  (Scheme.Spec.mapIso e.toCommRingCatIso.op).symm

theorem nativeSourceAffinizationIso_inv :
    (nativeSourceAffinizationIso A e).inv = Spec.map (CommRingCat.ofHom e.toRingHom) := rfl

theorem nativeSourceAffinizationIso_hom :
    (nativeSourceAffinizationIso A e).hom = Spec.map (CommRingCat.ofHom e.symm.toRingHom) := rfl

theorem nativeSourceAffinizationIso_restriction (f : X ⟶ Spec A)
    (he : e.toRingHom = nativeSpecSectionMap A f ⊤) :
    f ≫ (nativeSourceAffinizationIso A e).hom = X.toSpecΓ := by
  apply (cancel_mono (nativeSourceAffinizationIso A e).inv).mp
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id,
    nativeSourceAffinizationIso_inv, he]
  exact (nativeGlobalToSpec_over A f).symm
end VasiuICM
#print axioms VasiuICM.nativeSourceAffinizationIso
#print axioms VasiuICM.nativeSourceAffinizationIso_restriction
