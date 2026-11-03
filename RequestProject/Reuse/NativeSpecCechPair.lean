import RequestProject.Reuse.CechBoolPairKernel
import RequestProject.Reuse.NativeSpecSectionScalars
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM
variable (A : CommRingCat.{u}) {D : Scheme.{u}} (p : D ⟶ Spec A) (U V : D.Opens)

def nativeSpecPairDifferential :
    letI := nativeSpecSectionAlgebra A p U
    letI := nativeSpecSectionAlgebra A p V
    letI := nativeSpecSectionAlgebra A p (U ⊓ V)
    Γ(D,U) × Γ(D,V) →ₗ[A] Γ(D,U ⊓ V) := by
  letI := nativeSpecSectionAlgebra A p U
  letI := nativeSpecSectionAlgebra A p V
  letI := nativeSpecSectionAlgebra A p (U ⊓ V)
  exact (nativeSpecSectionRestriction A p inf_le_left).comp (LinearMap.fst _ _ _) -
    (nativeSpecSectionRestriction A p inf_le_right).comp (LinearMap.snd _ _ _)

/-- Native global sections with the literal Spec-base action, identified by genuine Cech gluing. -/
def nativeSpecGlobalPairEquiv (hcover : U ⊔ V = ⊤) :
    letI := nativeSpecSectionAlgebra A p ⊤
    letI := nativeSpecSectionAlgebra A p U
    letI := nativeSpecSectionAlgebra A p V
    letI := nativeSpecSectionAlgebra A p (U ⊓ V)
    Γ(D,⊤) ≃ₗ[A] LinearMap.ker (nativeSpecPairDifferential A p U V) := by
  letI := nativeSpecSectionAlgebra A p ⊤
  letI := nativeSpecSectionAlgebra A p U
  letI := nativeSpecSectionAlgebra A p V
  letI := nativeSpecSectionAlgebra A p (U ⊓ V)
  let e := ActualCech.globalSectionsPairEquiv p (SheafOfModules.unit D.ringCatSheaf) U V hcover
  exact {
    toFun := fun s => ⟨(e s).val, (e s).property⟩
    invFun := fun z => e.symm ⟨z.val,z.property⟩
    left_inv := fun s => e.symm_apply_apply s
    right_inv := fun z => by
      apply Subtype.ext
      exact congrArg Subtype.val (e.apply_symm_apply ⟨z.val,z.property⟩)
    map_add' := fun s t => by
      apply Subtype.ext
      exact congrArg Subtype.val (e.map_add s t)
    map_smul' := fun a s => by
      apply Subtype.ext
      exact congrArg Subtype.val (e.map_smul ((Scheme.ΓSpecIso A).inv a) s)
  }

theorem nativeSpecGlobalPairEquiv_fst (hcover : U ⊔ V = ⊤) (s : Γ(D,⊤)) :
    (nativeSpecGlobalPairEquiv A p U V hcover s).val.1 =
      (D.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom s := rfl

theorem nativeSpecGlobalPairEquiv_snd (hcover : U ⊔ V = ⊤) (s : Γ(D,⊤)) :
    (nativeSpecGlobalPairEquiv A p U V hcover s).val.2 =
      (D.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op).hom s := rfl
end VasiuICM
#print axioms VasiuICM.nativeSpecGlobalPairEquiv
#print axioms VasiuICM.nativeSpecGlobalPairEquiv_fst
#print axioms VasiuICM.nativeSpecGlobalPairEquiv_snd
