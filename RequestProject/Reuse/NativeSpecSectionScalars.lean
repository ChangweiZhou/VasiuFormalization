import RequestProject.Vasiu.ActualCechH0Kernel
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM

def nativeSpecSectionMap (A : CommRingCat.{u}) {D : Scheme.{u}}
    (p : D ⟶ Spec A) (V : D.Opens) : A →+* Γ(D,V) :=
  (p.appLE ⊤ V (by simp)).hom.comp (Scheme.ΓSpecIso A).inv.hom

def nativeSpecSectionAlgebra (A : CommRingCat.{u}) {D : Scheme.{u}}
    (p : D ⟶ Spec A) (V : D.Opens) : Algebra A Γ(D,V) :=
  (nativeSpecSectionMap A p V).toAlgebra

theorem nativeSpecSectionMap_restrict (A : CommRingCat.{u}) {D : Scheme.{u}}
    (p : D ⟶ Spec A) {V W : D.Opens} (h : W ≤ V) (a : A) :
    (D.presheaf.map (homOfLE h).op).hom (nativeSpecSectionMap A p V a) =
      nativeSpecSectionMap A p W a := by
  exact ConcreteCategory.congr_hom (p.appLE_map (by simp) (homOfLE h).op)
    ((Scheme.ΓSpecIso A).inv a)

/-- Literal native restriction, with the original Spec-base scalar action. -/
def nativeSpecSectionRestriction (A : CommRingCat.{u}) {D : Scheme.{u}}
    (p : D ⟶ Spec A) {V W : D.Opens} (h : W ≤ V) :
    letI := nativeSpecSectionAlgebra A p V
    letI := nativeSpecSectionAlgebra A p W
    Γ(D,V) →ₗ[A] Γ(D,W) := by
  letI := nativeSpecSectionAlgebra A p V
  letI := nativeSpecSectionAlgebra A p W
  exact {
    toFun := (D.presheaf.map (homOfLE h).op).hom
    map_add' := map_add _
    map_smul' := by
      intro a s
      change (D.presheaf.map (homOfLE h).op).hom (nativeSpecSectionMap A p V a * s) =
        nativeSpecSectionMap A p W a * (D.presheaf.map (homOfLE h).op).hom s
      rw [map_mul, nativeSpecSectionMap_restrict]
  }

/-- Unit module sections are the native coordinate sections, with the same base scalar formula. -/
theorem nativeSpecUnitSection_smul (A : CommRingCat.{u}) {D : Scheme.{u}}
    (p : D ⟶ Spec A) (V : D.Opens) (a : A)
    (s : Γ(D,V)) :
    @SMul.smul Γ(Spec A,⊤)
      (ActualCech.baseSections p (SheafOfModules.unit D.ringCatSheaf) V)
      inferInstance ((Scheme.ΓSpecIso A).inv a) s = nativeSpecSectionMap A p V a * s := rfl

theorem nativeSpecSectionMap_preimage (A : CommRingCat.{u}) {D : Scheme.{u}}
    (p : D ⟶ Spec A) (V : (Spec A).Opens) (a : A) :
    nativeSpecSectionMap A p (p ⁻¹ᵁ V) a =
      p.app V (((Scheme.ΓSpecIso A).inv ≫
        (Spec A).presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op).hom a) := by
  have h := ConcreteCategory.congr_hom
    (p.map_appLE (show p ⁻¹ᵁ V ≤ p ⁻¹ᵁ V from le_rfl)
      (homOfLE (show V ≤ ⊤ from le_top)).op)
    ((Scheme.ΓSpecIso A).inv a)
  simpa only [Scheme.Hom.appLE_eq_app] using! h.symm
end VasiuICM
#print axioms VasiuICM.nativeSpecSectionMap_restrict
#print axioms VasiuICM.nativeSpecSectionRestriction
#print axioms VasiuICM.nativeSpecUnitSection_smul

#print axioms VasiuICM.nativeSpecSectionMap_preimage
