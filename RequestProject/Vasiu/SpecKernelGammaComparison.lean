import RequestProject.Vasiu.AbelianIdentityCartierChart
import Mathlib.AlgebraicGeometry.Stalk

/-! Source-only candidate: the native ΓSpecIso square identifies the scheme
kernel with the literal ring-homomorphism kernel. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM

theorem spec_appTop_kernel_comparison {R S : CommRingCat.{u}} (f : R ⟶ S) :
    RingHom.ker (Spec.map f).appTop.hom =
      (RingHom.ker f.hom).comap (Scheme.ΓSpecIso R).hom.hom := by
  have h := Scheme.ΓSpecIso_naturality f
  calc
    RingHom.ker (Spec.map f).appTop.hom =
        RingHom.ker (((Scheme.ΓSpecIso S).hom.hom).comp
          (Spec.map f).appTop.hom) :=
      (RingHom.ker_comp_of_injective _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso S).hom).1).symm
    _ = RingHom.ker (f.hom.comp (Scheme.ΓSpecIso R).hom.hom) := by
      rw [← CommRingCat.hom_comp, h, CommRingCat.hom_comp]
    _ = _ := (RingHom.comap_ker _ _).symm


/-- Top affine component of the geometric kernel, with the literal ring map. -/
theorem spec_ker_top_comparison {R S : CommRingCat.{u}} (f : R ⟶ S) :
    (Spec.map f).ker.ideal ⟨⊤, isAffineOpen_top (Spec R)⟩ =
      (RingHom.ker f.hom).comap (Scheme.ΓSpecIso R).hom.hom := by
  rw [Scheme.ker_of_isAffine]
  simpa [Scheme.IdealSheafData.ofIdealTop_ideal] using!
    spec_appTop_kernel_comparison f

/-- In the native stalk the image of the geometric kernel is exactly the
image of the literal algebraic kernel through ΓSpecIso.inv followed by germ. -/
theorem spec_ker_top_stalk_image {R S : CommRingCat.{u}} (f : R ⟶ S)
    (x : Spec R) :
    (RingHom.ker f.hom).map
      ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.germ ⊤ x (by trivial)).hom =
    ((Spec.map f).ker.ideal ⟨⊤, isAffineOpen_top (Spec R)⟩).map
      ((Spec R).presheaf.germ ⊤ x (by trivial)).hom := by
  have h : ((Spec.map f).ker.ideal ⟨⊤, isAffineOpen_top (Spec R)⟩).map
      (Scheme.ΓSpecIso R).hom.hom = RingHom.ker f.hom := by
    rw [spec_ker_top_comparison]
    exact Ideal.map_comap_of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).hom).2 _
  rw [← h, Ideal.map_map, ← CommRingCat.hom_comp, Iso.hom_inv_id_assoc]

end VasiuICM

#print axioms VasiuICM.spec_appTop_kernel_comparison

#print axioms VasiuICM.spec_ker_top_stalk_image
