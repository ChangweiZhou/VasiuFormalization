import RequestProject.Vasiu.TensorCoefficientPushoutSquare

/-! Coefficient extension preserves an actual ring pushout by three literal
pasted squares. The input is the original pushout, not the desired new one. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits TensorProduct
namespace VasiuICM
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
variable {A B C T : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing T]
  [Algebra R A] [Algebra R B] [Algebra R C] [Algebra R T]

theorem tensorCoefficientRingMap_preserves_pushout
    (f : A →ₐ[R] B) (g : A →ₐ[R] C) (l : B →ₐ[R] T) (r : C →ₐ[R] T)
    (H : IsPushout (CommRingCat.ofHom f.toRingHom) (CommRingCat.ofHom g.toRingHom)
      (CommRingCat.ofHom l.toRingHom) (CommRingCat.ofHom r.toRingHom)) :
    IsPushout (tensorCoefficientRingMap R S f) (tensorCoefficientRingMap R S g)
      (tensorCoefficientRingMap R S l) (tensorCoefficientRingMap R S r) := by
  have hw : l.comp f = r.comp g := by
    apply AlgHom.ext
    intro a
    exact congrArg (fun k : CommRingCat.of A ⟶ CommRingCat.of T => k.hom a) H.w
  have hnew : tensorCoefficientRingMap R S f ≫ tensorCoefficientRingMap R S l =
      tensorCoefficientRingMap R S g ≫ tensorCoefficientRingMap R S r := by
    rw [← tensorCoefficientRingMap_comp, ← tensorCoefficientRingMap_comp, hw]
  have houter := H.paste_horiz (tensorCoefficientRingMap_isPushout R S l).flip
  rw [tensorCoefficientRingMap_naturality R S f,
    tensorCoefficientRingMap_naturality R S r] at houter
  exact houter.of_left hnew (tensorCoefficientRingMap_isPushout R S g).flip

end VasiuICM
#print axioms VasiuICM.tensorCoefficientRingMap_preserves_pushout
