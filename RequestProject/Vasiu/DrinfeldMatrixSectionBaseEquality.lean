import RequestProject.Vasiu.DrinfeldMatrixSectionArithmetic

/-! Matrix-column VALUES across an actual equality of base maps and actual
section values. No identification of unequal base maps is inferred. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of R))) {T : Scheme.{u}}
  {s t : T ⟶ Spec (CommRingCat.of R)} (h : s=t)
  (P Q : SchemeHomOver s G.hom) (P' Q' : SchemeHomOver t G.hom)
  (hP : P.val=P'.val) (hQ : Q.val=Q'.val)
  {n : ℕ} [NeZero n] (C : Matrix (Fin 2) (Fin 2) (ZMod n))

include h hP hQ in
theorem matrixFirst_val_of_base_eq :
    (G.matrixFirstSection s P Q C).val = (G.matrixFirstSection t P' Q' C).val := by
  subst t
  have hp : P=P' := Subtype.ext hP
  have hq : Q=Q' := Subtype.ext hQ
  subst P'
  subst Q'
  rfl

include h hP hQ in
theorem matrixSecond_val_of_base_eq :
    (G.matrixSecondSection s P Q C).val = (G.matrixSecondSection t P' Q' C).val := by
  subst t
  have hp : P=P' := Subtype.ext hP
  have hq : Q=Q' := Subtype.ext hQ
  subst P'
  subst Q'
  rfl

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.matrixFirst_val_of_base_eq
#print axioms VasiuICM.CommGroupSchemeOver.matrixSecond_val_of_base_eq
