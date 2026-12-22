import RequestProject.Vasiu.FramedProjectiveCoordinateRestriction

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules

/-- Evaluation of an actual polynomial in framed global sections commutes
with the genuine open-inclusion appTop map and its structural coefficients. -/
theorem framedThreeSectionCoordinates_polynomial_restrict
    {S X : Scheme.{u}} (p : X ⟶ S) (M : X.Modules) (s : Fin 3 → Γ(M,⊤))
    {U W : X.Opens} (h : W ≤ U) (η : Γ(M,U)) (hη : IsFrameOn η U)
    (F : MvPolynomial (Fin 3) Γ(S,⊤)) :
    (X.homOfLE h).appTop
      (MvPolynomial.eval₂Hom (U.ι ≫ p).appTop.hom
        (framedThreeSectionCoordinates M s U η hη) F) =
      MvPolynomial.eval₂Hom (W.ι ≫ p).appTop.hom
        (framedThreeSectionCoordinates M s W (M.presheaf.map (homOfLE h).op η)
          ((hη.map (homOfLE h)).mono h)) F := by
  have hρ : (X.homOfLE h).appTop.hom.comp (U.ι ≫ p).appTop.hom =
      (W.ι ≫ p).appTop.hom := by
    have he : X.homOfLE h ≫ (U.ι ≫ p) = W.ι ≫ p := by simp
    exact congrArg (fun k => k.appTop.hom) he
  have he : (X.homOfLE h).appTop.hom.comp
      (MvPolynomial.eval₂Hom (U.ι ≫ p).appTop.hom
        (framedThreeSectionCoordinates M s U η hη)) =
      MvPolynomial.eval₂Hom (W.ι ≫ p).appTop.hom
        (framedThreeSectionCoordinates M s W (M.presheaf.map (homOfLE h).op η)
          ((hη.map (homOfLE h)).mono h)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simpa only [RingHom.comp_apply,MvPolynomial.eval₂Hom_C] using! RingHom.congr_fun hρ r
    · intro i
      simpa only [RingHom.comp_apply,MvPolynomial.eval₂Hom_X'] using!
        framedThreeSectionCoordinates_restrict M s h η hη i
  exact RingHom.congr_fun he F

end VasiuICM
#print axioms VasiuICM.framedThreeSectionCoordinates_polynomial_restrict
