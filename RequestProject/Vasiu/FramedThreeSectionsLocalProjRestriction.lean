import RequestProject.Vasiu.ProjGlobalSectionsNaturality
import RequestProject.Vasiu.FramedProjectiveCoordinateRestriction

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Naturality with the coefficient ring homomorphism and all coordinates
explicit. The normalized index can be the same on both source schemes. -/
theorem threeCoordinatesToProj_naturality
    {R : Type u} [CommRing R] {X Y : Scheme.{u}} (h : Y ⟶ X)
    (ρ : R →+* Γ(X,⊤)) (ρ' : R →+* Γ(Y,⊤))
    (a : Fin 3 → Γ(X,⊤)) (b : Fin 3 → Γ(Y,⊤))
    (j : Fin 3) (ha : a j = 1) (hb : b j = 1)
    (hρ : h.appTop.hom.comp ρ = ρ')
    (hab : ∀ i, h.appTop (a i) = b i) :
    h ≫ threeCoordinatesToProj X ρ a j ha = threeCoordinatesToProj Y ρ' b j hb := by
  have he : h.appTop.hom.comp (MvPolynomial.eval₂Hom ρ a) =
      MvPolynomial.eval₂Hom ρ' b := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simpa only [RingHom.comp_apply,MvPolynomial.eval₂Hom_C] using!
        RingHom.congr_fun hρ r
    · intro i
      simpa only [RingHom.comp_apply,MvPolynomial.eval₂Hom_X'] using! hab i
  have hn := Proj.fromOfGlobalSections_naturality
    (MvPolynomial.homogeneousSubmodule (Fin 3) R) h (MvPolynomial.eval₂Hom ρ a)
    (threeCoordinates_map_irrelevant_eq_top ρ a j ha)
    (Proj.map_irrelevant_comp_appTop_eq_top
      (MvPolynomial.homogeneousSubmodule (Fin 3) R) h (MvPolynomial.eval₂Hom ρ a)
      (threeCoordinates_map_irrelevant_eq_top ρ a j ha))
  simpa only [he] using! hn

/-- A normalized section remains the chosen frame after actual restriction. -/
theorem normalized_section_restrict_frame
    {X : Scheme.{u}} (M : X.Modules) (s : Fin 3 → Γ(M,⊤))
    {U W : X.Opens} (h : W ≤ U) (η : Γ(M,U))
    (j : Fin 3) (hj : M.presheaf.map (homOfLE le_top).op (s j) = η) :
    M.presheaf.map (homOfLE le_top).op (s j) =
      M.presheaf.map (homOfLE h).op η := by
  rw [← hj]
  exact (ModuleLocalGlue.res_comp M h le_top (s j)).symm

/-- Restricting the actual framed projective map agrees with constructing
from the same sections in the genuinely restricted frame. -/
theorem framedThreeSectionsLocalProj_restrict
    {S X : Scheme.{u}} (p : X ⟶ S) (M : X.Modules) (s : Fin 3 → Γ(M,⊤))
    {U W : X.Opens} (h : W ≤ U) (η : Γ(M,U)) (hη : IsFrameOn η U)
    (j : Fin 3) (hj : M.presheaf.map (homOfLE le_top).op (s j) = η) :
    X.homOfLE h ≫ framedThreeSectionsLocalProj p M s U η hη j hj =
      framedThreeSectionsLocalProj p M s W (M.presheaf.map (homOfLE h).op η)
        ((hη.map (homOfLE h)).mono h) j
        (normalized_section_restrict_frame M s h η j hj) := by
  refine threeCoordinatesToProj_naturality (X.homOfLE h) _ _ _ _ j
    (framedThreeSectionCoordinates_normalized M s U η hη j hj)
    (framedThreeSectionCoordinates_normalized M s W _ _ j
      (normalized_section_restrict_frame M s h η j hj)) ?_ ?_
  · have he : X.homOfLE h ≫ (U.ι ≫ p) = W.ι ≫ p := by simp
    have hh := congrArg (fun k => k.appTop) he
    exact congrArg (fun k => k.hom) hh
  · exact framedThreeSectionCoordinates_restrict M s h η hη

end VasiuICM
#print axioms VasiuICM.threeCoordinatesToProj_naturality
#print axioms VasiuICM.framedThreeSectionsLocalProj_restrict
