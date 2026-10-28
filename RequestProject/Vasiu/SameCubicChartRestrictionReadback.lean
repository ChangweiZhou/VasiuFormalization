import RequestProject.Vasiu.GlobalHomogeneousCubicScheme
import RequestProject.Vasiu.FramedThreeSectionsLocalProjOverlap

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Restrict the SAME global cubic factor's actual chart map. Its native
projective readback is the normalized frame constructor on the smaller open,
not a separately chosen quotient factorization. -/
theorem sameCubicChart_restriction_framed_readback
    {S X : Scheme.{u}} (p : X ⟶ S) (M : X.Modules) (s : Fin 3 → Γ(M,⊤))
    (F : MvPolynomial (Fin 3) Γ(S,⊤)) (hF : F.IsHomogeneous 3)
    (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)))
    (g : X ⟶ HomogeneousCubicScheme F hF)
    (hg : g ≫ homogeneousCubicSchemeι F hF = φ)
    (j : Fin 3) (U2 D W : X.Opens) (hWU2 : W ≤ U2) (hWD : W ≤ D)
    (γ : U2.toScheme ⟶ Spec (.of (HomogeneousCubicChartRing F hF j)))
    (hγ : γ ≫ homogeneousCubicChartToScheme F hF j = U2.ι ≫ g)
    (ηD : Γ(M,D)) (hηD : IsFrameOn ηD D)
    (hjD : M.presheaf.map (homOfLE le_top).op (s j) = ηD)
    (hφD : D.ι ≫ φ = framedThreeSectionsLocalProj p M s D ηD hηD j hjD)
    (η : Γ(M,W)) (hη : IsFrameOn η W)
    (hj : M.presheaf.map (homOfLE le_top).op (s j) = η) :
    (X.homOfLE hWU2 ≫ γ) ≫ homogeneousCubicChartToBasicOpen F hF j ≫
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)) (MvPolynomial.X j)).ι =
      framedThreeSectionsLocalProj p M s W η hη j hj := by
  have hfac : (X.homOfLE hWU2 ≫ γ) ≫ homogeneousCubicChartToBasicOpen F hF j ≫
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)) (MvPolynomial.X j)).ι =
      W.ι ≫ φ := by
    rw [← homogeneousCubicChartToScheme_fac]
    rw [← Category.assoc,Category.assoc (X.homOfLE hWU2) γ,hγ]
    simp only [Category.assoc,hg]
    rw [← Category.assoc,Scheme.homOfLE_ι]
  rw [hfac]
  calc
    W.ι ≫ φ = X.homOfLE hWD ≫ (D.ι ≫ φ) := by simp
    _ = X.homOfLE hWD ≫ framedThreeSectionsLocalProj p M s D ηD hηD j hjD := by rw [hφD]
    _ = framedThreeSectionsLocalProj p M s W (M.presheaf.map (homOfLE hWD).op ηD)
        ((hηD.map (homOfLE hWD)).mono hWD) j
        (normalized_section_restrict_frame M s hWD ηD j hjD) :=
      framedThreeSectionsLocalProj_restrict p M s hWD ηD hηD j hjD
    _ = framedThreeSectionsLocalProj p M s W η hη j hj :=
      framedThreeSectionsLocalProj_frame_independent p M s W _ η _ hη j j _ hj

end VasiuICM
#print axioms VasiuICM.sameCubicChart_restriction_framed_readback
