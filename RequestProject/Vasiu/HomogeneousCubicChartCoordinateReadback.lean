import RequestProject.Vasiu.NativeProjCubicChartFactorization
import RequestProject.Vasiu.HomogeneousCubicChartClosedImmersion
import RequestProject.Vasiu.FramedThreeSectionsLocalProj

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The LITERAL quotient class Xi/Xj, in the actual cubic chart ring. -/
def homogeneousCubicChartCoordinate {R : Type u} [CommRing R]
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (j i : Fin 3) :
    HomogeneousCubicChartRing F hF j :=
  Ideal.Quotient.mk (homogeneousCubicChartIdeal F hF j)
    (Away.mk (MvPolynomial.homogeneousSubmodule (Fin 3) R)
      (MvPolynomial.isHomogeneous_X R j) 1 (MvPolynomial.X i)
      (by simpa only [smul_eq_mul,mul_one] using! MvPolynomial.isHomogeneous_X R i))

/-- Exact native global-section scalar transport for the explicit quotient
chart map, with ΓSpec kept separate from its coefficient ring. -/
theorem homogeneousCoordinatesToCubicChart_appTop
    {R : Type u} [CommRing R] (X : Scheme.{u})
    (ρ : R →+* Γ(X,⊤)) (a : Fin 3 → Γ(X,⊤)) (j : Fin 3) (ha : IsUnit (a j))
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3)
    (hz : MvPolynomial.eval₂Hom ρ a F = 0) :
    (Scheme.ΓSpecIso (.of (HomogeneousCubicChartRing F hF j))).inv ≫
      (homogeneousCoordinatesToCubicChart X ρ a j ha F hF hz).appTop =
    CommRingCat.ofHom (Ideal.Quotient.lift (homogeneousCubicChartIdeal F hF j)
      (homogeneousCoordinateAwayEvaluation ρ a j ha)
      (homogeneousCubicChartIdeal_le_evaluation_ker ρ a j ha F hF hz)) := by
  unfold homogeneousCoordinatesToCubicChart
  rw [Scheme.Hom.comp_appTop,← Category.assoc,← Scheme.ΓSpecIso_inv_naturality,
    Category.assoc,Scheme.toSpecΓ_appTop,Iso.inv_hom_id,Category.comp_id]

/-- Normalized coordinates are read back on the actual quotient class. -/
theorem homogeneousCoordinatesToCubicChart_app_coordinate
    {R : Type u} [CommRing R] (X : Scheme.{u})
    (ρ : R →+* Γ(X,⊤)) (a : Fin 3 → Γ(X,⊤)) (j : Fin 3)
    (ha : IsUnit (a j)) (hj : a j = 1)
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3)
    (hz : MvPolynomial.eval₂Hom ρ a F = 0) (i : Fin 3) :
    (homogeneousCoordinatesToCubicChart X ρ a j ha F hF hz).appTop
      ((Scheme.ΓSpecIso (.of (HomogeneousCubicChartRing F hF j))).inv
        (homogeneousCubicChartCoordinate F hF j i)) = a i := by
  have hh := ConcreteCategory.congr_hom
    (homogeneousCoordinatesToCubicChart_appTop X ρ a j ha F hF hz)
    (homogeneousCubicChartCoordinate F hF j i)
  change _ = Ideal.Quotient.lift _ _ _ (homogeneousCubicChartCoordinate F hF j i) at hh
  refine hh.trans ?_
  change homogeneousCoordinateAwayEvaluation ρ a j ha
    (Away.mk (MvPolynomial.homogeneousSubmodule (Fin 3) R)
      (MvPolynomial.isHomogeneous_X R j) 1 (MvPolynomial.X i) _) = a i
  have hs := homogeneousCoordinateAwayEvaluation_mk_spec ρ a j ha 1
    (MvPolynomial.X i)
    (by simpa only [smul_eq_mul,mul_one] using! MvPolynomial.isHomogeneous_X R i)
  simpa only [hj,one_pow,one_mul,MvPolynomial.eval₂Hom_X'] using! hs

/-- ANY factorization of the SAME actual native projective map has the
same quotient-generator readback, by monicity of the actual chart inclusion.
This does not identify unrelated chosen ring isomorphisms. -/
theorem cubicChart_factor_app_coordinate
    {R : Type u} [CommRing R] (X : Scheme.{u})
    (ρ : R →+* Γ(X,⊤)) (a : Fin 3 → Γ(X,⊤)) (j : Fin 3) (hj : a j = 1)
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3)
    (hz : MvPolynomial.eval₂Hom ρ a F = 0)
    (ψ : X ⟶ Spec (.of (HomogeneousCubicChartRing F hF j)))
    (hψ : ψ ≫ homogeneousCubicChartToBasicOpen F hF j ≫
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X j)).ι =
      threeCoordinatesToProj X ρ a j hj) (i : Fin 3) :
    ψ.appTop ((Scheme.ΓSpecIso (.of (HomogeneousCubicChartRing F hF j))).inv
      (homogeneousCubicChartCoordinate F hF j i)) = a i := by
  have ha : IsUnit (a j) := by rw [hj]; exact isUnit_one
  let ψ0 := homogeneousCoordinatesToCubicChart X ρ a j ha F hF hz
  have hψ0 : ψ0 ≫ homogeneousCubicChartToBasicOpen F hF j ≫
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X j)).ι =
      threeCoordinatesToProj X ρ a j hj := by
    rw [← Category.assoc,homogeneousCoordinatesToCubicChart_fac]
    exact (fromOfGlobalSections_eq_homogeneousCoordinatesToProjViaChart X ρ a j ha
      (threeCoordinates_map_irrelevant_eq_top ρ a j hj)).symm
  have he : ψ = ψ0 := (cancel_mono
    (homogeneousCubicChartToBasicOpen F hF j ≫
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X j)).ι)).mp
        (hψ.trans hψ0.symm)
  rw [he]
  exact homogeneousCoordinatesToCubicChart_app_coordinate X ρ a j ha hj F hF hz i

/-- Actual frame-coordinate readback for any literal cubic-chart factor. -/
theorem framedCubicChart_factor_app_coordinate
    {S X : Scheme.{u}} (p : X ⟶ S) (M : X.Modules) (s : Fin 3 → Γ(M,⊤))
    (W : X.Opens) (η : Γ(M,W)) (hη : Scheme.Modules.IsFrameOn η W)
    (j : Fin 3) (hj : M.presheaf.map (homOfLE le_top).op (s j) = η)
    (F : MvPolynomial (Fin 3) Γ(S,⊤)) (hF : F.IsHomogeneous 3)
    (hz : MvPolynomial.eval₂Hom (W.ι ≫ p).appTop.hom
      (framedThreeSectionCoordinates M s W η hη) F = 0)
    (ψ : W.toScheme ⟶ Spec (.of (HomogeneousCubicChartRing F hF j)))
    (hψ : ψ ≫ homogeneousCubicChartToBasicOpen F hF j ≫
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)) (MvPolynomial.X j)).ι =
      framedThreeSectionsLocalProj p M s W η hη j hj) (i : Fin 3) :
    (openRestrictionCoefficientIso W).hom
      (ψ.appTop ((Scheme.ΓSpecIso (.of (HomogeneousCubicChartRing F hF j))).inv
        (homogeneousCubicChartCoordinate F hF j i))) =
      (Scheme.Modules.frameSelfEquiv η hη).symm
        (M.presheaf.map (homOfLE le_top).op (s i)) := by
  have hh := cubicChart_factor_app_coordinate W.toScheme (W.ι ≫ p).appTop.hom
    (framedThreeSectionCoordinates M s W η hη) j
    (framedThreeSectionCoordinates_normalized M s W η hη j hj) F hF hz ψ hψ i
  rw [hh]
  exact Iso.inv_hom_id_apply (openRestrictionCoefficientIso W) _

end VasiuICM
#print axioms VasiuICM.cubicChart_factor_app_coordinate
#print axioms VasiuICM.framedCubicChart_factor_app_coordinate
