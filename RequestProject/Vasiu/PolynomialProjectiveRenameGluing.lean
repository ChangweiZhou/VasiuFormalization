import RequestProject.Vasiu.PolynomialProjectiveRenameInverseChart
import Mathlib.AlgebraicGeometry.Gluing

/-! Actual forward and reverse polynomial projective rename morphisms,
glued from the original affine charts and their proved overlap squares. -/
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ τ : Type v} (R : Type u) [CommRing R]

def polynomialProjectiveCoordinateOpenCover (σ : Type v) :
    (Proj (MvPolynomial.homogeneousSubmodule σ R)).OpenCover :=
  (polynomialProjectiveCoordinateAffineCover σ R).openCover

def polynomialProjectiveRenamedOpenCover (e : σ ≃ τ) :
    (Proj (MvPolynomial.homogeneousSubmodule τ R)).OpenCover :=
  (polynomialProjectiveCoordinateOpenCover R τ).reindex e

theorem polynomialProjectiveRenameChart_compatible (e : σ ≃ τ) (i j : σ) :
    pullback.fst ((polynomialProjectiveCoordinateOpenCover R σ).f i)
      ((polynomialProjectiveCoordinateOpenCover R σ).f j) ≫
        polynomialProjectiveRenameChart R e i =
    pullback.snd _ _ ≫ polynomialProjectiveRenameChart R e j := by
  let E := Proj.pullbackAwayιIso (MvPolynomial.homogeneousSubmodule σ R)
    (MvPolynomial.isHomogeneous_X R i) one_pos
    (MvPolynomial.isHomogeneous_X R j) one_pos rfl
  rw [← cancel_epi E.inv]
  simp only [← Category.assoc]
  change (E.inv ≫ pullback.fst _ _) ≫ _ = (E.inv ≫ pullback.snd _ _) ≫ _
  rw [show E.inv ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (polynomialCoordinateOverlapLeft (R := R) i j)) from
        Proj.pullbackAwayιIso_inv_fst _ _ _ _ _ _,
    show E.inv ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (polynomialCoordinateOverlapRight (R := R) i j)) from
        Proj.pullbackAwayιIso_inv_snd _ _ _ _ _ _]
  exact polynomialProjectiveRenameChart_overlap R e i j

theorem polynomialProjectiveRenameInverseChart_compatible (e : σ ≃ τ) (i j : σ) :
    pullback.fst ((polynomialProjectiveRenamedOpenCover R e).f i)
      ((polynomialProjectiveRenamedOpenCover R e).f j) ≫
        polynomialProjectiveRenameInverseChart R e i =
    pullback.snd _ _ ≫ polynomialProjectiveRenameInverseChart R e j := by
  let E := Proj.pullbackAwayιIso (MvPolynomial.homogeneousSubmodule τ R)
    (MvPolynomial.isHomogeneous_X R (e i)) one_pos
    (MvPolynomial.isHomogeneous_X R (e j)) one_pos rfl
  rw [← cancel_epi E.inv]
  simp only [← Category.assoc]
  change (E.inv ≫ pullback.fst _ _) ≫ _ = (E.inv ≫ pullback.snd _ _) ≫ _
  rw [show E.inv ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (polynomialCoordinateOverlapLeft (R := R) (e i) (e j))) from
        Proj.pullbackAwayιIso_inv_fst _ _ _ _ _ _,
    show E.inv ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (polynomialCoordinateOverlapRight (R := R) (e i) (e j))) from
        Proj.pullbackAwayιIso_inv_snd _ _ _ _ _ _]
  exact polynomialProjectiveRenameInverseChart_overlap R e i j

def polynomialProjectiveRename (e : σ ≃ τ) :
    Proj (MvPolynomial.homogeneousSubmodule σ R) ⟶
      Proj (MvPolynomial.homogeneousSubmodule τ R) :=
  (polynomialProjectiveCoordinateOpenCover R σ).glueMorphisms
    (polynomialProjectiveRenameChart R e) (polynomialProjectiveRenameChart_compatible R e)

def polynomialProjectiveRenameInverse (e : σ ≃ τ) :
    Proj (MvPolynomial.homogeneousSubmodule τ R) ⟶
      Proj (MvPolynomial.homogeneousSubmodule σ R) :=
  (polynomialProjectiveRenamedOpenCover R e).glueMorphisms
    (polynomialProjectiveRenameInverseChart R e)
    (polynomialProjectiveRenameInverseChart_compatible R e)

@[reassoc] theorem polynomialProjectiveRename_chart (e : σ ≃ τ) (j : σ) :
    Proj.awayι _ _ (MvPolynomial.isHomogeneous_X R j) one_pos ≫
      polynomialProjectiveRename R e = polynomialProjectiveRenameChart R e j :=
  (polynomialProjectiveCoordinateOpenCover R σ).ι_glueMorphisms _ _ j

@[reassoc] theorem polynomialProjectiveRenameInverse_chart (e : σ ≃ τ) (j : σ) :
    Proj.awayι _ _ (MvPolynomial.isHomogeneous_X R (e j)) one_pos ≫
      polynomialProjectiveRenameInverse R e = polynomialProjectiveRenameInverseChart R e j :=
  (polynomialProjectiveRenamedOpenCover R e).ι_glueMorphisms _ _ j

end VasiuICM
#print axioms VasiuICM.polynomialProjectiveRename
#print axioms VasiuICM.polynomialProjectiveRenameInverse
#print axioms VasiuICM.polynomialProjectiveRename_chart
#print axioms VasiuICM.polynomialProjectiveRenameInverse_chart
