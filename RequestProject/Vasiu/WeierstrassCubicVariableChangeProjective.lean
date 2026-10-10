import RequestProject.Vasiu.WeierstrassCubicVariableChangeAlgebra
import RequestProject.Vasiu.WeierstrassCubicGradedCoordinateIso
import RequestProject.Vasiu.WeierstrassCubicLinearImageCover

/-! # Actual projective family isomorphisms for admissible variable changes

The graded coordinate equivalence is glued on the actual image-Y and Z
denominators. Both inverse laws and the morphism over the coefficient base
come from the checked generic chart construction.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open WeierstrassCubicYChart

universe u
variable {A : Type u} [CommRing A]
variable (W : WeierstrassCurve A) (v : WeierstrassCurve.VariableChange A)

def variableChangeSourceElem : Fin 2 → CoordinateRing W := ![y W, z W]

def variableChangeTargetElem : Fin 2 → CoordinateRing (v • W) :=
  ![variableChangeCoordinateEquiv W v (y W), z (v • W)]

theorem variableChangeSource_mem (i : Fin 2) :
    variableChangeSourceElem W i ∈ degree W 1 := by
  fin_cases i
  · exact y_mem_degree W
  · exact z_mem_degree W

theorem variableChangeTarget_mem (i : Fin 2) :
    variableChangeTargetElem W v i ∈ degree (v • W) 1 := by
  fin_cases i
  · exact variableChangeCoordinateEquiv_mem_degree W v (y_mem_degree W)
  · exact z_mem_degree (v • W)

theorem variableChangeSource_target (i : Fin 2) :
    variableChangeCoordinateEquiv W v (variableChangeSourceElem W i) =
      variableChangeTargetElem W v i := by
  fin_cases i
  · rfl
  · exact variableChangeCoordinateEquiv_z W v

/-- The exact two image denominators cover the transformed projective cubic. -/
theorem variableChangeTarget_cover :
    Proj.basicOpen (degree (v • W)) (variableChangeTargetElem W v 0) ⊔
      Proj.basicOpen (degree (v • W)) (variableChangeTargetElem W v 1) = ⊤ := by
  change Proj.basicOpen (degree (v • W))
      (variableChangeCoordinateEquiv W v (quotientMap W (X (1 : Fin 3)))) ⊔
    Proj.basicOpen (degree (v • W)) (z (v • W)) = ⊤
  rw [variableChangeCoordinateEquiv_y]
  exact linear_y_z_basicOpen_cover (v • W)
    (quotientMap (v • W) (C ((v.u : A) ^ 3)))
    (quotientMap (v • W) (C (v.s * (v.u : A) ^ 2)))
    (quotientMap (v • W) (C v.t))
    (((v.u.isUnit.pow 3).map (C : A →+* PolynomialRing (A := A))).map
      (quotientMap (v • W)).toRingHom)

/-- The actual projective variable-change isomorphism over the original base. -/
def projectiveVariableChangeIso : projectiveScheme (v • W) ≅ projectiveScheme W :=
  GradedCoordinateConstruction.iso W (v • W) (variableChangeCoordinateEquiv W v)
    (fun _ _ ha => variableChangeCoordinateEquiv_mem_degree W v ha)
    (fun _ _ ha => variableChangeCoordinateEquiv_symm_mem_degree W v ha)
    (variableChangeSourceElem W) (variableChangeTargetElem W v)
    (variableChangeSource_mem W) (variableChangeTarget_mem W v)
    (variableChangeSource_target W v) (y_z_basicOpen_cover W)
    (variableChangeTarget_cover W v)

def projectiveVariableChange : projectiveScheme (v • W) ⟶ projectiveScheme W :=
  (projectiveVariableChangeIso W v).hom

@[reassoc] theorem projectiveVariableChange_over :
    projectiveVariableChange W v ≫ structureMorphism W = structureMorphism (v • W) :=
  GradedCoordinateConstruction.hom_over W (v • W) (variableChangeCoordinateEquiv W v)
    (fun _ _ ha => variableChangeCoordinateEquiv_mem_degree W v ha)
    (fun _ _ ha => variableChangeCoordinateEquiv_symm_mem_degree W v ha)
    (variableChangeSourceElem W) (variableChangeTargetElem W v)
    (variableChangeSource_mem W) (variableChangeTarget_mem W v)
    (variableChangeSource_target W v) (y_z_basicOpen_cover W)
    (variableChangeTarget_cover W v) (variableChangeCoordinateEquiv_constant W v)

def zChartVariableChangeMap : ZChartRing W →+* ZChartRing (v • W) :=
  scalingAwayMap W (v • W) (variableChangeCoordinateEquiv W v).toRingEquiv.toRingHom
    (fun _ _ ha => variableChangeCoordinateEquiv_mem_degree W v ha)
    (z W) (z (v • W)) (variableChangeCoordinateEquiv_z W v)

@[reassoc] theorem zAwayι_projectiveVariableChange :
    Proj.awayι (degree (v • W)) (z (v • W)) (z_mem_degree (v • W)) (by decide) ≫
        projectiveVariableChange W v =
      Spec.map (CommRingCat.ofHom (zChartVariableChangeMap W v)) ≫
        Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide) :=
  ScalingConstruction.chartι_coverMap W (v • W)
    (variableChangeCoordinateEquiv W v).toRingEquiv.toRingHom
    (fun _ _ ha => variableChangeCoordinateEquiv_mem_degree W v ha)
    (variableChangeSourceElem W) (variableChangeTargetElem W v)
    (variableChangeSource_mem W) (variableChangeTarget_mem W v)
    (variableChangeSource_target W v) (variableChangeTarget_cover W v) 1

@[reassoc] theorem imageYAwayι_projectiveVariableChange :
    Proj.awayι (degree (v • W)) (variableChangeCoordinateEquiv W v (y W))
        (variableChangeCoordinateEquiv_mem_degree W v (y_mem_degree W)) (by decide) ≫
        projectiveVariableChange W v =
      Spec.map (CommRingCat.ofHom
        (scalingAwayMap W (v • W) (variableChangeCoordinateEquiv W v).toRingEquiv.toRingHom
          (fun _ _ ha => variableChangeCoordinateEquiv_mem_degree W v ha)
          (y W) (variableChangeCoordinateEquiv W v (y W)) rfl)) ≫
        Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide) :=
  ScalingConstruction.chartι_coverMap W (v • W)
    (variableChangeCoordinateEquiv W v).toRingEquiv.toRingHom
    (fun _ _ ha => variableChangeCoordinateEquiv_mem_degree W v ha)
    (variableChangeSourceElem W) (variableChangeTargetElem W v)
    (variableChangeSource_mem W) (variableChangeTarget_mem W v)
    (variableChangeSource_target W v) (variableChangeTarget_cover W v) 0

end VasiuICM.WeierstrassCubic
