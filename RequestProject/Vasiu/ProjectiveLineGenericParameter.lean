import RequestProject.Vasiu.ProjectiveLineModel

/-! Actual `[1:t]` morphism into the universe-u projective line.
The model is the receipt-pinned arithmetic-cohomology Proj model adapted in
ProjectiveLineModel. This file constructs the map, not a supplied-map premise.
The coordinate equation uses the original input t, never a replacement. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM.ProjectiveLine

variable (K F : Type u) [CommRing K] [CommRing F] [Algebra K F]

def genericParameterChartHom (t : F) :
    Away (P1Grading K) (Xc 0) →+* F :=
  (Polynomial.eval₂RingHom (algebraMap K F) t).comp
    (chartEquiv (R := K) 0 1 (by decide)).toRingHom

@[simp] theorem genericParameterChartHom_coordinate (t : F) :
    genericParameterChartHom K F t (chartVar (R := K) 0 1) = t := by
  simp [genericParameterChartHom]

@[simp] theorem genericParameterChartHom_constant (t : F) (r : K) :
    genericParameterChartHom K F t (cst (Xc (R := K) 0) r) = algebraMap K F r := by
  simp [genericParameterChartHom]

def genericParameterMap (t : F) : Spec (.of F) ⟶ P1Proj K :=
  Spec.map (CommRingCat.ofHom (genericParameterChartHom K F t)) ≫
    Proj.awayι (P1Grading K) (Xc 0) (Xc_mem 0) one_pos

theorem chartι_structure :
    Proj.awayι (P1Grading K) (Xc 0) (Xc_mem 0) one_pos ≫ p1Struct K =
      Spec.map (CommRingCat.ofHom (cst (R := K) (Xc 0))) := by
  rw [p1Struct, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

theorem genericParameterMap_over_base (t : F) :
    genericParameterMap K F t ≫ p1Struct K =
      Spec.map (CommRingCat.ofHom (algebraMap K F)) := by
  rw [genericParameterMap, Category.assoc, chartι_structure, ← Spec.map_comp]
  congr 1
  ext r
  exact genericParameterChartHom_constant K F t r

end VasiuICM.ProjectiveLine

#print axioms VasiuICM.ProjectiveLine.genericParameterChartHom_coordinate
#print axioms VasiuICM.ProjectiveLine.genericParameterMap_over_base
