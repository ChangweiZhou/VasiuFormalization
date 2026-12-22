import RequestProject.Vasiu.FiniteProjectiveChartFree

/-! The polynomial chart scalar action preserves the ORIGINAL structural
K-action. All maps are literal section maps and the original ΓSpec isomorphism. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ProjectiveLine

def structuralSectionMap (K : Type u) [Field K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (W : X.Opens) : K →+* Γ(X, W) :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ sX.appLE ⊤ W (by simp)).hom

theorem chart_fromSpec (K : Type u) [Field K] (i : Fin 2) :
    Spec.map (Proj.awayToSection (P1Grading K) (Xc i)) ≫
        Proj.awayι (P1Grading K) (Xc i) (Xc_mem i) one_pos =
      (Proj.isAffineOpen_basicOpen (P1Grading K) (Xc i) (Xc_mem i) one_pos).fromSpec := by
  let U := Proj.basicOpen (P1Grading K) (Xc i)
  let hU : IsAffineOpen U := Proj.isAffineOpen_basicOpen _ _ (Xc_mem i) one_pos
  letI : IsAffine U := hU
  letI : IsIso U.toSpecΓ := by
    change IsIso hU.isoSpec.hom
    infer_instance
  apply (cancel_epi U.toSpecΓ).mp
  rw [← Category.assoc, ← Proj.basicOpenToSpec, hU.toSpecΓ_fromSpec]
  rw [← Proj.basicOpenIsoSpec_hom (P1Grading K) (Xc i) (Xc_mem i) one_pos,
    Proj.awayι, Iso.hom_inv_id_assoc]

theorem chart_constant_structure (K : Type u) [Field K] (i : Fin 2) :
    CommRingCat.ofHom (cst (R := K) (Xc i)) ≫ Proj.awayToSection (P1Grading K) (Xc i) =
      (Scheme.ΓSpecIso (.of K)).inv ≫
        (p1Struct K).appLE ⊤ (Proj.basicOpen (P1Grading K) (Xc i)) (by simp) := by
  let U := Proj.basicOpen (P1Grading K) (Xc i)
  let hU : IsAffineOpen U := Proj.isAffineOpen_basicOpen _ _ (Xc_mem i) one_pos
  have haway : Proj.awayι (P1Grading K) (Xc i) (Xc_mem i) one_pos ≫ p1Struct K =
      Spec.map (CommRingCat.ofHom (cst (R := K) (Xc i))) := by
    rw [p1Struct, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
    rfl
  apply Spec.map_injective
  rw [Spec.map_comp, Spec.map_comp]
  rw [← haway, ← Category.assoc, chart_fromSpec]
  have hs := IsAffineOpen.SpecMap_appLE_fromSpec (p1Struct K)
    (isAffineOpen_top (Spec (.of K))) hU (show U ≤ p1Struct K ⁻¹ᵁ ⊤ by simp)
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at hs
  exact hs.symm

theorem chartPolynomialScalar_C
    (K : Type u) [Field K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (g : X ⟶ P1Proj K) (hg : g ≫ p1Struct K = sX)
    (i j : Fin 2) (hij : i ≠ j) (k : K) :
    chartPolynomialScalar K g i j hij (Polynomial.C k) =
      structuralSectionMap K sX (g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i)) k := by
  let U := Proj.basicOpen (P1Grading K) (Xc i)
  have he : (chartEquiv (R := K) i j hij).symm (Polynomial.C k) = cst (R := K) (Xc i) k := by
    apply (chartEquiv (R := K) i j hij).injective
    rw [RingEquiv.apply_symm_apply, chartEquiv_cst]
  have hcomp : (p1Struct K).appLE ⊤ U (by simp) ≫ g.app U =
      sX.appLE ⊤ (g ⁻¹ᵁ U) (by simp) := by
    rw [g.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, hg]
  have hmaps : (CommRingCat.ofHom (cst (R := K) (Xc i)) ≫
      Proj.awayToSection (P1Grading K) (Xc i)) ≫ g.app U =
      (Scheme.ΓSpecIso (.of K)).inv ≫ sX.appLE ⊤ (g ⁻¹ᵁ U) (by simp) := by
    rw [chart_constant_structure, Category.assoc, hcomp]
  change g.app U (Proj.awayToSection (P1Grading K) (Xc i)
    ((chartEquiv (R := K) i j hij).symm (Polynomial.C k))) = _
  rw [he]
  exact ConcreteCategory.congr_hom hmaps k

theorem chartPolynomialScalar_comp_C
    (K : Type u) [Field K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (g : X ⟶ P1Proj K) (hg : g ≫ p1Struct K = sX)
    (i j : Fin 2) (hij : i ≠ j) :
    (chartPolynomialScalar K g i j hij).comp Polynomial.C =
      structuralSectionMap K sX (g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i)) := by
  ext k
  exact chartPolynomialScalar_C K sX g hg i j hij k

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.chartPolynomialScalar_comp_C
