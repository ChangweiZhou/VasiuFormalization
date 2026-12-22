import RequestProject.Vasiu.ProjectiveChartOverlapAffine
import RequestProject.Vasiu.ProjectiveOverlapLaurentAlgebra
import Mathlib.RingTheory.Localization.Module

/-! Localization of a basis of the WHOLE actual chart algebra. The target
open and its source inverse image are literal principal opens by the checked
coordinate identities; no localization or transition premise is supplied. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM.ProjectiveLine

theorem exists_wholeOverlapSectionBasis (K : Type u) [Field K]
    {X : Scheme.{u}} (g : X ⟶ P1Proj K) [IsAffineHom g]
    (i j : Fin 2) (hij : i ≠ j) (O : (P1Proj K).Opens)
    (hO : O = Proj.basicOpen (P1Grading K) (Xc i) ⊓
      Proj.basicOpen (P1Grading K) (Xc j)) :
    let Ui := Proj.basicOpen (P1Grading K) (Xc i)
    let h : O ≤ Ui := hO.trans_le inf_le_left
    letI := (chartPolynomialScalar K g i j hij).toAlgebra
    letI := (g.app O).hom.toAlgebra
    ∀ {ι : Type v} (b : Module.Basis ι (Polynomial K) Γ(X,g ⁻¹ᵁ Ui)),
      ∃ e : Module.Basis ι Γ(P1Proj K,O) Γ(X,g ⁻¹ᵁ O),
        ∀ k, e k = X.presheaf.map (homOfLE (g.preimage_mono h)).op (b k) := by
  let Ui := Proj.basicOpen (P1Grading K) (Xc i)
  let h : O ≤ Ui := hO.trans_le inf_le_left
  let Hi : Type u := Γ(P1Proj K,Ui)
  let H : Type u := Γ(P1Proj K,O)
  let B : Type u := Γ(X,g ⁻¹ᵁ Ui)
  let C : Type u := Γ(X,g ⁻¹ᵁ O)
  let a : Hi := chartPolynomialRingEquiv K i j hij Polynomial.X
  let ρ : Hi →+* H := ((P1Proj K).presheaf.map (homOfLE h).op).hom
  let ψ : B →+* C := (X.presheaf.map (homOfLE (g.preimage_mono h)).op).hom
  letI : Algebra (Polynomial K) B := (chartPolynomialScalar K g i j hij).toAlgebra
  letI : Algebra H C := (g.app O).hom.toAlgebra
  dsimp only
  intro ι b
  letI : Algebra Hi B := (g.app Ui).hom.toAlgebra
  letI : Algebra Hi H := ρ.toAlgebra
  letI : Algebra B C := ψ.toAlgebra
  letI : Algebra Hi C := ((g.app O).hom.comp ρ).toAlgebra
  letI : IsScalarTower Hi H C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower Hi B C := IsScalarTower.of_algebraMap_eq (fun r => by
    exact ConcreteCategory.congr_hom (g.naturality (homOfLE h).op) r)
  have hUi : IsAffineOpen Ui :=
    Proj.isAffineOpen_basicOpen (P1Grading K) (Xc i) (Xc_mem i) one_pos
  letI : IsLocalization.Away a H :=
    hUi.isLocalization_of_eq_basicOpen a (homOfLE h)
      (hO.trans (chart_coordinate_basicOpen K i j hij).symm)
  letI : IsLocalization.Away (g.app Ui a) C :=
    (hUi.preimage g).isLocalization_of_eq_basicOpen (g.app Ui a)
      (homOfLE (g.preimage_mono h)) (by
        change g ⁻¹ᵁ O = X.basicOpen (chartPolynomialScalar K g i j hij Polynomial.X)
        rw [preimage_chart_coordinate_basicOpen K g i j hij, hO])
  letI : IsLocalization (Algebra.algebraMapSubmonoid B (Submonoid.powers a)) C := by
    simpa only [Algebra.algebraMapSubmonoid, Submonoid.map_powers] using!
      (inferInstance : IsLocalization.Away (g.app Ui a) C)
  let bHi : Module.Basis ι Hi B := b.mapCoeffs (chartPolynomialRingEquiv K i j hij)
    (fun _ _ => rfl)
  refine ⟨bHi.localizationLocalization H (Submonoid.powers a) C, ?_⟩
  intro k
  rw [Module.Basis.localizationLocalization_apply, Module.Basis.mapCoeffs_apply]
  rfl

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.exists_wholeOverlapSectionBasis
