import RequestProject.Vasiu.FramedTensorChartSections
import RequestProject.Vasiu.ActualCechH0Kernel

/-! Restriction compatibility of the literal
pure-tensor chart comparison. The first statement is unconditional geometry;
the second consumes exactly the pure-tensor formulas produced by
exists_framed_tensorChart_sections. It proves no global basechange theorem.
Flatness is unnecessary here and is needed only at the later tensor/kernel step. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
open Scheme.Modules

/-- Actual pulled-back sections and actual base scalars commute with restriction. -/
theorem tensorChart_pureSection_restrict
    {X Y T : Scheme.{u}} (f : Y ⟶ X) (q : Y ⟶ T) (M : X.Modules)
    {U U' : X.Opens} {O O' : Y.Opens} (W : T.Opens)
    (hU : U' ≤ U) (hO : O' ≤ O)
    (h₁ : O ≤ f ⁻¹ᵁ U) (h₁' : O' ≤ f ⁻¹ᵁ U')
    (h₂ : O ≤ q ⁻¹ᵁ W) (h₂' : O' ≤ q ⁻¹ᵁ W)
    (d : Γ(T,W)) (s : Γ(M,U)) :
    ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE hO).op
      ((q.appLE W O h₂).hom d •
        ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE h₁).op
          (pullbackLocalSection f s)) =
    (q.appLE W O' h₂').hom d •
      ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE h₁').op
        (pullbackLocalSection f (M.presheaf.map (homOfLE hU).op s)) := by
  rw [Scheme.Modules.map_smul]
  have hscalar : Y.presheaf.map (homOfLE hO).op ((q.appLE W O h₂).hom d) =
      (q.appLE W O' h₂').hom d :=
    ConcreteCategory.congr_hom (q.appLE_map h₂ (homOfLE hO).op) d
  rw [hscalar]
  congr 1
  rw [ModuleLocalGlue.res_comp]
  rw [← map_homOfLE_pullbackLocalSection f hU s]
  rw [ModuleLocalGlue.res_comp]

/-- Two produced tensor-chart equivalences commute with the literal restrictions.
The only input properties of E and E' are the exact formulas already produced
by exists_framed_tensorChart_sections, not any compatibility or H0 conclusion. -/
theorem tensorChart_sections_restriction_compatible
    {X S T Y : Scheme.{u}} (p : X ⟶ S) (g : T ⟶ S)
    (f : Y ⟶ X) (q : Y ⟶ T) (M : X.Modules)
    {U U' : X.Opens} {O O' : Y.Opens}
    (hU : U' ≤ U) (hO : O' ≤ O)
    (h₁ : O ≤ f ⁻¹ᵁ U) (h₁' : O' ≤ f ⁻¹ᵁ U') :
    letI : Algebra Γ(S,⊤) Γ(T,⊤) := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
    ∀ (E : Γ(T,⊤) ⊗[Γ(S,⊤)] ActualCech.baseSections p M U ≃ₗ[Γ(T,⊤)]
          ActualCech.baseSections q ((Scheme.Modules.pullback f).obj M) O)
      (E' : Γ(T,⊤) ⊗[Γ(S,⊤)] ActualCech.baseSections p M U' ≃ₗ[Γ(T,⊤)]
          ActualCech.baseSections q ((Scheme.Modules.pullback f).obj M) O'),
      (∀ (d : Γ(T,⊤)) (s : ActualCech.baseSections p M U),
        E (d ⊗ₜ[Γ(S,⊤)] s) = (q.appLE ⊤ O (by simp)).hom d •
          ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE h₁).op
            (pullbackLocalSection f (s : Γ(M,U)))) →
      (∀ (d : Γ(T,⊤)) (s : ActualCech.baseSections p M U'),
        E' (d ⊗ₜ[Γ(S,⊤)] s) = (q.appLE ⊤ O' (by simp)).hom d •
          ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE h₁').op
            (pullbackLocalSection f (s : Γ(M,U')))) →
      E'.toLinearMap.comp ((ActualCech.restrict p M hU).baseChange Γ(T,⊤)) =
        (ActualCech.restrict q ((Scheme.Modules.pullback f).obj M) hO).comp E.toLinearMap := by
  letI : Algebra Γ(S,⊤) Γ(T,⊤) := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  intro E E' hE hE'
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul d s =>
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_coe]
    rw [hE',hE]
    change (q.appLE ⊤ O' (by simp)).hom d •
        ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE h₁').op
          (pullbackLocalSection f (M.presheaf.map (homOfLE hU).op s)) =
      ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE hO).op
        ((q.appLE ⊤ O (by simp)).hom d •
          ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE h₁).op
            (pullbackLocalSection f s))
    exact (tensorChart_pureSection_restrict f q M ⊤ hU hO h₁ h₁'
      (by simp) (by simp) d s).symm
  | add x y hx hy => simp only [map_add, hx, hy]

end VasiuICM
#print axioms VasiuICM.tensorChart_pureSection_restrict
#print axioms VasiuICM.tensorChart_sections_restriction_compatible
