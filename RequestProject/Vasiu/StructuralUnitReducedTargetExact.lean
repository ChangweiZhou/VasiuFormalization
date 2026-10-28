import RequestProject.Vasiu.StructuralUnitReducedTargetCech
import RequestProject.Vasiu.AugmentedCechComparison

/-!  Actual unit coefficient H0 exactness over
D=Γ(T,top) for a reduced locally noetherian affine target. Restriction of
scalars and tensor commutation are explicit. No flatness of D/R is used. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules ActualCech
variable {S T : Scheme.{u}} [IsAffine S] [IsAffine T]
    (A : AbelianSchemeCore S) (g : T ⟶ S)
    [AlgebraicGeometry.IsReduced T] [IsLocallyNoetherian T]
    {ι : Type u} [Fintype ι]

theorem structuralUnit_coefficientH0Exact_reducedTarget
    (U : ι → A.carrier.affineOpens) (hcover : (⨆ i, (U i).1) = ⊤)
    (haff : ∀ i j, IsAffineOpen ((U i).1 ⊓ (U j).1)) :
    let M : A.carrier.Modules := SheafOfModules.unit A.carrier.ringCatSheaf
    let Ui := fun i => (U i).1
    let c : C0 A.hom M Ui := fun i => unitSection (U i).1
    letI : Algebra Γ(S,⊤) Γ(T,⊤) := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
    CoefficientH0Exact (R := Γ(S,⊤)) c (differential A.hom M Ui) Γ(T,⊤) := by
  classical
  dsimp only
  let f := CategoryTheory.Limits.pullback.fst A.hom g
  let B := A.baseChange g
  let M : A.carrier.Modules := SheafOfModules.unit A.carrier.ringCatSheaf
  let P := (Scheme.Modules.pullback f).obj M
  let Ui := fun i => (U i).1
  let Oi := fun i => f ⁻¹ᵁ (U i).1
  let R := Γ(S,⊤)
  let D := Γ(T,⊤)
  let C₀ := C0 A.hom M Ui
  let C₁ := C1 A.hom M Ui
  let K₀ := C0 B.hom P Oi
  let K₁ := C1 B.hom P Oi
  let c : C₀ := fun i => unitSection (U i).1
  let δ := differential A.hom M Ui
  let δ' := differential B.hom P Oi
  letI : Algebra R D := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  obtain ⟨E0D,E1D,EK,hcomm,hunit⟩ :=
    A.exists_structuralUnit_reducedTarget_cech_comparison g U hcover haff
  letI : Module R K₀ := Module.compHom K₀ (algebraMap R D)
  letI : Module R K₁ := Module.compHom K₁ (algebraMap R D)
  letI : IsScalarTower R D K₀ := IsScalarTower.of_compHom R D K₀
  letI : IsScalarTower R D K₁ := IsScalarTower.of_compHom R D K₁
  let E0 : C₀ ⊗[R] D ≃ₗ[R] K₀ :=
    (TensorProduct.comm R C₀ D).trans (E0D.restrictScalars R)
  let E1 : C₁ ⊗[R] D ≃ₗ[R] K₁ :=
    (TensorProduct.comm R C₁ D).trans (E1D.restrictScalars R)
  let a : D →ₗ[R] K₀ :=
    ((LinearMap.ker δ').subtype.comp EK.toLinearMap).restrictScalars R
  let d : K₀ →ₗ[R] K₁ := δ'.restrictScalars R
  apply coefficientH0Exact_of_comparison c δ a d E0 E1
  · intro n
    exact hunit n
  · intro z
    have ht : δ.baseChange D ((TensorProduct.comm R C₀ D) z) =
        (TensorProduct.comm R C₁ D) (δ.rTensor D z) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => rfl
      | add x y hx hy => simp only [map_add,hx,hy]
    have h := LinearMap.congr_fun hcomm ((TensorProduct.comm R C₀ D) z)
    change E1D (δ.baseChange D ((TensorProduct.comm R C₀ D) z)) =
      δ' (E0D ((TensorProduct.comm R C₀ D) z)) at h
    rw [ht] at h
    exact h
  · intro x y h
    exact EK.injective (Subtype.ext h)
  · intro z
    constructor
    · intro hz
      refine ⟨EK.symm ⟨z,hz⟩,?_⟩
      exact congrArg Subtype.val (EK.apply_symm_apply ⟨z,hz⟩)
    · rintro ⟨n,rfl⟩
      exact (EK n).property

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.structuralUnit_coefficientH0Exact_reducedTarget
