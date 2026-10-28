import RequestProject.Vasiu.ActualCechUnitPureReadback
import RequestProject.Vasiu.FiniteFramedFirstCokernelC2Tensor
import RequestProject.Vasiu.ActualCechModuleIsoTransport
import RequestProject.Vasiu.PullbackUnitSectionReadback
import RequestProject.Vasiu.TensorCokernelDifferentialSquare

/-! Actual ORIGINAL unit first-cokernel/C2 tensor
comparison, using one simultaneous E0/E1/E2 producer. It preserves descending
d1 and reads pure classes literally as ring pullbacks. No flat base change,
no kernel tensor isomorphism, and no arbitrary E1 identification. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules ActualCech
variable {S T : Scheme.{u}} [IsAffine S] [IsAffine T]
    (A : AbelianSchemeCore S) (g : T ⟶ S)
    {ι : Type u} [Fintype ι]

theorem exists_structuralUnit_firstCokernel_C2_tensor
    (U : ι → A.carrier.affineOpens) :
    let f := CategoryTheory.Limits.pullback.fst A.hom g
    let B := A.baseChange g
    let M : A.carrier.Modules := SheafOfModules.unit A.carrier.ringCatSheaf
    let N : B.carrier.Modules := SheafOfModules.unit B.carrier.ringCatSheaf
    let Ui := fun i => (U i).1
    let Oi := fun i => f ⁻¹ᵁ (U i).1
    letI : Algebra Γ(S,⊤) Γ(T,⊤) := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
    ∃ (EQ : Γ(T,⊤) ⊗[Γ(S,⊤)] firstCokernel A.hom M Ui ≃ₗ[Γ(T,⊤)]
        firstCokernel B.hom N Oi)
      (E2 : Γ(T,⊤) ⊗[Γ(S,⊤)] C2 A.hom M Ui ≃ₗ[Γ(T,⊤)] C2 B.hom N Oi),
      E2.toLinearMap.comp ((firstCokernelDifferential A.hom M Ui).baseChange Γ(T,⊤)) =
        (firstCokernelDifferential B.hom N Oi).comp EQ.toLinearMap ∧
      (∀ (d : Γ(T,⊤)) (c : C1 A.hom M Ui),
        EQ (d ⊗ₜ[Γ(S,⊤)] (LinearMap.range (differential A.hom M Ui)).mkQ c) =
          (LinearMap.range (differential B.hom N Oi)).mkQ
            (d • (show C1 B.hom N Oi from fun (ij : ι × ι) =>
              (f.app (Ui ij.1 ⊓ Ui ij.2)).hom
                (c ij : Γ(A.carrier,Ui ij.1 ⊓ Ui ij.2))))) := by
  classical
  dsimp only
  let p := A.hom
  let f := CategoryTheory.Limits.pullback.fst p g
  let B := A.baseChange g
  let q := B.hom
  let M : A.carrier.Modules := SheafOfModules.unit A.carrier.ringCatSheaf
  let P := (Scheme.Modules.pullback f).obj M
  let N : B.carrier.Modules := SheafOfModules.unit B.carrier.ringCatSheaf
  let Ui := fun i => (U i).1
  let Oi := fun i => f ⁻¹ᵁ (U i).1
  let R := Γ(S,⊤)
  let D := Γ(T,⊤)
  letI : Algebra R D := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  have haff i j := A.identityDivisor_affine_intersection (U i) (U j)
  have haff3 i j k : IsAffineOpen (((U i).1 ⊓ (U j).1) ⊓ (U k).1) :=
    A.identityDivisor_affine_intersection ⟨_,haff i j⟩ (U k)
  let δ := differential p M Ui
  let δ' := differential q P Oi
  obtain ⟨Q0,E2,hQs,hQ0⟩ :=
    exists_finite_framed_firstCokernel_C2_tensor p g M U
      (fun i => unitSection (U i).1) (fun i => isFrameOn_unitSection (U i).1)
      haff haff3
  have hQsq (x : D ⊗[R] firstCokernel p M Ui) :
      E2 ((firstCokernelDifferential p M Ui).baseChange D x) =
        firstCokernelDifferential q P Oi (Q0 x) := LinearMap.congr_fun hQs x
  let J : P ≅ N := pullbackUnitIso f
  let FQ : D ⊗[R] firstCokernel p M Ui ≃ₗ[D] firstCokernel q N Oi :=
    Q0.trans (moduleIsoFirstCokernel q Oi J)
  let F2 : D ⊗[R] C2 p M Ui ≃ₗ[D] C2 q N Oi :=
    E2.trans (moduleIsoC2 q Oi J)
  refine ⟨FQ,F2,?_,?_⟩
  · apply LinearMap.ext
    intro x
    change moduleIsoC2 q Oi J (E2 ((firstCokernelDifferential p M Ui).baseChange D x)) =
      firstCokernelDifferential q N Oi (moduleIsoFirstCokernel q Oi J (Q0 x))
    rw [hQsq,moduleIsoFirstCokernel_differential]
  · intro d c
    exact (congrArg (moduleIsoFirstCokernel q Oi J) (hQ0 d c)).trans
      (moduleIsoUnit_pureClass f q Ui d
        (fun ij : ι × ι => (c ij : Γ(A.carrier,Ui ij.1 ⊓ Ui ij.2))))

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_structuralUnit_firstCokernel_C2_tensor
