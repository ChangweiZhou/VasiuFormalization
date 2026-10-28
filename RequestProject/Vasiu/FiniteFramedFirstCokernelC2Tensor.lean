import RequestProject.Vasiu.FiniteCechTensorDegreeTwoReadback
import RequestProject.Vasiu.OriginalPrincipalPartsBoundaryLine
import RequestProject.Vasiu.TensorCokernelDifferentialSquare

/-! Geometric tensor comparison of the actual first
Cech cokernel and C2 for a framed affine cover. SAME canonical E012, with
literal pure-class formula. Stops before any unit-sheaf isomorphism. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.ActualCech
open Scheme.Modules
variable {X S T : Scheme.{u}} [IsAffine S] [IsAffine T]
    {ι : Type u} [Fintype ι]

theorem exists_finite_framed_firstCokernel_C2_tensor
    (p : X ⟶ S) (g : T ⟶ S) (M : X.Modules)
    (U : ι → X.affineOpens)
    (η : ∀ i, Γ(M,(U i).1)) (hη : ∀ i, IsFrameOn (η i) (U i).1)
    (haff : ∀ i j, IsAffineOpen ((U i).1 ⊓ (U j).1))
    (haff3 : ∀ i j k, IsAffineOpen (((U i).1 ⊓ (U j).1) ⊓ (U k).1)) :
    let f := CategoryTheory.Limits.pullback.fst p g
    let q := CategoryTheory.Limits.pullback.snd p g
    let P := (Scheme.Modules.pullback f).obj M
    let Ui := fun i => (U i).1
    let Oi := fun i => f ⁻¹ᵁ (U i).1
    letI : Algebra Γ(S,⊤) Γ(T,⊤) := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
    ∃ (EQ : Γ(T,⊤) ⊗[Γ(S,⊤)] firstCokernel p M Ui ≃ₗ[Γ(T,⊤)] firstCokernel q P Oi)
      (E2 : Γ(T,⊤) ⊗[Γ(S,⊤)] C2 p M Ui ≃ₗ[Γ(T,⊤)] C2 q P Oi),
      E2.toLinearMap.comp ((firstCokernelDifferential p M Ui).baseChange Γ(T,⊤)) =
        (firstCokernelDifferential q P Oi).comp EQ.toLinearMap ∧
      (∀ (d : Γ(T,⊤)) (c : C1 p M Ui),
        EQ (d ⊗ₜ[Γ(S,⊤)] (LinearMap.range (differential p M Ui)).mkQ c) =
          (LinearMap.range (differential q P Oi)).mkQ
            (fun (ij : ι × ι) =>
              (q.appLE ⊤ (f ⁻¹ᵁ (Ui ij.1 ⊓ Ui ij.2)) (by simp)).hom d •
                pullbackLocalSection f (c ij : Γ(M,Ui ij.1 ⊓ Ui ij.2)))) := by
  classical
  dsimp only
  let f := CategoryTheory.Limits.pullback.fst p g
  let q := CategoryTheory.Limits.pullback.snd p g
  let P := (Scheme.Modules.pullback f).obj M
  let Ui := fun i => (U i).1
  let Oi := fun i => f ⁻¹ᵁ (U i).1
  let R := Γ(S,⊤)
  let D := Γ(T,⊤)
  letI : Algebra R D := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  let δ := differential p M Ui
  let δ' := differential q P Oi
  obtain ⟨E0,E1,E2,hcomm,hcomm1,hE1,hE2⟩ :=
    exists_finite_framed_tensor_degreeTwo_readback p g M U η hη haff haff3
  have hb : (firstCokernelDifferential p M Ui).comp (LinearMap.range δ).mkQ =
      differentialOne p M Ui := by ext c; rfl
  have hb' : (firstCokernelDifferential q P Oi).comp (LinearMap.range δ').mkQ =
      differentialOne q P Oi := by ext c; rfl
  obtain ⟨Q0,hQs,hQ0⟩ := exists_tensor_cokernel_differential_square
    δ (differentialOne p M Ui) δ' (differentialOne q P Oi)
    (firstCokernelDifferential p M Ui) (firstCokernelDifferential q P Oi)
    hb hb' E0 E1 E2 hcomm hcomm1
  refine ⟨Q0,E2,hQs,?_⟩
  intro d c
  rw [hQ0]
  congr 1
  funext ij
  exact hE1 d c ij

end VasiuICM.ActualCech
#print axioms VasiuICM.ActualCech.exists_finite_framed_firstCokernel_C2_tensor
