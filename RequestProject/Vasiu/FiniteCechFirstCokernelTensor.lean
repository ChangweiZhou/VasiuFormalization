import RequestProject.Vasiu.FiniteCechTensorSquareReadback
import RequestProject.Vasiu.OriginalPrincipalPartsBoundaryLine
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Isomorphisms

/-! Arbitrary affine base change for the ACTUAL first
Cech cokernel (not H1), with literal pure-class readback. Only tensor right
exactness is used: no flatness and no tensor-kernel comparison. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.ActualCech
open Scheme.Modules
variable {X S T : Scheme.{u}} [IsAffine S] [IsAffine T]
    {ι : Type u} [Fintype ι]

theorem exists_finite_framed_firstCokernel_tensor
    (p : X ⟶ S) (g : T ⟶ S) (M : X.Modules)
    (U : ι → X.affineOpens)
    (η : ∀ i, Γ(M,(U i).1)) (hη : ∀ i, IsFrameOn (η i) (U i).1)
    (haff : ∀ i j, IsAffineOpen ((U i).1 ⊓ (U j).1)) :
    let f := CategoryTheory.Limits.pullback.fst p g
    let q := CategoryTheory.Limits.pullback.snd p g
    let P := (Scheme.Modules.pullback f).obj M
    let Ui := fun i => (U i).1
    let Oi := fun i => f ⁻¹ᵁ (U i).1
    letI : Algebra Γ(S,⊤) Γ(T,⊤) := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
    ∃ E : Γ(T,⊤) ⊗[Γ(S,⊤)] firstCokernel p M Ui ≃ₗ[Γ(T,⊤)]
        firstCokernel q P Oi,
      ∀ (d : Γ(T,⊤)) (z : C1 p M Ui),
        E (d ⊗ₜ[Γ(S,⊤)] (LinearMap.range (differential p M Ui)).mkQ z) =
          (LinearMap.range (differential q P Oi)).mkQ
            (fun ij => (q.appLE ⊤ (f ⁻¹ᵁ (Ui ij.1 ⊓ Ui ij.2)) (by simp)).hom d •
              pullbackLocalSection f (z ij : Γ(M,Ui ij.1 ⊓ Ui ij.2))) := by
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
  let H := (LinearMap.range δ).mkQ.baseChange D
  have hsurj : Function.Surjective H :=
    LinearMap.lTensor_surjective D (Submodule.mkQ_surjective (LinearMap.range δ))
  have hex : Function.Exact (δ.baseChange D) H :=
    lTensor_exact D (LinearMap.exact_map_mkQ_range δ)
      (Submodule.mkQ_surjective (LinearMap.range δ))
  have hker : LinearMap.range (δ.baseChange D) = LinearMap.ker H :=
    (LinearMap.exact_iff.mp hex).symm
  let TQ : ((D ⊗[R] C1 p M Ui) ⧸ LinearMap.range (δ.baseChange D)) ≃ₗ[D]
      D ⊗[R] firstCokernel p M Ui :=
    (Submodule.quotEquivOfEq _ _ hker).trans (H.quotKerEquivOfSurjective hsurj)
  obtain ⟨E0,E1,hcomm,hE0,hE1⟩ :=
    exists_finite_framed_tensor_square_readback p g M U η hη haff
  have hc x := LinearMap.congr_fun hcomm x
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe] at hc
  have hrange : (LinearMap.range (δ.baseChange D)).map E1.toLinearMap =
      LinearMap.range δ' := by
    ext y
    constructor
    · rintro ⟨x,⟨a,rfl⟩,hxy⟩
      exact ⟨E0 a,(hc a).symm.trans hxy⟩
    · rintro ⟨a,rfl⟩
      refine ⟨(δ.baseChange D) (E0.symm a),⟨E0.symm a,rfl⟩,?_⟩
      simpa only [E0.apply_symm_apply] using! hc (E0.symm a)
  let EQ := Submodule.Quotient.equiv (LinearMap.range (δ.baseChange D))
    (LinearMap.range δ') E1 hrange
  refine ⟨TQ.symm.trans EQ,?_⟩
  intro d z
  have ht : TQ.symm (d ⊗ₜ[R] (LinearMap.range δ).mkQ z) =
      (LinearMap.range (δ.baseChange D)).mkQ (d ⊗ₜ[R] z) := by
    apply TQ.injective
    rw [TQ.apply_symm_apply]
    rfl
  rw [LinearEquiv.trans_apply,ht]
  change (LinearMap.range δ').mkQ (E1 (d ⊗ₜ[R] z)) = _
  congr 1
  funext ij
  exact hE1 d z ij

end VasiuICM.ActualCech
#print axioms VasiuICM.ActualCech.exists_finite_framed_firstCokernel_tensor
