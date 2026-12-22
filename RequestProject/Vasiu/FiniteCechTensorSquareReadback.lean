import RequestProject.Vasiu.CanonicalAffineTensorSections
import RequestProject.Vasiu.FramedTensorChartRestriction
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! The checked finite Cech square proof
with BOTH actual readback formulas exposed. Frozen source remains untouched.
The C0 and C1 equivalences are PRODUCED from canonical affine chart sections,
not supplied. Both differentials are the original restriction differences.
No cover/exactness/cohomology/basechange comparison is assumed. This square
works for arbitrary affine base change; scalar flatness is needed only for
the subsequent H0 tensor/kernel isomorphism. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.ActualCech
open Scheme.Modules
variable {X S T : Scheme.{u}} [IsAffine S] [IsAffine T]
    {ι : Type v} [Fintype ι]

/-- Canonical chart comparisons assemble into the genuine Cech differential square. -/
theorem exists_finite_framed_tensor_square_readback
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
    ∃ (E0 : Γ(T,⊤) ⊗[Γ(S,⊤)] C0 p M Ui ≃ₗ[Γ(T,⊤)] C0 q P Oi)
      (E1 : Γ(T,⊤) ⊗[Γ(S,⊤)] C1 p M Ui ≃ₗ[Γ(T,⊤)] C1 q P Oi),
      E1.toLinearMap.comp ((differential p M Ui).baseChange Γ(T,⊤)) =
        (differential q P Oi).comp E0.toLinearMap ∧
      (∀ (d : Γ(T,⊤)) (s : C0 p M Ui) (i : ι),
        E0 (d ⊗ₜ[Γ(S,⊤)] s) i =
          (q.appLE ⊤ (f ⁻¹ᵁ (U i).1) (by simp)).hom d •
            pullbackLocalSection f (s i : Γ(M,(U i).1))) ∧
      ∀ (d : Γ(T,⊤)) (s : C1 p M Ui) (ij : ι × ι),
        E1 (d ⊗ₜ[Γ(S,⊤)] s) ij =
          (q.appLE ⊤ (f ⁻¹ᵁ (Ui ij.1 ⊓ Ui ij.2)) (by simp)).hom d •
            pullbackLocalSection f (s ij : Γ(M,Ui ij.1 ⊓ Ui ij.2)) := by
  classical
  let f := CategoryTheory.Limits.pullback.fst p g
  let q := CategoryTheory.Limits.pullback.snd p g
  let P := (Scheme.Modules.pullback f).obj M
  let Ui := fun i => (U i).1
  let Oi := fun i => f ⁻¹ᵁ (U i).1
  let R := Γ(S,⊤)
  let D := Γ(T,⊤)
  letI : Algebra R D := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  have H0 (i : ι) :
      ∃ E : D ⊗[R] baseSections p M (Ui i) ≃ₗ[D] baseSections q P (Oi i),
        ∀ (d : D) (s : baseSections p M (Ui i)),
          E (d ⊗ₜ[R] s) = (q.appLE ⊤ (Oi i) (by simp)).hom d •
            pullbackLocalSection f (s : Γ(M,Ui i)) :=
    (IdentityChart.exists_canonical_affine_tensor_sections p g M (U i) (η i) (hη i)).2
  choose E hE using H0
  let Uij (ij : ι × ι) : X.affineOpens :=
    ⟨Ui ij.1 ⊓ Ui ij.2, haff ij.1 ij.2⟩
  let ηij (ij : ι × ι) : Γ(M,(Uij ij).1) :=
    M.presheaf.map (homOfLE (show (Uij ij).1 ≤ Ui ij.1 from inf_le_left)).op (η ij.1)
  have hηij (ij : ι × ι) : IsFrameOn (ηij ij) (Uij ij).1 :=
    ((hη ij.1).map (homOfLE inf_le_left)).mono inf_le_left
  have H1 (ij : ι × ι) :
      ∃ E' : D ⊗[R] baseSections p M (Ui ij.1 ⊓ Ui ij.2) ≃ₗ[D]
          baseSections q P (Oi ij.1 ⊓ Oi ij.2),
        ∀ (d : D) (s : baseSections p M (Ui ij.1 ⊓ Ui ij.2)),
          E' (d ⊗ₜ[R] s) =
            (q.appLE ⊤ (f ⁻¹ᵁ (Ui ij.1 ⊓ Ui ij.2)) (by simp)).hom d •
              pullbackLocalSection f (s : Γ(M,Ui ij.1 ⊓ Ui ij.2)) := by
    exact (IdentityChart.exists_canonical_affine_tensor_sections p g M
      (Uij ij) (ηij ij) (hηij ij)).2
  choose E' hE' using H1
  have hleft (ij : ι × ι) :
      (E' ij).toLinearMap.comp ((restrict p M
        (show Ui ij.1 ⊓ Ui ij.2 ≤ Ui ij.1 from inf_le_left)).baseChange D) =
      (restrict q P (show Oi ij.1 ⊓ Oi ij.2 ≤ Oi ij.1 from inf_le_left)).comp
        (E ij.1).toLinearMap := by
    apply tensorChart_sections_restriction_compatible p g f q M
      inf_le_left inf_le_left le_rfl le_rfl (E ij.1) (E' ij)
    · intro d s
      simpa only [Oi, homOfLE_refl, op_id, ((Scheme.Modules.pullback f).obj M).presheaf.map_id, ConcreteCategory.id_apply] using! hE ij.1 d s
    · intro d s
      change E' ij (d ⊗ₜ[R] s) =
        (q.appLE ⊤ (f ⁻¹ᵁ (Ui ij.1 ⊓ Ui ij.2)) (by simp)).hom d •
          P.presheaf.map (𝟙 (Opposite.op (f ⁻¹ᵁ (Ui ij.1 ⊓ Ui ij.2))))
            (pullbackLocalSection f (s : Γ(M,Ui ij.1 ⊓ Ui ij.2)))
      rw [P.presheaf.map_id]
      exact hE' ij d s
  have hright (ij : ι × ι) :
      (E' ij).toLinearMap.comp ((restrict p M
        (show Ui ij.1 ⊓ Ui ij.2 ≤ Ui ij.2 from inf_le_right)).baseChange D) =
      (restrict q P (show Oi ij.1 ⊓ Oi ij.2 ≤ Oi ij.2 from inf_le_right)).comp
        (E ij.2).toLinearMap := by
    apply tensorChart_sections_restriction_compatible p g f q M
      inf_le_right inf_le_right le_rfl le_rfl (E ij.2) (E' ij)
    · intro d s
      simpa only [Oi, homOfLE_refl, op_id, ((Scheme.Modules.pullback f).obj M).presheaf.map_id, ConcreteCategory.id_apply] using! hE ij.2 d s
    · intro d s
      change E' ij (d ⊗ₜ[R] s) =
        (q.appLE ⊤ (f ⁻¹ᵁ (Ui ij.1 ⊓ Ui ij.2)) (by simp)).hom d •
          P.presheaf.map (𝟙 (Opposite.op (f ⁻¹ᵁ (Ui ij.1 ⊓ Ui ij.2))))
            (pullbackLocalSection f (s : Γ(M,Ui ij.1 ⊓ Ui ij.2)))
      rw [P.presheaf.map_id]
      exact hE' ij d s
  let E0 : D ⊗[R] C0 p M Ui ≃ₗ[D] C0 q P Oi :=
    (TensorProduct.piRight R D D (fun i => baseSections p M (Ui i))).trans
      (LinearEquiv.piCongrRight E)
  let E1 : D ⊗[R] C1 p M Ui ≃ₗ[D] C1 q P Oi :=
    (TensorProduct.piRight R D D
      (fun ij : ι × ι => baseSections p M (Ui ij.1 ⊓ Ui ij.2))).trans
      (LinearEquiv.piCongrRight E')
  have hE0 (d : D) (s : C0 p M Ui) (i : ι) :
      E0 (d ⊗ₜ[R] s) i = E i (d ⊗ₜ[R] s i) := by
    simp only [E0, LinearEquiv.trans_apply, TensorProduct.piRight_apply,
      TensorProduct.piRightHom_tmul, LinearEquiv.piCongrRight_apply]
  have hE1 (d : D) (s : C1 p M Ui) (ij : ι × ι) :
      E1 (d ⊗ₜ[R] s) ij = E' ij (d ⊗ₜ[R] s ij) := by
    simp only [E1, LinearEquiv.trans_apply, TensorProduct.piRight_apply,
      TensorProduct.piRightHom_tmul, LinearEquiv.piCongrRight_apply]
  refine ⟨E0,E1,?_,fun d s i => (hE0 d s i).trans (hE i d (s i)),
    fun d s ij => (hE1 d s ij).trans (hE' ij d (s ij))⟩
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul d s =>
    apply funext
    intro ij
    change E1 ((differential p M Ui).baseChange D (d ⊗ₜ[R] s)) ij =
      differential q P Oi (E0 (d ⊗ₜ[R] s)) ij
    rw [LinearMap.baseChange_tmul,hE1]
    change E' ij (d ⊗ₜ[R]
        (restrict p M inf_le_left (s ij.1) - restrict p M inf_le_right (s ij.2))) =
      restrict q P inf_le_left (E0 (d ⊗ₜ[R] s) ij.1) -
        restrict q P inf_le_right (E0 (d ⊗ₜ[R] s) ij.2)
    rw [TensorProduct.tmul_sub,map_sub,hE0,hE0]
    have hl := LinearMap.congr_fun (hleft ij) (d ⊗ₜ[R] s ij.1)
    have hr := LinearMap.congr_fun (hright ij) (d ⊗ₜ[R] s ij.2)
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_coe] at hl hr
    exact congrArg₂ (fun a b => a - b) hl hr

end VasiuICM.ActualCech
#print axioms VasiuICM.ActualCech.exists_finite_framed_tensor_square_readback
