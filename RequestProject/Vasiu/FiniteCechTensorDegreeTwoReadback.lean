-- UNCOMPILED CANDIDATE. Reproduces checked degree-two producer, exposing both readbacks.
import RequestProject.Vasiu.FiniteCechTensorSquareReadback
import RequestProject.Vasiu.ActualCechH1Exact

/-! Actual simultaneous C0/C1/C2 tensor
comparison. E1 readback is obtained from the reproduced checked producer;
triple charts and E2 are produced canonically, and both differential squares
are proved. No flatness, cohomology, or tensor exactness is assumed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.ActualCech
open Scheme.Modules ArithCoh.SheafCoh
variable {X S T : Scheme.{u}} [IsAffine S] [IsAffine T]
    {ι : Type u} [Fintype ι]

theorem exists_finite_framed_tensor_degreeTwo_readback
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
    ∃ (E0 : Γ(T,⊤) ⊗[Γ(S,⊤)] C0 p M Ui ≃ₗ[Γ(T,⊤)] C0 q P Oi)
      (E1 : Γ(T,⊤) ⊗[Γ(S,⊤)] C1 p M Ui ≃ₗ[Γ(T,⊤)] C1 q P Oi)
      (E2 : Γ(T,⊤) ⊗[Γ(S,⊤)] C2 p M Ui ≃ₗ[Γ(T,⊤)] C2 q P Oi),
      E1.toLinearMap.comp ((differential p M Ui).baseChange Γ(T,⊤)) =
        (differential q P Oi).comp E0.toLinearMap ∧
      E2.toLinearMap.comp ((differentialOne p M Ui).baseChange Γ(T,⊤)) =
        (differentialOne q P Oi).comp E1.toLinearMap ∧
      (∀ (d : Γ(T,⊤)) (s : C1 p M Ui) (ij : ι × ι),
        E1 (d ⊗ₜ[Γ(S,⊤)] s) ij =
          (q.appLE ⊤ (f ⁻¹ᵁ (Ui ij.1 ⊓ Ui ij.2)) (by simp)).hom d •
            pullbackLocalSection f (s ij : Γ(M,Ui ij.1 ⊓ Ui ij.2))) ∧
      (∀ (d : Γ(T,⊤)) (s : C2 p M Ui) (ijk : ι × ι × ι),
        E2 (d ⊗ₜ[Γ(S,⊤)] s) ijk =
          (q.appLE ⊤ (f ⁻¹ᵁ ((Ui ijk.1 ⊓ Ui ijk.2.1) ⊓ Ui ijk.2.2))
            (by simp)).hom d •
            pullbackLocalSection f
              (s ijk : Γ(M,(Ui ijk.1 ⊓ Ui ijk.2.1) ⊓ Ui ijk.2.2))) := by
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
  obtain ⟨E0,E1,hcomm0,hE0,hE1⟩ :=
    exists_finite_framed_tensor_square_readback p g M U η hη haff
  let Uijk (ijk : ι × ι × ι) : X.affineOpens :=
    ⟨(Ui ijk.1 ⊓ Ui ijk.2.1) ⊓ Ui ijk.2.2,haff3 ijk.1 ijk.2.1 ijk.2.2⟩
  let ηijk (ijk : ι × ι × ι) : Γ(M,(Uijk ijk).1) :=
    M.presheaf.map (homOfLE
      (show (Uijk ijk).1 ≤ Ui ijk.1 from inf_le_left.trans inf_le_left)).op (η ijk.1)
  have hηijk (ijk : ι × ι × ι) : IsFrameOn (ηijk ijk) (Uijk ijk).1 :=
    ((hη ijk.1).map (homOfLE (inf_le_left.trans inf_le_left))).mono
      (inf_le_left.trans inf_le_left)
  have H2 (ijk : ι × ι × ι) :
      ∃ E : D ⊗[R] baseSections p M (Uijk ijk).1 ≃ₗ[D]
          baseSections q P ((Oi ijk.1 ⊓ Oi ijk.2.1) ⊓ Oi ijk.2.2),
        ∀ (d : D) (s : baseSections p M (Uijk ijk).1),
          E (d ⊗ₜ[R] s) =
            (q.appLE ⊤ (f ⁻¹ᵁ (Uijk ijk).1) (by simp)).hom d •
              pullbackLocalSection f (s : Γ(M,(Uijk ijk).1)) := by
    exact (IdentityChart.exists_canonical_affine_tensor_sections p g M
      (Uijk ijk) (ηijk ijk) (hηijk ijk)).2
  choose E' hE' using H2
  let E2 : D ⊗[R] C2 p M Ui ≃ₗ[D] C2 q P Oi :=
    (TensorProduct.piRight R D D
      (fun ijk : ι × ι × ι => baseSections p M (Uijk ijk).1)).trans
      (LinearEquiv.piCongrRight E')
  have hE2 (d : D) (s : C2 p M Ui) (ijk : ι × ι × ι) :
      E2 (d ⊗ₜ[R] s) ijk =
        (q.appLE ⊤ (f ⁻¹ᵁ (Uijk ijk).1) (by simp)).hom d •
          pullbackLocalSection f (s ijk : Γ(M,(Uijk ijk).1)) := by
    have h : E2 (d ⊗ₜ[R] s) ijk = E' ijk (d ⊗ₜ[R] s ijk) := by
      rfl
    exact h.trans (hE' ijk d (s ijk))
  have hres {V W : X.Opens} (h : W ≤ V) (d : D) (s : Γ(M,V)) :
      P.presheaf.map (homOfLE (f.preimage_mono h)).op
        ((q.appLE ⊤ (f ⁻¹ᵁ V) (by simp)).hom d • pullbackLocalSection f s) =
      (q.appLE ⊤ (f ⁻¹ᵁ W) (by simp)).hom d •
        pullbackLocalSection f (M.presheaf.map (homOfLE h).op s) := by
    simpa only [homOfLE_refl,op_id,
      ((Scheme.Modules.pullback f).obj M).presheaf.map_id,ConcreteCategory.id_apply] using
      tensorChart_pureSection_restrict f q M ⊤ h (f.preimage_mono h)
        le_rfl le_rfl (by simp) (by simp) d s
  refine ⟨E0,E1,E2,hcomm0,?_,hE1,fun d s ijk => hE2 d s ijk⟩
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul d s =>
    funext ijk
    let i := ijk.1
    let j := ijk.2.1
    let k := ijk.2.2
    change E2 ((differentialOne p M Ui).baseChange D (d ⊗ₜ[R] s)) ijk =
      differentialOne q P Oi (E1 (d ⊗ₜ[R] s)) ijk
    rw [LinearMap.baseChange_tmul,hE2]
    change (q.appLE ⊤ (f ⁻¹ᵁ ((Ui i ⊓ Ui j) ⊓ Ui k)) (by simp)).hom d •
        pullbackLocalSection f
          (M.presheaf.map (homOfLE (triple_le₁₂ Ui i j k)).op (s (i,j)) +
            M.presheaf.map (homOfLE (triple_le₂₃ Ui i j k)).op (s (j,k)) -
            M.presheaf.map (homOfLE (triple_le₁₃ Ui i j k)).op (s (i,k))) =
      P.presheaf.map (homOfLE (triple_le₁₂ Oi i j k)).op (E1 (d ⊗ₜ[R] s) (i,j)) +
        P.presheaf.map (homOfLE (triple_le₂₃ Oi i j k)).op (E1 (d ⊗ₜ[R] s) (j,k)) -
        P.presheaf.map (homOfLE (triple_le₁₃ Oi i j k)).op (E1 (d ⊗ₜ[R] s) (i,k))
    rw [hE1,hE1,hE1]
    have h12 := hres (triple_le₁₂ Ui i j k) d (s (i,j))
    have h23 := hres (triple_le₂₃ Ui i j k) d (s (j,k))
    have h13 := hres (triple_le₁₃ Ui i j k) d (s (i,k))
    have hh := congrArg₂ (fun a b => a - b)
      (congrArg₂ (fun a b => a + b) h12 h23) h13
    refine Eq.trans ?_ hh.symm
    rw [pullbackLocalSection_sub,pullbackLocalSection_add,smul_sub,smul_add]

end VasiuICM.ActualCech
#print axioms VasiuICM.ActualCech.exists_finite_framed_tensor_degreeTwo_readback
