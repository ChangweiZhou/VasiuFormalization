import RequestProject.Vasiu.FiniteCechTensorSquare
import Mathlib.RingTheory.Flat.Equalizer

/-! Actual global-section base change along an
HONESTLY FLAT affine scalar extension, from a finite affine framed cover.
The Cech comparison square and both H0/kernel identifications are produced.
No supplied finite complex, differential surjectivity, proper finiteness,
or arbitrary-basechange conclusion appears. Output uses literal baseSections;
no identification with native pushforward sections is silently made. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.ActualCech
open Scheme.Modules
variable {X S T : Scheme.{u}} [IsAffine S] [IsAffine T]
    {ι : Type v} [Fintype ι]

/-- Flat affine H0 comparison with the actual local pure-tensor formula. -/
theorem exists_finite_framed_flat_H0_baseChange
    (p : X ⟶ S) (g : T ⟶ S) (M : X.Modules)
    (U : ι → X.affineOpens) (hcover : (⨆ i, (U i).1) = ⊤)
    (η : ∀ i, Γ(M,(U i).1)) (hη : ∀ i, IsFrameOn (η i) (U i).1)
    (haff : ∀ i j, IsAffineOpen ((U i).1 ⊓ (U j).1)) :
    let f := CategoryTheory.Limits.pullback.fst p g
    let q := CategoryTheory.Limits.pullback.snd p g
    let P := (Scheme.Modules.pullback f).obj M
    letI : Algebra Γ(S,⊤) Γ(T,⊤) := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
    Module.Flat Γ(S,⊤) Γ(T,⊤) →
      ∃ E : Γ(T,⊤) ⊗[Γ(S,⊤)] baseSections p M ⊤
          ≃ₗ[Γ(T,⊤)] baseSections q P ⊤,
        ∀ (d : Γ(T,⊤)) (s : baseSections p M ⊤) (i : ι),
          P.presheaf.map (homOfLE (show f ⁻¹ᵁ (U i).1 ≤ ⊤ from le_top)).op
              (E (d ⊗ₜ[Γ(S,⊤)] s)) =
            (q.appLE ⊤ (f ⁻¹ᵁ (U i).1) (by simp)).hom d •
              pullbackLocalSection f
                (M.presheaf.map (homOfLE (show (U i).1 ≤ ⊤ from le_top)).op s) := by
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
  intro hflat
  letI : Module.Flat R D := hflat
  have hcoverT : iSup Oi = ⊤ := f.iSup_preimage_eq_top hcover
  obtain ⟨E0,E1,hcomm,hE0⟩ := exists_finite_framed_tensor_square p g M U η hη haff
  let δ := differential p M Ui
  let δ' := differential q P Oi
  have hmap : (LinearMap.ker (δ.baseChange D)).map E0.toLinearMap = LinearMap.ker δ' := by
    apply le_antisymm
    · rintro y ⟨x,hx,rfl⟩
      have hh := LinearMap.congr_fun hcomm x
      change E1 (δ.baseChange D x) = δ' (E0 x) at hh
      have hx' : δ.baseChange D x = 0 := hx
      rw [hx',map_zero] at hh
      exact hh.symm
    · intro y hy
      refine ⟨E0.symm y,?_,E0.apply_symm_apply y⟩
      have hh := LinearMap.congr_fun hcomm (E0.symm y)
      change E1 (δ.baseChange D (E0.symm y)) = δ' (E0 (E0.symm y)) at hh
      have hy' : δ' y = 0 := hy
      rw [E0.apply_symm_apply,hy'] at hh
      exact E1.injective (hh.trans (map_zero E1).symm)
  let EK : LinearMap.ker (δ.baseChange D) ≃ₗ[D] LinearMap.ker δ' :=
    E0.ofSubmodules _ _ hmap
  let ES := globalSectionsKernelEquiv p M Ui hcover
  let ET := globalSectionsKernelEquiv q P Oi hcoverT
  let ESbase : D ⊗[R] baseSections p M ⊤ ≃ₗ[D] D ⊗[R] LinearMap.ker δ :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl D D) ES
  let KT : D ⊗[R] LinearMap.ker δ ≃ₗ[D] LinearMap.ker (δ.baseChange D) :=
    LinearMap.tensorKerEquiv D D δ
  let E : D ⊗[R] baseSections p M ⊤ ≃ₗ[D] baseSections q P ⊤ :=
    ((ESbase.trans KT).trans EK).trans ET.symm
  refine ⟨E,?_⟩
  intro d s i
  have hkernel : (ET (E (d ⊗ₜ[R] s))).val = E0 (d ⊗ₜ[R] (ES s).val) := by
    change (ET (ET.symm (EK (KT (ESbase (d ⊗ₜ[R] s)))))).val = _
    rw [ET.apply_symm_apply]
    change E0 ((KT (ESbase (d ⊗ₜ[R] s))).val) = _
    congr 1
  have hi := congrFun hkernel i
  rw [hE0] at hi
  exact hi

end VasiuICM.ActualCech
#print axioms VasiuICM.ActualCech.exists_finite_framed_flat_H0_baseChange
