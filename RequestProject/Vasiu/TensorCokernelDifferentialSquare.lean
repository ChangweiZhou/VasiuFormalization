import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Isomorphisms

/-! Pure right-exact algebra: compatible degreewise
base-change equivalences descend to a cokernel equivalence and its next
map. The next maps are literal lifts through quotient maps. No flatness,
cohomological exactness, or finite-complex assumption. -/
noncomputable section
open scoped TensorProduct
namespace VasiuICM
variable {R D C0 C1 C2 K0 K1 K2 : Type*}
  [CommRing R] [CommRing D] [Algebra R D]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  [AddCommGroup C2] [Module R C2]
  [AddCommGroup K0] [Module D K0] [AddCommGroup K1] [Module D K1]
  [AddCommGroup K2] [Module D K2]

theorem exists_tensor_cokernel_differential_square
    (δ : C0 →ₗ[R] C1) (ε : C1 →ₗ[R] C2)
    (δ' : K0 →ₗ[D] K1) (ε' : K1 →ₗ[D] K2)
    (b : (C1 ⧸ LinearMap.range δ) →ₗ[R] C2)
    (b' : (K1 ⧸ LinearMap.range δ') →ₗ[D] K2)
    (hb : b.comp (LinearMap.range δ).mkQ = ε)
    (hb' : b'.comp (LinearMap.range δ').mkQ = ε')
    (E0 : D ⊗[R] C0 ≃ₗ[D] K0) (E1 : D ⊗[R] C1 ≃ₗ[D] K1)
    (E2 : D ⊗[R] C2 ≃ₗ[D] K2)
    (h0 : E1.toLinearMap.comp (δ.baseChange D) = δ'.comp E0.toLinearMap)
    (h1 : E2.toLinearMap.comp (ε.baseChange D) = ε'.comp E1.toLinearMap) :
    ∃ EQ : D ⊗[R] (C1 ⧸ LinearMap.range δ) ≃ₗ[D] (K1 ⧸ LinearMap.range δ'),
      E2.toLinearMap.comp (b.baseChange D) = b'.comp EQ.toLinearMap ∧
      ∀ (d : D) (c : C1), EQ (d ⊗ₜ[R] (LinearMap.range δ).mkQ c) =
        (LinearMap.range δ').mkQ (E1 (d ⊗ₜ[R] c)) := by
  let H := (LinearMap.range δ).mkQ.baseChange D
  have hsurj : Function.Surjective H :=
    LinearMap.lTensor_surjective D (Submodule.mkQ_surjective (LinearMap.range δ))
  have hex : Function.Exact (δ.baseChange D) H :=
    lTensor_exact D (LinearMap.exact_map_mkQ_range δ)
      (Submodule.mkQ_surjective (LinearMap.range δ))
  have hker : LinearMap.range (δ.baseChange D) = LinearMap.ker H :=
    (LinearMap.exact_iff.mp hex).symm
  let TQ : ((D ⊗[R] C1) ⧸ LinearMap.range (δ.baseChange D)) ≃ₗ[D]
      D ⊗[R] (C1 ⧸ LinearMap.range δ) :=
    (Submodule.quotEquivOfEq _ _ hker).trans (H.quotKerEquivOfSurjective hsurj)
  have hc x := LinearMap.congr_fun h0 x
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe] at hc
  have hrange : (LinearMap.range (δ.baseChange D)).map E1.toLinearMap =
      LinearMap.range δ' := by
    ext y
    constructor
    · rintro ⟨_,⟨a,rfl⟩,ha⟩
      exact ⟨E0 a,(hc a).symm.trans ha⟩
    · rintro ⟨a,rfl⟩
      refine ⟨(δ.baseChange D) (E0.symm a),⟨E0.symm a,rfl⟩,?_⟩
      exact (hc (E0.symm a)).trans (congrArg δ' (E0.apply_symm_apply a))
  let QT := Submodule.Quotient.equiv (LinearMap.range (δ.baseChange D))
    (LinearMap.range δ') E1 hrange
  let EQ := TQ.symm.trans QT
  have hEQ (x : D ⊗[R] C1) : EQ (H x) = (LinearMap.range δ').mkQ (E1 x) := by
    have ht : TQ.symm (H x) = (LinearMap.range (δ.baseChange D)).mkQ x := by
      apply TQ.injective
      rw [TQ.apply_symm_apply]
      rfl
    change QT (TQ.symm (H x)) = _
    rw [ht]
    rfl
  refine ⟨EQ,?_,fun d c => hEQ (d ⊗ₜ[R] c)⟩
  have hbc : (b.baseChange D).comp H = ε.baseChange D := by
    change (b.baseChange D).comp ((LinearMap.range δ).mkQ.baseChange D) = _
    rw [← LinearMap.baseChange_comp,hb]
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := hsurj x
  change E2 (b.baseChange D (H y)) = b' (EQ (H y))
  rw [hEQ]
  exact (congrArg E2 (LinearMap.congr_fun hbc y)).trans
    ((LinearMap.congr_fun h1 y).trans (LinearMap.congr_fun hb' (E1 y)).symm)

end VasiuICM
#print axioms VasiuICM.exists_tensor_cokernel_differential_square
