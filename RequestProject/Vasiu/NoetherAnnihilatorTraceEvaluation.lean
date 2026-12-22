import RequestProject.Vasiu.TensorCoinducedDual
import RequestProject.Vasiu.CoinducedTraceBasis
import Mathlib.RingTheory.Kaehler.Basic

/-! The diagonal annihilator, not arbitrary tensors, identifies with the
B-linear coinduced dual. On that annihilator μ is evaluation at actual trace. -/
noncomputable section
open TensorProduct
universe v
namespace VasiuICM
variable {P B : Type*} [CommRing P] [CommRing B] [Algebra P B]
  {ι : Type v} [Fintype ι] [DecidableEq ι]

theorem tensor_mem_diagonal_annihilator_iff (z : B ⊗[P] B) :
    z ∈ (KaehlerDifferential.ideal P B).annihilator ↔
      ∀ a : B, (a ⊗ₜ[P] 1)*z = (1 ⊗ₜ[P] a)*z := by
  constructor
  · intro hz a
    have h := Submodule.mem_annihilator.mp hz
      (1 ⊗ₜ[P] a - a ⊗ₜ[P] 1)
      (KaehlerDifferential.one_smul_sub_smul_one_mem_ideal P a)
    change z*(1 ⊗ₜ[P] a - a ⊗ₜ[P] 1) = 0 at h
    rw [mul_sub,sub_eq_zero] at h
    simpa only [mul_comm] using! h.symm
  · intro h
    rw [← KaehlerDifferential.span_range_eq_ideal]
    change z ∈ (Submodule.span (B ⊗[P] B)
      (Set.range fun a : B => 1 ⊗ₜ[P] a - a ⊗ₜ[P] 1)).annihilator
    rw [Submodule.mem_annihilator_span]
    rintro ⟨_,a,rfl⟩
    change z*(1 ⊗ₜ[P] a - a ⊗ₜ[P] 1) = 0
    rw [mul_sub,sub_eq_zero]
    simpa only [mul_comm] using! (h a).symm

theorem tensor_mem_annihilator_iff_coinduced_linear
    (b : Module.Basis ι P B) (z : B ⊗[P] B) :
    z ∈ (KaehlerDifferential.ideal P B).annihilator ↔
      ∀ (a : B) (φ : CoHom P B P),
        tensorCoinducedDual z (a • φ) = a * tensorCoinducedDual z φ := by
  rw [tensor_mem_diagonal_annihilator_iff]
  constructor
  · intro hz a φ
    rw [← tensorCoinducedDual_left_mul,hz a,tensorCoinducedDual_right_mul]
  · intro h a
    apply (tensorCoinducedDual_bijective b).injective
    apply LinearMap.ext
    intro φ
    rw [tensorCoinducedDual_left_mul,tensorCoinducedDual_right_mul,h]

def diagonalAnnihilatorCoinducedHom (b : Module.Basis ι P B) (z : B ⊗[P] B)
    (hz : z ∈ (KaehlerDifferential.ideal P B).annihilator) :
    CoHom P B P →ₗ[B] B :=
  { toFun := tensorCoinducedDual z
    map_add' := (tensorCoinducedDual z).map_add
    map_smul' := fun a φ => (tensor_mem_annihilator_iff_coinduced_linear b z).mp hz a φ }

theorem diagonal_annihilator_mul_eq_trace_evaluation
    (b : Module.Basis ι P B) (z : B ⊗[P] B)
    (hz : z ∈ (KaehlerDifferential.ideal P B).annihilator) :
    Algebra.TensorProduct.lmul' P z =
      tensorCoinducedDual z (CoHom.of (Algebra.trace P B)) := by
  exact (tensorCoinducedDual_mul_eq_basis_sum b z).trans
    (coinduced_linearMap_trace b (diagonalAnnihilatorCoinducedHom b z hz)).symm

theorem coinducedHom_exists_diagonal_annihilator
    (b : Module.Basis ι P B) (F : CoHom P B P →ₗ[B] B) :
    ∃ z : B ⊗[P] B,
      z ∈ (KaehlerDifferential.ideal P B).annihilator ∧
      (∀ φ : CoHom P B P, tensorCoinducedDual z φ = F φ) ∧
      Algebra.TensorProduct.lmul' P z = F (CoHom.of (Algebra.trace P B)) := by
  obtain ⟨z,hz⟩ := (tensorCoinducedDual_bijective b).surjective (F.restrictScalars P)
  have happ : ∀ φ : CoHom P B P, tensorCoinducedDual z φ = F φ :=
    fun φ => LinearMap.congr_fun hz φ
  have hmem : z ∈ (KaehlerDifferential.ideal P B).annihilator := by
    apply (tensor_mem_annihilator_iff_coinduced_linear b z).mpr
    intro a φ
    rw [happ,happ]
    exact F.map_smul a φ
  exact ⟨z,hmem,happ,(diagonal_annihilator_mul_eq_trace_evaluation b z hmem).trans (happ _)⟩

end VasiuICM
#print axioms VasiuICM.diagonal_annihilator_mul_eq_trace_evaluation
#print axioms VasiuICM.coinducedHom_exists_diagonal_annihilator

