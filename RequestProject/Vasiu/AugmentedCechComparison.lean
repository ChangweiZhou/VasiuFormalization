import RequestProject.Vasiu.AugmentedCechCoefficientExtension

/-! Transport literal coefficient H0 exactness through a commuting comparison.
The augmentation equation is explicit; no kernel isomorphism is assumed. -/
noncomputable section
universe u
open scoped TensorProduct
namespace VasiuICM
variable {R C0 C1 N K0 K1 : Type u} [CommRing R]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  [AddCommGroup N] [Module R N] [AddCommGroup K0] [Module R K0]
  [AddCommGroup K1] [Module R K1]

theorem coefficientH0Exact_of_comparison
    (c : C0) (δ : C0 →ₗ[R] C1) (a : N →ₗ[R] K0) (d : K0 →ₗ[R] K1)
    (E0 : C0 ⊗[R] N ≃ₗ[R] K0) (E1 : C1 ⊗[R] N ≃ₗ[R] K1)
    (ha : ∀ n, E0 (c ⊗ₜ[R] n) = a n)
    (hd : ∀ z, E1 (δ.rTensor N z) = d (E0 z))
    (hinj : Function.Injective a) (hex : Function.Exact a d) :
    CoefficientH0Exact c δ N := by
  constructor
  · intro x y h
    apply hinj
    rw [← ha, ← ha]
    exact congrArg E0 h
  · intro z
    constructor
    · intro hz
      have hdz : d (E0 z) = 0 := by rw [← hd,hz,map_zero]
      obtain ⟨n,hn⟩ := (hex (E0 z)).mp hdz
      refine ⟨n,E0.injective ?_⟩
      exact (ha n).trans hn
    · rintro ⟨n,rfl⟩
      apply E1.injective
      rw [map_zero,hd]
      change d (E0 (c ⊗ₜ[R] n)) = 0
      rw [ha]
      exact (hex (a n)).mpr ⟨n,rfl⟩
end VasiuICM
#print axioms VasiuICM.coefficientH0Exact_of_comparison
