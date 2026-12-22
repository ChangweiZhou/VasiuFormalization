import Mathlib.RingTheory.Flat.Basic

/-! The coefficient H0 extension step for an
augmented Cech complex. C0 and C1 must genuinely be flat; there is NO H1=0
or surjectivity-of-differential hypothesis. The augmentation is literally
n ↦ c ⊗ n, so no abstract comparison map is supplied. -/
noncomputable section
universe u
open scoped TensorProduct
namespace VasiuICM
variable {R C0 C1 : Type u} [CommRing R]
    [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]

abbrev coefficientAugmentation (c : C0) (N : Type u) [AddCommGroup N] [Module R N] :
    N →ₗ[R] C0 ⊗[R] N := TensorProduct.mk R C0 N c

def CoefficientH0Exact (c : C0) (δ : C0 →ₗ[R] C1)
    (N : Type u) [AddCommGroup N] [Module R N] : Prop :=
  Function.Injective (coefficientAugmentation (R := R) c N) ∧
    Function.Exact (coefficientAugmentation (R := R) c N) (δ.rTensor N)

lemma coefficientDifferential_naturality (δ : C0 →ₗ[R] C1)
    {N N' : Type u} [AddCommGroup N] [Module R N]
    [AddCommGroup N'] [Module R N'] (f : N →ₗ[R] N') (x : C0 ⊗[R] N) :
    δ.rTensor N' (f.lTensor C0 x) = f.lTensor C1 (δ.rTensor N x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add a b ha hb => simp [ha,hb]

/-- Extension stability of the actual tensor-augmentation H0 assertion. -/
theorem coefficientH0Exact_of_shortExact
    [Module.Flat R C0] [Module.Flat R C1]
    (c : C0) (δ : C0 →ₗ[R] C1) (hc : δ c = 0)
    {N1 N2 N3 : Type u}
    [AddCommGroup N1] [Module R N1] [AddCommGroup N2] [Module R N2]
    [AddCommGroup N3] [Module R N3]
    (f : N1 →ₗ[R] N2) (g : N2 →ₗ[R] N3)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (h1 : CoefficientH0Exact c δ N1) (h3 : CoefficientH0Exact c δ N3) :
    CoefficientH0Exact c δ N2 := by
  let a1 := coefficientAugmentation (R := R) c N1
  let a2 := coefficientAugmentation (R := R) c N2
  let a3 := coefficientAugmentation (R := R) c N3
  have hrow : Function.Exact (f.lTensor C0) (g.lTensor C0) :=
    Module.Flat.lTensor_exact C0 hfg
  have hf0 : Function.Injective (f.lTensor C0) :=
    Module.Flat.lTensor_preserves_injective_linearMap f hf
  have hf1 : Function.Injective (f.lTensor C1) :=
    Module.Flat.lTensor_preserves_injective_linearMap f hf
  have haf (n : N1) : f.lTensor C0 (a1 n) = a2 (f n) := by
    rfl
  have hag (n : N2) : g.lTensor C0 (a2 n) = a3 (g n) := by
    rfl
  have hzero (n : N2) (hn : a2 n = 0) : n = 0 := by
    have hgn : g n = 0 := h3.1 (by rw [← hag,hn,map_zero,map_zero])
    obtain ⟨m,hm⟩ := (hfg n).mp hgn
    have ham : a1 m = 0 := hf0 (by rw [haf,hm,hn,map_zero])
    have hm0 : m = 0 := h1.1 (ham.trans (map_zero a1).symm)
    simpa only [hm0,map_zero] using! hm.symm
  constructor
  · intro x y hxy
    apply sub_eq_zero.mp
    apply hzero
    rw [map_sub,hxy,sub_self]
  · intro z
    constructor
    · intro hz
      have hgcycle : δ.rTensor N3 (g.lTensor C0 z) = 0 := by
        rw [coefficientDifferential_naturality,hz,map_zero]
      obtain ⟨n3,hn3⟩ := (h3.2 (g.lTensor C0 z)).mp hgcycle
      obtain ⟨n2,hn2⟩ := hg n3
      have hw : g.lTensor C0 (z - a2 n2) = 0 := by
        rw [map_sub,hag,hn2,hn3,sub_self]
      obtain ⟨w,hw⟩ := (hrow (z - a2 n2)).mp hw
      have hwcycle : δ.rTensor N1 w = 0 := by
        apply hf1
        rw [map_zero, ← coefficientDifferential_naturality,hw,map_sub,hz]
        simp only [a2,coefficientAugmentation,TensorProduct.mk_apply,
          LinearMap.rTensor_tmul,hc,TensorProduct.zero_tmul,sub_zero]
      obtain ⟨n1,hn1⟩ := (h1.2 w).mp hwcycle
      refine ⟨f n1 + n2,?_⟩
      change a2 (f n1 + n2) = z
      rw [map_add,← haf,hn1,hw,sub_add_cancel]
    · rintro ⟨n,rfl⟩
      simp only [coefficientAugmentation,TensorProduct.mk_apply,
        LinearMap.rTensor_tmul,hc,TensorProduct.zero_tmul]

end VasiuICM
#print axioms VasiuICM.coefficientDifferential_naturality
#print axioms VasiuICM.coefficientH0Exact_of_shortExact
