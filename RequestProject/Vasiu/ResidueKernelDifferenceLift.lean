import RequestProject.Vasiu.ResidueKernelDualSeparation

/-! The literal first-minus-second lifting receiver for a pair of restriction
maps. Its dual representation premise is kept explicit for geometric discharge. -/
noncomputable section
universe u v w z
namespace VasiuICM
variable {K : Type u} [Field K]
  {U : Type v} [AddCommGroup U] [Module K U]
  {V : Type w} [AddCommGroup V] [Module K V]
  {W : Type z} [AddCommGroup W] [Module K W]

 theorem exists_difference_of_residue_zero
    (f : U →ₗ[K] V) (g : W →ₗ[K] V) (R : V →ₗ[K] K)
    (hdual : ∀ L : V →ₗ[K] K,
      (∀ a : U, L (f a) = 0) → (∀ b : W, L (g b) = 0) →
      ∃ k : K, L = k • R)
    (c : V) (hc : R c = 0) :
    ∃ a : U, ∃ b : W, f a - g b = c := by
  have hker : LinearMap.ker R ≤ LinearMap.range f ⊔ LinearMap.range g := by
    apply ker_le_of_annihilating_duals_are_multiples R
    intro L hL
    apply hdual L
    · intro a
      exact hL (f a) ((show LinearMap.range f ≤ LinearMap.range f ⊔ LinearMap.range g from le_sup_left)
        (show f a ∈ LinearMap.range f from ⟨a,rfl⟩))
    · intro b
      exact hL (g b) ((show LinearMap.range g ≤ LinearMap.range f ⊔ LinearMap.range g from le_sup_right)
        (show g b ∈ LinearMap.range g from ⟨b,rfl⟩))
  have hmem := hker hc
  obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  refine ⟨a,-b,?_⟩
  simpa only [map_neg,sub_neg_eq_add] using! hxy

end VasiuICM
#print axioms VasiuICM.exists_difference_of_residue_zero
