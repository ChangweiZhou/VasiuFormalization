import RequestProject.Reuse.TensorIdealRange
noncomputable section
open TensorProduct
namespace VasiuICM
universe uR uS uB uP uV
variable (R : Type uR) (S : Type uS) (B : Type uB)
  [CommRing R] [CommRing S] [CommRing B] [Algebra R S] [Algebra R B]
  (c : S →ₐ[R] B)
  (P : Type uP) [AddCommGroup P] [Module R P]
  (V : Type uV) [AddCommGroup V] [Module R V]
  (d : P →ₗ[R] V)
/-- Literal tensor reduction; the coefficient square is the algebra-hom compatibility of c. -/
def tensorSurjectiveReduction : (S ⊗[R] P) →ₛₗ[c.toRingHom] (B ⊗[R] V) where
  toFun := TensorProduct.map c.toLinearMap d
  map_add' := (TensorProduct.map c.toLinearMap d).map_add
  map_smul' s z := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | tmul t x =>
      simp only [TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.map_tmul,
        AlgHom.toLinearMap_apply, map_mul]
      rfl
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]

theorem tensorSurjectiveReduction_tmul (s : S) (x : P) :
    tensorSurjectiveReduction R S B c P V d (s ⊗ₜ[R] x) =
      c s ⊗ₜ[R] d x := rfl

theorem tensorSurjectiveReduction_surjective (hc : Function.Surjective c)
    (hd : Function.Surjective d) :
    Function.Surjective (tensorSurjectiveReduction R S B c P V d) :=
  TensorProduct.map_surjective hc hd

/-- The actual enlarged submodule, not a replacement defined as the kernel. -/
theorem tensorSurjectiveReduction_kernel (hc : Function.Surjective c)
    (hd : Function.Surjective d) (Q : Submodule R P) (hQ : Q = LinearMap.ker d) :
    LinearMap.range (Q.subtype.baseChange S) ⊔
      RingHom.ker c.toRingHom • (⊤ : Submodule S (S ⊗[R] P)) =
    LinearMap.ker (tensorSurjectiveReduction R S B c P V d) := by
  subst Q
  have hker := TensorProduct.map_ker
    (g := c.toLinearMap) (g' := d)
    c.toLinearMap.exact_subtype_ker_map hc d.exact_subtype_ker_map hd
  have hrange : LinearMap.range ((LinearMap.ker c.toLinearMap).subtype.rTensor P) =
      (RingHom.ker c.toRingHom • (⊤ : Submodule S (S ⊗[R] P))).restrictScalars R :=
    tensorIdealRange R S P (RingHom.ker c.toRingHom)
  rw [hrange] at hker
  ext z
  change z ∈ LinearMap.range ((LinearMap.ker d).subtype.baseChange S) ⊔
    RingHom.ker c.toRingHom • (⊤ : Submodule S (S ⊗[R] P)) ↔
    TensorProduct.map c.toLinearMap d z = 0
  rw [← LinearMap.mem_ker, hker]
  simp only [Submodule.mem_sup, LinearMap.mem_range]
  rfl
end VasiuICM
