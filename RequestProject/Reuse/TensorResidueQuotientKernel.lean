import RequestProject.Reuse.TensorIdealRange
noncomputable section
open TensorProduct
namespace VasiuICM
universe uR uS uA uP
variable (R : Type uR) (S : Type uS) (A : Type uA)
  [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra R A]
  (c : S →ₐ[R] A) (P : Type uP) [AddCommGroup P] [Module R P]
  (Q : Submodule R P) [Module A (P ⧸ Q)]
  (E : (A ⊗[R] (P ⧸ Q)) ≃ₗ[R] (P ⧸ Q))
  (hE : ∀ (a : A) (z : P ⧸ Q), E (a ⊗ₜ[R] z) = a • z)
/-- The literal tensor reduction, before promoting its target-coefficient semilinearity. -/
def tensorResidueQuotientLinear : (S ⊗[R] P) →ₗ[R] (P ⧸ Q) :=
  E.toLinearMap.comp (TensorProduct.map c.toLinearMap Q.mkQ)
include hE in
theorem tensorResidueQuotientLinear_tmul (s : S) (x : P) :
    tensorResidueQuotientLinear R S A c P Q E (s ⊗ₜ[R] x) = c s • Q.mkQ x := by
  exact hE (c s) (Q.mkQ x)
include hE in
def tensorResidueQuotientReduction : (S ⊗[R] P) →ₛₗ[c.toRingHom] (P ⧸ Q) where
  toFun := tensorResidueQuotientLinear R S A c P Q E
  map_add' := (tensorResidueQuotientLinear R S A c P Q E).map_add
  map_smul' s z := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | tmul t x =>
      simp only [TensorProduct.smul_tmul', smul_eq_mul,
        tensorResidueQuotientLinear_tmul R S A c P Q E hE, map_mul, mul_smul]
      rfl
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
include hE in
theorem tensorResidueQuotientReduction_tmul (s : S) (x : P) :
    tensorResidueQuotientReduction R S A c P Q E hE (s ⊗ₜ[R] x) = c s • Q.mkQ x :=
  tensorResidueQuotientLinear_tmul R S A c P Q E hE s x
include hE in
theorem tensorResidueQuotientReduction_surjective (hc : Function.Surjective c) :
    Function.Surjective (tensorResidueQuotientReduction R S A c P Q E hE) :=
  E.surjective.comp (TensorProduct.map_surjective hc Q.mkQ_surjective)
include hE in
/-- Actual enlarged Hodge equals the kernel as an S-submodule; no flatness is used. -/
theorem tensorResidueQuotientReduction_kernel (hc : Function.Surjective c) :
    LinearMap.range (Q.subtype.baseChange S) ⊔
      (RingHom.ker c.toRingHom) • (⊤ : Submodule S (S ⊗[R] P)) =
    LinearMap.ker (tensorResidueQuotientReduction R S A c P Q E hE) := by
  have hker := TensorProduct.map_ker
    (g := c.toLinearMap) (g' := Q.mkQ)
    c.toLinearMap.exact_subtype_ker_map hc
    (LinearMap.exact_subtype_mkQ Q) Q.mkQ_surjective
  have hrange : LinearMap.range ((LinearMap.ker c.toLinearMap).subtype.rTensor P) =
      ((RingHom.ker c.toRingHom) • (⊤ : Submodule S (S ⊗[R] P))).restrictScalars R :=
    tensorIdealRange R S P (RingHom.ker c.toRingHom)
  rw [hrange] at hker
  ext z
  have hz : tensorResidueQuotientReduction R S A c P Q E hE z = 0 ↔
      TensorProduct.map c.toLinearMap Q.mkQ z = 0 := by
    change E (TensorProduct.map c.toLinearMap Q.mkQ z) = 0 ↔ _
    exact E.map_eq_zero_iff
  change z ∈ LinearMap.range (Q.subtype.baseChange S) ⊔
    (RingHom.ker c.toRingHom) • (⊤ : Submodule S (S ⊗[R] P)) ↔ _
  rw [LinearMap.mem_ker, hz, ← LinearMap.mem_ker, hker]
  simp only [Submodule.mem_sup, LinearMap.mem_range]
  rfl
end VasiuICM
