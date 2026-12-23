import RequestProject.Vasiu.TorsorSubgroupSplitInvariants

/-! Canonical invariant tensors distinguish distinct subgroup cosets. This
forces a full-torsor geometric change element to belong to the actual subgroup
whenever the two points agree on the literal invariant algebra. -/
noncomputable section
open TensorProduct
namespace VasiuICM.FiniteGroupQuotient
variable (R A Γ : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [Group Γ] [MulSemiringAction Γ A] [SMulCommClass Γ R A]
  (H : Subgroup Γ) [Fintype H] [DecidableEq H] [Module.Flat R A]
local instance subgroupPointSeparationRestrictedSMul : SMul H A := ⟨fun h a => (h : Γ) • a⟩
local instance subgroupPointSeparationScalarComm : SMulCommClass H R A := ⟨fun h r a => smul_comm (h : Γ) r a⟩

theorem torsorSubgroupInvariantBaseChangeEquiv_tmul
    (ht : Function.Bijective (torsorMap R A Γ))
    (a : A) (b : FixedPoints.subalgebra R A H) (g : Γ) :
    torsorSubgroupInvariantBaseChangeEquiv R A Γ H ht (a ⊗ₜ[R] b)
      (QuotientGroup.mk g) = a * (g • (b : A)) := by
  let e := rightTranslationInvariantProductEquiv A Γ H
  let z := torsorSplitFixedAlgEquiv R A Γ H ht
    (flatTensorInvariantAlgEquiv R A A H (a ⊗ₜ[R] b))
  have hz := congrArg (fun w : rightTranslationInvariants A Γ H => w.val g)
    (e.apply_symm_apply z)
  change torsorSubgroupInvariantBaseChangeEquiv R A Γ H ht (a ⊗ₜ[R] b)
    (QuotientGroup.mk g) = z.val g at hz
  rw [hz]
  change torsorLeftAlgEquiv R A Γ ht
    (flatTensorInvariantAlgEquiv R A A H (a ⊗ₜ[R] b)).val g = _
  rw [flatTensorInvariantAlgEquiv_tmul]
  rfl

theorem subgroup_mem_of_invariant_point_agreement
    (ht : Function.Bijective (torsorMap R A Γ))
    {K : Type*} [CommRing K] [Nontrivial K] (u : A →+* K) (c : Γ)
    (hc : ∀ b : FixedPoints.subalgebra R A H, u (c • (b : A)) = u b) : c ∈ H := by
  classical
  let e := torsorSubgroupInvariantBaseChangeEquiv R A Γ H ht
  have h : ∀ x : A ⊗[R] (FixedPoints.subalgebra R A H),
      u (e x (QuotientGroup.mk c)) = u (e x (QuotientGroup.mk (1 : Γ))) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero, Pi.zero_apply]
    | tmul a b =>
        change u (torsorSubgroupInvariantBaseChangeEquiv R A Γ H ht _ _) =
          u (torsorSubgroupInvariantBaseChangeEquiv R A Γ H ht _ _)
        rw [torsorSubgroupInvariantBaseChangeEquiv_tmul,
          torsorSubgroupInvariantBaseChangeEquiv_tmul]
        simp only [one_smul, map_mul, hc b]
    | add x y hx hy =>
        simp only [map_add, Pi.add_apply]
        exact congrArg₂ (fun a b : K => a+b) hx hy
  by_contra hn
  have hne : (QuotientGroup.mk (1 : Γ) : Γ ⧸ H) ≠ QuotientGroup.mk c := by
    intro he
    apply hn
    simpa only [inv_one, one_mul] using! (QuotientGroup.eq.mp he)
  let f : Γ ⧸ H → A := fun q => if q = QuotientGroup.mk c then 1 else 0
  have hh := h (e.symm f)
  rw [e.apply_symm_apply] at hh
  have h10 : (1 : K) = 0 := by simpa [f, hne] using! hh
  exact one_ne_zero h10

end VasiuICM.FiniteGroupQuotient
#print axioms VasiuICM.FiniteGroupQuotient.torsorSubgroupInvariantBaseChangeEquiv_tmul
#print axioms VasiuICM.FiniteGroupQuotient.subgroup_mem_of_invariant_point_agreement
