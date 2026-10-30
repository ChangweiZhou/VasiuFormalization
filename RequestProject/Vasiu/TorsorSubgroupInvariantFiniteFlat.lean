import RequestProject.Vasiu.TorsorSubgroupSplitInvariants
import Mathlib.RingTheory.Finiteness.Descent

/-! Finiteness and flatness of the literal subgroup-invariant algebra are
produced by the actual split torsor calculation and faithfully flat descent.
No subgroup-order invertibility or normality is used. -/
noncomputable section
open TensorProduct
namespace VasiuICM.FiniteGroupQuotient
variable (R A Γ : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [Group Γ] [Finite Γ] [MulSemiringAction Γ A] [SMulCommClass Γ R A]
  [Module.FaithfullyFlat R A] (H : Subgroup Γ)
local instance : SMul H A := ⟨fun h a => (h : Γ) • a⟩
local instance : SMulCommClass H R A := ⟨fun h r a => smul_comm (h : Γ) r a⟩

theorem torsorSubgroupInvariants_finite_flat
    (ht : Function.Bijective (torsorMap R A Γ)) :
    Module.Finite R (FixedPoints.subalgebra R A H) ∧
      Module.Flat R (FixedPoints.subalgebra R A H) := by
  classical
  letI := Fintype.ofFinite Γ
  letI := Fintype.ofFinite H
  letI := Fintype.ofFinite (Γ ⧸ H)
  let e := torsorSubgroupInvariantBaseChangeEquiv R A Γ H ht
  letI : Module.Finite A (A ⊗[R] (FixedPoints.subalgebra R A H)) :=
    Module.Finite.equiv e.symm.toLinearEquiv
  letI : Module.Flat A (A ⊗[R] (FixedPoints.subalgebra R A H)) :=
    Module.Flat.of_linearEquiv e.toLinearEquiv
  exact ⟨Module.Finite.of_finite_tensorProduct_of_faithfullyFlat A,
    Module.Flat.of_flat_tensorProduct R (FixedPoints.subalgebra R A H) A⟩

end VasiuICM.FiniteGroupQuotient
#print axioms VasiuICM.FiniteGroupQuotient.torsorSubgroupInvariants_finite_flat
