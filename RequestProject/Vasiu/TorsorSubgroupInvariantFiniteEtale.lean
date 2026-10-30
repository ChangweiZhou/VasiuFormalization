import RequestProject.Vasiu.TorsorSubgroupInvariantFiniteFlat
import RequestProject.Vasiu.FormallyUnramifiedFaithfullyFlatDescent
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Smooth.Fiber

/-! Finite étaleness of the actual subgroup-invariant algebra, without
Noetherian or subgroup-order hypotheses. All descent uses the canonical split
coset algebra of the original faithfully flat torsor. -/
noncomputable section
open TensorProduct
namespace VasiuICM.FiniteGroupQuotient
variable (R A Γ : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [Group Γ] [Finite Γ] [MulSemiringAction Γ A] [SMulCommClass Γ R A]
  [Module.FaithfullyFlat R A] (H : Subgroup Γ)
local instance : SMul H A := ⟨fun h a => (h : Γ) • a⟩
local instance : SMulCommClass H R A := ⟨fun h r a => smul_comm (h : Γ) r a⟩

theorem torsorSubgroupInvariants_finite_etale
    (ht : Function.Bijective (torsorMap R A Γ)) :
    Module.Finite R (FixedPoints.subalgebra R A H) ∧
      Algebra.Etale R (FixedPoints.subalgebra R A H) := by
  classical
  letI := Fintype.ofFinite Γ
  letI := Fintype.ofFinite H
  letI := Fintype.ofFinite (Γ ⧸ H)
  let e := torsorSubgroupInvariantBaseChangeEquiv R A Γ H ht
  letI : Module.FinitePresentation A (Γ ⧸ H → A) :=
    Module.finitePresentation_of_projective A (Γ ⧸ H → A)
  letI : Algebra.FinitePresentation A (A ⊗[R] (FixedPoints.subalgebra R A H)) :=
    Algebra.FinitePresentation.equiv e.symm
  letI : Algebra.FinitePresentation R (FixedPoints.subalgebra R A H) :=
    Algebra.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat A
  letI : Algebra.FormallyUnramified A (A ⊗[R] (FixedPoints.subalgebra R A H)) :=
    Algebra.FormallyUnramified.of_equiv e.symm
  letI : Algebra.FormallyUnramified R (FixedPoints.subalgebra R A H) :=
    formallyUnramified_of_faithfullyFlat_tensor R A (FixedPoints.subalgebra R A H)
  have hff := torsorSubgroupInvariants_finite_flat R A Γ H ht
  letI := hff.2
  exact ⟨hff.1, Algebra.Etale.of_formallyUnramified_of_flat⟩

end VasiuICM.FiniteGroupQuotient
#print axioms VasiuICM.FiniteGroupQuotient.torsorSubgroupInvariants_finite_etale
