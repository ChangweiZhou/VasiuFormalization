import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import RequestProject.Reuse.IdealNormalQuotient
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Finiteness.Basic

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (I : Ideal A) (l t : Type*)
local notation "P" => ((l → A) × (t → A))
local notation "Q" => LinearMap.range (idealNormalInclusion A I l t)

theorem idealNormalQuotient_torsion : Module.IsTorsionBySet A (P ⧸ Q) I := by
  apply (Module.isTorsionBySet_quotient_iff Q I).mpr
  intro v a ha
  exact ⟨idealNormalScalarElement A I l t ⟨a,ha⟩ v,idealNormalScalarElement_inclusion A I l t ⟨a,ha⟩ v⟩

def idealNormalQuotientModule : Module (A ⧸ I) (P ⧸ Q) :=
  (idealNormalQuotient_torsion A I l t).module

theorem idealNormalQuotientModule_mk_smul (a : A) (v : P ⧸ Q) :
    letI := idealNormalQuotientModule A I l t
    Ideal.Quotient.mk I a • v = a • v := rfl

def idealNormalQuotientResidueEquiv :
    letI := idealNormalQuotientModule A I l t
    (P ⧸ Q) ≃ₗ[A ⧸ I] (t → A ⧸ I) := by
  letI := idealNormalQuotientModule A I l t
  refine { (idealNormalQuotientEquiv A I l t).toAddEquiv with map_smul' := ?_ }
  intro a v
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
  change idealNormalQuotientEquiv A I l t (r • v) = r • idealNormalQuotientEquiv A I l t v
  exact (idealNormalQuotientEquiv A I l t).map_smul r v

def idealNormalQuotientBasis [Fintype t] :
    letI := idealNormalQuotientModule A I l t
    Module.Basis t (A ⧸ I) (P ⧸ Q) := by
  letI := idealNormalQuotientModule A I l t
  exact (Pi.basisFun (A ⧸ I) t).map (idealNormalQuotientResidueEquiv A I l t).symm

theorem idealNormalQuotient_finite_free [Fintype t] :
    letI := idealNormalQuotientModule A I l t
    Module.Finite (A ⧸ I) (P ⧸ Q) ∧ Module.Free (A ⧸ I) (P ⧸ Q) := by
  letI := idealNormalQuotientModule A I l t
  exact ⟨Module.Finite.of_basis (idealNormalQuotientBasis A I l t),Module.Free.of_basis (idealNormalQuotientBasis A I l t)⟩

end VasiuICM
