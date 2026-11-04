import RequestProject.Reuse.OriginalSubmoduleQuotientImage
import Mathlib.Algebra.Module.Torsion.Basic

noncomputable section
namespace VasiuICM
universe uA uP
variable (A : Type uA) (P : Type uP) [CommRing A] [AddCommGroup P] [Module A P]
  (I : Ideal A) (Q : Submodule A P) (hIP : I • (⊤ : Submodule A P) ≤ Q)
include hIP

/-- The original quotient is annihilated by I, using only I P ≤ Q. -/
theorem originalSubmoduleQuotient_torsion :
    Module.IsTorsionBySet A (P ⧸ Q) I := by
  apply (Module.isTorsionBySet_quotient_iff Q I).mpr
  intro x a ha
  exact hIP (Submodule.smul_mem_smul ha (show x ∈ (⊤ : Submodule A P) from trivial))

/-- The canonical residue action derived from the original A-action; not a global instance. -/
def originalSubmoduleQuotientModule : Module (A ⧸ I) (P ⧸ Q) :=
  (originalSubmoduleQuotient_torsion A P I Q hIP).module

theorem originalSubmoduleQuotientModule_mk_smul (a : A) (x : P ⧸ Q) :
    letI := originalSubmoduleQuotientModule A P I Q hIP
    Ideal.Quotient.mk I a • x = a • x := rfl

/-- Factor the original quotient map through P / I P, with both native quotient actions. -/
def originalSubmoduleQuotientFactor :
    letI := originalSubmoduleQuotientModule A P I Q hIP
    (P ⧸ (I • (⊤ : Submodule A P))) →ₗ[A ⧸ I] (P ⧸ Q) := by
  letI := originalSubmoduleQuotientModule A P I Q hIP
  refine { ((I • (⊤ : Submodule A P)).mapQ Q LinearMap.id hIP).toAddHom with
    map_smul' := ?_ }
  intro a x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨x,rfl⟩ := (I • (⊤ : Submodule A P)).mkQ_surjective x
  rfl

theorem originalSubmoduleQuotientFactor_mk (x : P) :
    letI := originalSubmoduleQuotientModule A P I Q hIP
    originalSubmoduleQuotientFactor A P I Q hIP
      (Submodule.Quotient.mk (p := I • (⊤ : Submodule A P)) x) =
      Submodule.Quotient.mk (p := Q) x := rfl

theorem originalSubmoduleQuotientFactor_projection (x : P) :
    letI := originalSubmoduleQuotientModule A P I Q hIP
    originalSubmoduleQuotientFactor A P I Q hIP
      (idealProductQuotientProjection A P I x) = Q.mkQ x := rfl

/-- The factor still respects the original A-actions, separately from residue linearity. -/
theorem originalSubmoduleQuotientFactor_smul (a : A)
    (x : P ⧸ (I • (⊤ : Submodule A P))) :
    letI := originalSubmoduleQuotientModule A P I Q hIP
    originalSubmoduleQuotientFactor A P I Q hIP (a • x) =
      a • originalSubmoduleQuotientFactor A P I Q hIP x := by
  letI := originalSubmoduleQuotientModule A P I Q hIP
  obtain ⟨x,rfl⟩ := (I • (⊤ : Submodule A P)).mkQ_surjective x
  rfl

theorem originalSubmoduleQuotientFactor_surjective :
    letI := originalSubmoduleQuotientModule A P I Q hIP
    Function.Surjective (originalSubmoduleQuotientFactor A P I Q hIP) := by
  letI := originalSubmoduleQuotientModule A P I Q hIP
  intro y
  obtain ⟨x,rfl⟩ := Q.mkQ_surjective y
  exact ⟨Submodule.Quotient.mk x,rfl⟩

theorem originalSubmoduleQuotientFactor_kernel :
    letI := originalSubmoduleQuotientModule A P I Q hIP
    LinearMap.ker (originalSubmoduleQuotientFactor A P I Q hIP) =
      Q.map (idealProductQuotientProjection A P I) := by
  letI := originalSubmoduleQuotientModule A P I Q hIP
  ext x
  obtain ⟨x,rfl⟩ := (I • (⊤ : Submodule A P)).mkQ_surjective x
  change (Submodule.Quotient.mk (p := Q) x = 0) ↔
    idealProductQuotientProjection A P I x ∈ Q.map (idealProductQuotientProjection A P I)
  rw [Submodule.Quotient.mk_eq_zero]
  change x ∈ Q ↔ x ∈ (Q.map (idealProductQuotientProjection A P I)).comap
    (idealProductQuotientProjection A P I)
  rw [originalSubmodule_quotientImage_preimage A P I Q hIP]

end VasiuICM
