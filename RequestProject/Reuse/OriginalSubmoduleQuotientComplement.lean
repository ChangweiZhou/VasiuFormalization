import RequestProject.Reuse.OriginalSubmoduleQuotientFactor
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Projection

noncomputable section
namespace VasiuICM
universe uA uP
variable (A : Type uA) (P : Type uP) [CommRing A] [AddCommGroup P] [Module A P]
  (I : Ideal A) (Q : Submodule A P) (hIP : I • (⊤ : Submodule A P) ≤ Q)

/-- Residue projectivity splits the native quotient factor, not the original map over A.
The produced section also retains its original A-scalar readback. -/
theorem originalSubmoduleQuotient_exists_section :
    letI := originalSubmoduleQuotientModule A P I Q hIP
    Module.Projective (A ⧸ I) (P ⧸ Q) →
    ∃ s : (P ⧸ Q) →ₗ[A ⧸ I] (P ⧸ (I • (⊤ : Submodule A P))),
      (originalSubmoduleQuotientFactor A P I Q hIP).comp s = LinearMap.id ∧
      (∀ (a : A) (x : P ⧸ Q), s (a • x) = a • s x) := by
  letI := originalSubmoduleQuotientModule A P I Q hIP
  intro hproj
  letI := hproj
  obtain ⟨s,hs⟩ := Module.projective_lifting_property
    (originalSubmoduleQuotientFactor A P I Q hIP) LinearMap.id
    (originalSubmoduleQuotientFactor_surjective A P I Q hIP)
  refine ⟨s,hs,?_⟩
  intro a x
  change s (Ideal.Quotient.mk I a • x) = Ideal.Quotient.mk I a • s x
  exact s.map_smul (Ideal.Quotient.mk I a) x

/-- The complement of the original Hodge image is produced from native quotient
projectivity; no complement or normal decomposition is an input. -/
theorem originalSubmoduleQuotient_exists_complement :
    letI := originalSubmoduleQuotientModule A P I Q hIP
    Module.Projective (A ⧸ I) (P ⧸ Q) →
    ∃ W : Submodule (A ⧸ I) (P ⧸ (I • (⊤ : Submodule A P))),
      IsCompl (Q.map (idealProductQuotientProjection A P I)) W ∧
      (Q.map (idealProductQuotientProjection A P I)).comap
        (idealProductQuotientProjection A P I) = Q := by
  letI := originalSubmoduleQuotientModule A P I Q hIP
  intro hproj
  obtain ⟨s,hs,hsA⟩ := originalSubmoduleQuotient_exists_section A P I Q hIP hproj
  let f := originalSubmoduleQuotientFactor A P I Q hIP
  have hmem : ∀ x : P ⧸ (I • (⊤ : Submodule A P)),
      ((LinearMap.id : (P ⧸ (I • (⊤ : Submodule A P))) →ₗ[A ⧸ I] (P ⧸ (I • (⊤ : Submodule A P)))) - s.comp f) x ∈ LinearMap.ker f := by
    intro x
    change f (x - s (f x)) = 0
    have hsx : f (s (f x)) = f x := LinearMap.congr_fun hs (f x)
    rw [map_sub, hsx, sub_self]
  let pr : (P ⧸ (I • (⊤ : Submodule A P))) →ₗ[A ⧸ I] LinearMap.ker f :=
    LinearMap.codRestrict (LinearMap.ker f) (LinearMap.id - s.comp f) hmem
  have hpr : ∀ x : LinearMap.ker f, pr x = x := by
    intro x
    apply Subtype.ext
    change (x : P ⧸ (I • (⊤ : Submodule A P))) - s (f x) = x
    have hx : f (x : P ⧸ (I • (⊤ : Submodule A P))) = 0 := x.property
    rw [hx, map_zero, sub_zero]
  have hc : IsCompl (LinearMap.ker f) (LinearMap.ker pr) :=
    LinearMap.isCompl_of_proj hpr
  have hk : LinearMap.ker f = Q.map (idealProductQuotientProjection A P I) :=
    originalSubmoduleQuotientFactor_kernel A P I Q hIP
  have hcQ := (congrArg (fun V : Submodule (A ⧸ I) (P ⧸ (I • (⊤ : Submodule A P))) =>
    IsCompl V (LinearMap.ker pr)) hk).mp hc
  exact ⟨LinearMap.ker pr,hcQ,originalSubmodule_quotientImage_preimage A P I Q hIP⟩

end VasiuICM
