import RequestProject.Vasiu.SchemeClopenCharacteristicSection
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-! Actual clopen subsets of an arbitrary scheme are exactly basic opens
of idempotents in its literal global section ring. No reducedness or
proper-cohomology hypothesis enters this elementary correspondence. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM
variable (X : Scheme.{u})

theorem scheme_idempotent_basicOpen_isClopen (e : Γ(X,⊤)) (he : IsIdempotentElem e) :
    IsClopen (X.basicOpen e : Set X) := by
  have h : IsClopen (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum Γ(X,⊤))) :=
    PrimeSpectrum.isClopen_basicOpen_of_mul_add e (1-e)
      (by simp only [mul_sub,mul_one,he.eq,sub_self]) (by rw [add_comm,sub_add_cancel])
  have hp := h.preimage X.toSpecΓ.continuous
  change IsClopen ((X.toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen e : X.Opens) : Set X) at hp
  rwa [X.toSpecΓ_preimage_basicOpen e] at hp

theorem scheme_isClopen_iff_exists_idempotent (U : X.Opens) :
    IsClopen (U : Set X) ↔ ∃ e : Γ(X,⊤), IsIdempotentElem e ∧ X.basicOpen e = U := by
  constructor
  · intro hU
    let V : X.Opens := ⟨(U : Set X)ᶜ,hU.1.isOpen_compl⟩
    have hcover : U ⊔ V = ⊤ := by ext x; simp [V]
    have hdisj : U ⊓ V = ⊥ := by ext x; simp [V]
    obtain ⟨e,he,_,_,hbasic⟩ := scheme_exists_characteristic_section X U V hcover hdisj
    exact ⟨e,he,hbasic⟩
  · rintro ⟨e,he,rfl⟩
    exact scheme_idempotent_basicOpen_isClopen X e he

end VasiuICM
#print axioms VasiuICM.scheme_isClopen_iff_exists_idempotent
