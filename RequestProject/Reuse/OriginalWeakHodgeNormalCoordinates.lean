import RequestProject.Reuse.OriginalSubmoduleQuotientComplement
import RequestProject.Reuse.LocalProjectiveSummandBasis
import RequestProject.Reuse.OriginalHodgeNormalPreimage
import Mathlib.LinearAlgebra.Prod

noncomputable section
namespace VasiuICM
universe uA uP
variable (A : Type uA) (P : Type uP) [CommRing A] [IsLocalRing A]
  [AddCommGroup P] [Module A P] [Module.Finite A P] [Module.Projective A P]
  (I : Ideal A) (hI : I ≤ Ring.jacobson A)
  (Q : Submodule A P) (hIP : I • (⊤ : Submodule A P) ≤ Q)

include hI

/-- Produce normal Hodge coordinates from weak original module data. Initial coordinates
and the residue Hodge complement are constructed internally, not supplied as hypotheses. -/
theorem originalWeakHodge_exists_normalCoordinates :
    letI := originalSubmoduleQuotientModule A P I Q hIP
    Module.Projective (A ⧸ I) (P ⧸ Q) →
    ∃ r s : ℕ, ∃ e : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] P,
      Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)) := by
  letI := originalSubmoduleQuotientModule A P I Q hIP
  intro hproj
  obtain ⟨m,⟨b⟩⟩ := localProjectiveSummand_exists_finBasis A P P
    LinearMap.id LinearMap.id (by apply LinearMap.ext; intro x; rfl)
  let e0 : ((Fin m → A) × (Fin 0 → A)) ≃ₗ[A] P :=
    (LinearEquiv.prodUnique (R := A) (M := Fin m → A) (M₂ := Fin 0 → A)).trans
      b.equivFun.symm
  obtain ⟨W,hW,hpre⟩ := originalSubmoduleQuotient_exists_complement A P I Q hIP hproj
  obtain ⟨r,s,e,hc⟩ := originalHodge_exists_normalPreimage A P I hI
    (Fin m) (Fin 0) e0 (Q.map (idealProductQuotientProjection A P I)) W hW
  rw [hpre] at hc
  exact ⟨r,s,e,hc⟩

end VasiuICM
