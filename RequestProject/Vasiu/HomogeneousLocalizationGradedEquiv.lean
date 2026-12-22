import RequestProject.Reuse.HomogeneousLocalizationMapCompat
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

/-! A graded ring equivalence induces the actual homogeneous localization
equivalence, with literal numerator and denominator readback. -/
noncomputable section
namespace VasiuICM
open HomogeneousLocalization
variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B]
variable (𝒜 : ℕ → Submodule R A) (ℬ : ℕ → Submodule R B)
variable [GradedRing 𝒜] [GradedRing ℬ]
variable (e : A ≃+* B) (P : Submonoid A) (Q : Submonoid B)
variable (hPQ : ∀ a, a ∈ P ↔ e a ∈ Q)
variable (he : ∀ n a, a ∈ 𝒜 n → e a ∈ ℬ n)
variable (hi : ∀ n b, b ∈ ℬ n → e.symm b ∈ 𝒜 n)

private def gradedLocalizationForward : HomogeneousLocalization 𝒜 P →+* HomogeneousLocalization ℬ Q :=
  HomogeneousLocalization.mapV428 𝒜 ℬ e.toRingHom (fun a ha => (hPQ a).mp ha) he

private def gradedLocalizationBackward : HomogeneousLocalization ℬ Q →+* HomogeneousLocalization 𝒜 P :=
  HomogeneousLocalization.mapV428 ℬ 𝒜 e.symm.toRingHom
    (fun b hb => (hPQ (e.symm b)).mpr (by simpa only [e.apply_symm_apply] using! hb)) hi

def homogeneousLocalizationGradedEquiv :
    HomogeneousLocalization 𝒜 P ≃+* HomogeneousLocalization ℬ Q :=
  { gradedLocalizationForward 𝒜 ℬ e P Q hPQ he with
    invFun := gradedLocalizationBackward 𝒜 ℬ e P Q hPQ hi
    left_inv := by
      intro z
      obtain ⟨z,rfl⟩ := HomogeneousLocalization.mk_surjective z
      change gradedLocalizationBackward 𝒜 ℬ e P Q hPQ hi
        (gradedLocalizationForward 𝒜 ℬ e P Q hPQ he (HomogeneousLocalization.mk z)) =
          HomogeneousLocalization.mk z
      unfold gradedLocalizationForward gradedLocalizationBackward
      rw [HomogeneousLocalization.mapV428, HomogeneousLocalization.map_mk,HomogeneousLocalization.map_mk]
      apply congrArg HomogeneousLocalization.mk
      apply HomogeneousLocalization.NumDenSameDeg.ext
      · rfl
      · exact e.symm_apply_apply _
      · exact e.symm_apply_apply _
    right_inv := by
      intro z
      obtain ⟨z,rfl⟩ := HomogeneousLocalization.mk_surjective z
      change gradedLocalizationForward 𝒜 ℬ e P Q hPQ he
        (gradedLocalizationBackward 𝒜 ℬ e P Q hPQ hi (HomogeneousLocalization.mk z)) =
          HomogeneousLocalization.mk z
      unfold gradedLocalizationForward gradedLocalizationBackward
      rw [HomogeneousLocalization.mapV428, HomogeneousLocalization.map_mk,HomogeneousLocalization.map_mk]
      apply congrArg HomogeneousLocalization.mk
      apply HomogeneousLocalization.NumDenSameDeg.ext
      · rfl
      · exact e.apply_symm_apply _
      · exact e.apply_symm_apply _ }

end VasiuICM
#print axioms VasiuICM.homogeneousLocalizationGradedEquiv
