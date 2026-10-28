import RequestProject.Vasiu.HomogeneousLocalizationGradedEquiv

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

theorem homogeneousLocalizationGradedEquiv_mk (z : NumDenSameDeg 𝒜 P) :
    homogeneousLocalizationGradedEquiv 𝒜 ℬ e P Q hPQ he hi (HomogeneousLocalization.mk z) =
    HomogeneousLocalization.mk
      ⟨z.deg,⟨e z.num,he _ _ z.num.property⟩,⟨e z.den,he _ _ z.den.property⟩,
        (hPQ z.den).mp z.den_mem⟩ := rfl

end VasiuICM
#print axioms VasiuICM.homogeneousLocalizationGradedEquiv_mk
