import RequestProject.Reuse.QuotientHodgePreimageScalars
import RequestProject.Reuse.IdealEnlargementDividedGeneration

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (H I : Ideal A) (hHI : H ≤ I)
    (l t : Type*) [Fintype l] [Fintype t] (σ : A →+* A)
local notation "P" => ((l → A) × (t → A))
local notation "RH" => finiteCoordinateReduction A (A ⧸ H) (Ideal.Quotient.mk H) l t
local notation "RI" => finiteCoordinateReduction A (A ⧸ I) (Ideal.Quotient.mk I) l t
local notation "φ" => finiteCoordinateReduction (A ⧸ H) (A ⧸ I) (Ideal.Quotient.factor hHI) l t
variable (V : Submodule (A ⧸ H) ((l → A ⧸ H) × (t → A ⧸ H)))
    (VI : Submodule (A ⧸ I) ((l → A ⧸ I) × (t → A ⧸ I)))
local notation "QH" => V.comap RH
local notation "QI" => VI.comap RI

theorem quotientHodge_restrictedDivided_generation
    (hV : Set.image φ (V : Set _) = (VI : Set _))
    (δH : H →ₛₗ[σ] A) (δI : I →ₛₗ[σ] A)
    (hδ : ∀ a : H, δI ⟨a,hHI a.property⟩ = δH a)
    (D : QI →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
    (hact : ∀ (a : I) (v : P),
      D ⟨(a:A) • v, quotientHodgePreimage_scalar_mem A I l t VI a v⟩ = δI a • F v)
    (e : H) (he : δH e = 1) (hD : Submodule.span A (Set.range D) = ⊤) :
    ∃ hinc : QH ≤ QI,
      Submodule.span A (Set.range (D.comp (Submodule.inclusion hinc))) = ⊤ ∧
      ∀ (a : H) (v : P),
        (D.comp (Submodule.inclusion hinc))
          ⟨(a:A) • v,quotientHodgePreimage_scalar_mem A H l t V a v⟩ = δH a • F v := by
  have hs := quotientHodgePreimage_enlargement A H I hHI l t V VI hV
  have hinc : QH ≤ QI := le_trans le_sup_left hs.le
  have hI : idealModuleProduct A P I ≤ QI := le_trans le_sup_right hs.le
  refine ⟨hinc,?_,?_⟩
  · exact idealEnlargement_restrictedDivided_generation A P σ I QH QI hinc hI δI D F
      hact ⟨e,hHI e.property⟩ ((hδ e).trans he)
      (quotientHodgePreimage_scalar_mem A H l t V e) hs hD
  · intro a v
    change D ⟨(a:A) • v,_⟩ = δH a • F v
    rw [hact ⟨a,hHI a.property⟩ v,hδ]
end VasiuICM
