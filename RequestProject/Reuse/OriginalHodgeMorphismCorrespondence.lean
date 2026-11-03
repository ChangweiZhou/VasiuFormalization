import RequestProject.Reuse.OriginalHodgeMorphismCriterion
import RequestProject.Reuse.OriginalHodgeMorphismDivided
import RequestProject.Reuse.IdealEnlargementMorphismLift

noncomputable section
namespace VasiuICM
variable (A P P' : Type*) [CommRing A] [AddCommGroup P] [Module A P]
  [AddCommGroup P'] [Module A P'] (H I : Ideal A)
  (V : Submodule (A ⧸ H) (P ⧸ (H • (⊤ : Submodule A P))))
  (V' : Submodule (A ⧸ H) (P' ⧸ (H • (⊤ : Submodule A P'))))
  (Q : Submodule A P) (Q' : Submodule A P')
  (hinc : V.comap (idealProductQuotientProjection A P H) ≤ Q)
  (hinc' : V'.comap (idealProductQuotientProjection A P' H) ≤ Q')
  (hI : idealModuleProduct A P I ≤ Q) (hI' : idealModuleProduct A P' I ≤ Q')
  (hsup : V.comap (idealProductQuotientProjection A P H) ⊔ idealModuleProduct A P I = Q)
  (σ : A →+* A) (δ : I →ₛₗ[σ] A)
  (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
  (D' : Q' →ₛₗ[σ] P') (F' : P' →ₛₗ[σ] P') (g : P →ₗ[A] P')
local notation "QH" => V.comap (idealProductQuotientProjection A P H)
local notation "QH'" => V'.comap (idealProductQuotientProjection A P' H)
include hI hI' hsup in
theorem originalHodgeMorphism_correspondence
    (hact : ∀ (a : I) (v : P) (q : Q), (q:P) = (a:A) • v → D q = δ a • F v)
    (hact' : ∀ (a : I) (v : P') (q : Q'), (q:P') = (a:A) • v → D' q = δ a • F' v)
    (hF : ∀ v, g (F v) = F' (g v)) :
    (∃ gH : QH →ₗ[A] QH', (∀ q : QH, (gH q : P') = g (q:P)) ∧
      ∀ q : QH, g ((D.comp (Submodule.inclusion hinc)) q) =
        (D'.comp (Submodule.inclusion hinc')) (gH q)) ↔
    (V.map (idealProductQuotientMap A P P' H g) ≤ V' ∧
      ∃ gI : Q →ₗ[A] Q', (∀ q : Q, (gI q : P') = g (q:P)) ∧
        ∀ q : Q, g (D q) = D' (gI q)) := by
  constructor
  · rintro ⟨gH,hgH,hDH⟩
    have hg : V.map (idealProductQuotientMap A P P' H g) ≤ V' := by
      apply (originalHodgeMorphism_preserves_iff A P P' H V V' g).mpr
      intro v hv
      rw [← hgH ⟨v,hv⟩]
      exact (gH ⟨v,hv⟩).property
    obtain ⟨gI,hgI,hu⟩ := idealEnlargement_morphism_existsUnique A P P' I σ δ
      QH Q QH' Q' hinc hinc' hI hI' hsup D F D' F' g gH hgH
      (fun a v => hact a v _ rfl) (fun a v => hact' a v _ rfl) hF hDH
    exact ⟨hg,gI,hgI.1,hgI.2.2⟩
  · rintro ⟨hg,gI,hgI,hDI⟩
    refine ⟨originalHodgeMorphismRestriction A P P' H V V' g hg, ?_, ?_⟩
    · exact fun q => rfl
    · exact originalHodgeMorphism_divided A P P' H V V' g hg Q Q' hinc hinc' gI hgI σ D D' hDI
end VasiuICM
