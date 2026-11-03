import RequestProject.Reuse.OriginalHodgeMorphismCorrespondence
import RequestProject.Reuse.OriginalHodgeSubmoduleEnlargement

noncomputable section
namespace VasiuICM
variable (A P P' : Type*) [CommRing A] [AddCommGroup P] [Module A P]
  [AddCommGroup P'] [Module A P'] (H I : Ideal A) (hHI : H ≤ I)
  (Q : Submodule A P) (Q' : Submodule A P') (σ : A →+* A) (δ : I →ₛₗ[σ] A)

def OriginalHodgeMorphismStatement : Prop :=
  ∀ (V : Submodule (A ⧸ H) (P ⧸ (H • (⊤ : Submodule A P))))
    (V' : Submodule (A ⧸ H) (P' ⧸ (H • (⊤ : Submodule A P'))))
    (hV : Set.image (idealProductQuotientFactor A P H I hHI)
      (V : Set _) = (Q.map (idealProductQuotientProjection A P I) : Set _))
    (hV' : Set.image (idealProductQuotientFactor A P' H I hHI)
      (V' : Set _) = (Q'.map (idealProductQuotientProjection A P' I) : Set _))
    (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
    (D' : Q' →ₛₗ[σ] P') (F' : P' →ₛₗ[σ] P') (g : P →ₗ[A] P')
    (hact : ∀ (a : ↥I) (v : P) (q : Q), (q:P) = (a:A) • v →
      D q = δ a • F v)
    (hact' : ∀ (a : ↥I) (v : P') (q : Q'), (q:P') = (a:A) • v →
      D' q = δ a • F' v)
    (hF : ∀ v, g (F v) = F' (g v)),
    ∃ hinc : V.comap (idealProductQuotientProjection A P H) ≤ Q,
    ∃ hinc' : V'.comap (idealProductQuotientProjection A P' H) ≤ Q',
      (∃ gH : V.comap (idealProductQuotientProjection A P H) →ₗ[A]
          V'.comap (idealProductQuotientProjection A P' H),
        (∀ q : V.comap (idealProductQuotientProjection A P H), (gH q : P') = g (q:P)) ∧
        ∀ q : V.comap (idealProductQuotientProjection A P H), g ((D.comp (Submodule.inclusion hinc)) q) =
          (D'.comp (Submodule.inclusion hinc')) (gH q)) ↔
      (V.map (idealProductQuotientMap A P P' H g) ≤ V' ∧
        ∃ gI : Q →ₗ[A] Q', (∀ q : Q, (gI q : P') = g (q:P)) ∧
          ∀ q : Q, g (D q) = D' (gI q))

theorem originalHodgeMorphismStatement_readback :
    OriginalHodgeMorphismStatement A P P' H I hHI Q Q' σ δ ↔
    (  ∀ (V : Submodule (A ⧸ H) (P ⧸ (H • (⊤ : Submodule A P))))
    (V' : Submodule (A ⧸ H) (P' ⧸ (H • (⊤ : Submodule A P'))))
    (hV : Set.image (idealProductQuotientFactor A P H I hHI)
      (V : Set _) = (Q.map (idealProductQuotientProjection A P I) : Set _))
    (hV' : Set.image (idealProductQuotientFactor A P' H I hHI)
      (V' : Set _) = (Q'.map (idealProductQuotientProjection A P' I) : Set _))
    (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
    (D' : Q' →ₛₗ[σ] P') (F' : P' →ₛₗ[σ] P') (g : P →ₗ[A] P')
    (hact : ∀ (a : ↥I) (v : P) (q : Q), (q:P) = (a:A) • v →
      D q = δ a • F v)
    (hact' : ∀ (a : ↥I) (v : P') (q : Q'), (q:P') = (a:A) • v →
      D' q = δ a • F' v)
    (hF : ∀ v, g (F v) = F' (g v)),
    ∃ hinc : V.comap (idealProductQuotientProjection A P H) ≤ Q,
    ∃ hinc' : V'.comap (idealProductQuotientProjection A P' H) ≤ Q',
      (∃ gH : V.comap (idealProductQuotientProjection A P H) →ₗ[A]
          V'.comap (idealProductQuotientProjection A P' H),
        (∀ q : V.comap (idealProductQuotientProjection A P H), (gH q : P') = g (q:P)) ∧
        ∀ q : V.comap (idealProductQuotientProjection A P H), g ((D.comp (Submodule.inclusion hinc)) q) =
          (D'.comp (Submodule.inclusion hinc')) (gH q)) ↔
      (V.map (idealProductQuotientMap A P P' H g) ≤ V' ∧
        ∃ gI : Q →ₗ[A] Q', (∀ q : Q, (gI q : P') = g (q:P)) ∧
          ∀ q : Q, g (D q) = D' (gI q))) := Iff.rfl

theorem originalHodgeMorphismStatement_of_normalCoordinates
    (l t : Type*) [Fintype l] [Fintype t]
    (e : ((l → A) × (t → A)) ≃ₗ[A] P)
    (hc : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
    (l' t' : Type*) [Fintype l'] [Fintype t']
    (e' : ((l' → A) × (t' → A)) ≃ₗ[A] P')
    (hc' : Q'.comap e'.toLinearMap = LinearMap.range (idealNormalInclusion A I l' t')) :
    OriginalHodgeMorphismStatement A P P' H I hHI Q Q' σ δ := by
  intro V V' hV hV' D F D' F' g hact hact' hF
  have hIP := normalCoordinate_idealModuleProduct_le A P I l t Q e hc
  have hIP' := normalCoordinate_idealModuleProduct_le A P' I l' t' Q' e' hc'
  have hsup := originalHodgeSubmodule_enlargement A P H I hHI l t e Q hIP V hV
  have hsup' := originalHodgeSubmodule_enlargement A P' H I hHI l' t' e' Q' hIP' V' hV'
  let hinc := le_trans le_sup_left hsup.le
  let hinc' := le_trans le_sup_left hsup'.le
  refine ⟨hinc,hinc',?_⟩
  exact originalHodgeMorphism_correspondence A P P' H I V V' Q Q' hinc hinc'
    hIP hIP' hsup σ δ D F D' F' g hact hact' hF
end VasiuICM
