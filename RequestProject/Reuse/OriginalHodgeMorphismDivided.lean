import RequestProject.Reuse.OriginalHodgeMorphismRestriction

noncomputable section
namespace VasiuICM
variable (A P P' : Type*) [CommRing A] [AddCommGroup P] [Module A P]
  [AddCommGroup P'] [Module A P'] (H : Ideal A)
  (V : Submodule (A ⧸ H) (P ⧸ (H • (⊤ : Submodule A P))))
  (V' : Submodule (A ⧸ H) (P' ⧸ (H • (⊤ : Submodule A P'))))
  (g : P →ₗ[A] P')
  (hg : V.map (idealProductQuotientMap A P P' H g) ≤ V')
local notation "QH" => V.comap (idealProductQuotientProjection A P H)
local notation "QH'" => V'.comap (idealProductQuotientProjection A P' H)
variable (Q : Submodule A P) (Q' : Submodule A P')
  (hinc : V.comap (idealProductQuotientProjection A P H) ≤ Q)
  (hinc' : V'.comap (idealProductQuotientProjection A P' H) ≤ Q')
  (gI : Q →ₗ[A] Q') (hgI : ∀ q : Q, (gI q : P') = g (q:P))
include hgI in
theorem originalHodgeMorphism_inclusion (q : QH) :
    gI (Submodule.inclusion hinc q) = Submodule.inclusion hinc'
      (originalHodgeMorphismRestriction A P P' H V V' g hg q) := by
  exact Subtype.ext (hgI (Submodule.inclusion hinc q))

include hgI in
theorem originalHodgeMorphism_divided (σ : A →+* A)
    (D : Q →ₛₗ[σ] P) (D' : Q' →ₛₗ[σ] P')
    (hD : ∀ q : Q, g (D q) = D' (gI q)) (q : QH) :
    g ((D.comp (Submodule.inclusion hinc)) q) =
      (D'.comp (Submodule.inclusion hinc'))
        (originalHodgeMorphismRestriction A P P' H V V' g hg q) := by
  change g (D (Submodule.inclusion hinc q)) = D' _
  rw [hD, originalHodgeMorphism_inclusion A P P' H V V' g hg Q Q' hinc hinc' gI hgI]
end VasiuICM
