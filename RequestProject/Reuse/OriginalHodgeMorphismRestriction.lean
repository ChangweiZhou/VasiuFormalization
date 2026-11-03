import RequestProject.Reuse.IdealProductQuotientMap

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
include hg in
theorem originalHodgeMorphism_preserves (v : P) (hv : v ∈ QH) : g v ∈ QH' := by
  change idealProductQuotientProjection A P' H (g v) ∈ V'
  rw [← idealProductQuotientMap_projection]
  exact hg ⟨idealProductQuotientProjection A P H v,hv,rfl⟩

def originalHodgeMorphismRestriction : QH →ₗ[A] QH' :=
  (g.comp (QH).subtype).codRestrict QH'
    (fun q => originalHodgeMorphism_preserves A P P' H V V' g hg q q.property)

theorem originalHodgeMorphismRestriction_coe (q : QH) :
    (originalHodgeMorphismRestriction A P P' H V V' g hg q : P') = g (q:P) := rfl

theorem originalHodgeMorphismRestriction_unique (h : QH →ₗ[A] QH')
    (hh : ∀ q : QH, (h q : P') = g (q:P)) :
    h = originalHodgeMorphismRestriction A P P' H V V' g hg := by
  apply LinearMap.ext
  intro q
  exact Subtype.ext (hh q)
end VasiuICM
