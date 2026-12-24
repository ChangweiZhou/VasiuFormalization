import RequestProject.Vasiu.LocalOpenClopenFibrePropagation
import RequestProject.Vasiu.ProperSurjectiveClosedFibreClopenEffectivity

/-! A conditional effectivity consumer with the original actual fibres.
The clopen lifting property is supplied explicitly. Neither projective nor
henselian effectivity, nor openness of the geometric connectedness locus,
is asserted by this module. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM

/-- For an open family over a local base, actual closed-fibre clopen effectivity
and preconnectedness of any one actual fibre force the closed fibre to be
preconnected. No nonemptiness is inferred from preconnectedness. -/
theorem local_openMap_closedFibre_preconnected_of_effectivity
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of R)) (hp : IsOpenMap p)
    (heff : HasClosedFibreClopenEffectivity p)
    (s : Spec (.of R)) (hs : PreconnectedSpace (p.fiber s)) :
    PreconnectedSpace (p.fiber (IsLocalRing.closedPoint R)) := by
  classical
  apply preconnectedSpace_iff_clopen.mpr
  intro W hW
  by_contra hn
  have hboth : W.Nonempty ∧ Wᶜ.Nonempty := by
    push_neg at hn
    exact ⟨hn.1, Set.nonempty_compl.mpr hn.2⟩
  obtain ⟨U, hU, htrace⟩ := heff W hW
  have hleft : ((p.fiberι (IsLocalRing.closedPoint R)) ⁻¹' U).Nonempty := by
    rw [htrace]
    exact hboth.1
  have hright : ((p.fiberι (IsLocalRing.closedPoint R)) ⁻¹' Uᶜ).Nonempty := by
    simpa only [Set.preimage_compl, htrace] using! hboth.2
  exact local_openMap_not_preconnected_fibres p hp U hU hleft hright s hs

/-- Flat locally finitely presented specialization; the effectivity premise
remains exactly the original fibre-embedding lifting statement. -/
theorem local_flat_lfp_closedFibre_preconnected_of_effectivity
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of R)) [Flat p] [LocallyOfFinitePresentation p]
    (heff : HasClosedFibreClopenEffectivity p)
    (s : Spec (.of R)) (hs : PreconnectedSpace (p.fiber s)) :
    PreconnectedSpace (p.fiber (IsLocalRing.closedPoint R)) :=
  local_openMap_closedFibre_preconnected_of_effectivity p p.isOpenMap heff s hs

end VasiuICM

#print axioms VasiuICM.local_openMap_closedFibre_preconnected_of_effectivity
#print axioms VasiuICM.local_flat_lfp_closedFibre_preconnected_of_effectivity
