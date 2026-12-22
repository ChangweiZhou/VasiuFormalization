import RequestProject.Vasiu.ArtinianSelectedStalkQuotient
import Mathlib.AlgebraicGeometry.AffineScheme

/-! Literal selected-factor output and its actual affine stalk receiver. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM

def SelectedJetFactor (B : Type u) (S : Type v) [CommRing B] [CommRing S]
    (γ : B →+* S) (q J : Ideal B) (t : S) (N : ℕ) : Prop :=
  ∃ e : B ⧸ J, IsIdempotentElem e ∧
    Ideal.Quotient.mk (q.map (Ideal.Quotient.mk J)) e = 1 ∧
    (∀ p : MaximalSpectrum (B ⧸ J), p.asIdeal ≠ q.map (Ideal.Quotient.mk J) →
      Ideal.Quotient.mk p.asIdeal e = 0) ∧
    ∃ E : ((B ⧸ J) ⧸ Ideal.span {1 - e}) ≃+* (S ⧸ Ideal.span {t ^ (N+1)}),
      ∀ b : B, E (Ideal.Quotient.mk _ (Ideal.Quotient.mk J b)) =
        Ideal.Quotient.mk _ (γ b)

theorem affine_selected_stalkJet
    {X : Scheme.{u}} (U : X.Opens) (hU : IsAffineOpen U)
    (x : X) (hx : x ∈ U) (hxclosed : IsClosed {x})
    (t : X.presheaf.stalk x) (ht : ¬ IsUnit t) (N : ℕ)
    (J : Ideal Γ(X,U)) [IsArtinianRing (Γ(X,U) ⧸ J)]
    (hJ : J.map (X.presheaf.germ U x hx).hom = Ideal.span {t ^ (N+1)}) :
    SelectedJetFactor Γ(X,U) (X.presheaf.stalk x) (X.presheaf.germ U x hx).hom
      ((IsLocalRing.maximalIdeal (X.presheaf.stalk x)).comap
        (X.presheaf.germ U x hx).hom) J t N := by
  let γ := (X.presheaf.germ U x hx).hom
  letI : Algebra Γ(X,U) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x,hx⟩
  let q : MaximalSpectrum Γ(X,U) := ⟨(hU.primeIdealOf ⟨x,hx⟩).asIdeal,
    hU.primeIdealOf_isMaximal_of_isClosed ⟨x,hx⟩ hxclosed⟩
  have hq : q.asIdeal = (IsLocalRing.maximalIdeal (X.presheaf.stalk x)).comap γ := by
    change (hU.primeIdealOf ⟨x,hx⟩).asIdeal = _
    rw [hU.primeIdealOf_eq_map_closedPoint]
    rfl
  letI : IsLocalization.AtPrime (X.presheaf.stalk x) q.asIdeal :=
    hU.isLocalization_stalk ⟨x,hx⟩
  have hJq : J ≤ q.asIdeal := by
    rw [hq, ← Ideal.map_le_iff_le_comap, hJ]
    apply Ideal.span_le.mpr
    intro a ha
    rcases Set.mem_singleton_iff.mp ha with rfl
    exact Ideal.pow_mem_of_mem _ ((IsLocalRing.mem_maximalIdeal _).mpr ht) _ (Nat.succ_pos N)
  obtain ⟨e,he,heq,hep,E,hE⟩ :=
    artinian_exists_selected_localizationQuotient_factor Γ(X,U) (X.presheaf.stalk x) q J hJq
  refine ⟨e,he,?_,?_,E.trans (Ideal.quotEquivOfEq hJ),?_⟩
  · exact Eq.mp (congrArg (fun I : Ideal Γ(X,U) =>
        Ideal.Quotient.mk (I.map (Ideal.Quotient.mk J)) e = 1) hq) heq
  · intro p hp
    exact hep p (by simpa only [hq] using! hp)
  · intro b
    change Ideal.quotEquivOfEq hJ (E (Ideal.Quotient.mk _ (Ideal.Quotient.mk J b))) = _
    rw [hE]
    change Ideal.quotEquivOfEq hJ (Ideal.Quotient.mk (J.map γ) (γ b)) =
      Ideal.Quotient.mk (Ideal.span {t ^ (N+1)}) (γ b)
    exact Ideal.quotEquivOfEq_mk hJ (γ b)

end VasiuICM
#print axioms VasiuICM.affine_selected_stalkJet
