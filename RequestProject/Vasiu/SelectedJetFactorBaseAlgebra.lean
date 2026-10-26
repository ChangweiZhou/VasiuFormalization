import RequestProject.Vasiu.AffineSelectedStalkJet
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Upgrade the selected factor using its CANONICAL quotient-base action.
The comparison is proved on all original coefficients, not transported as a
new arbitrary scalar action. -/
noncomputable section
universe u v w
namespace VasiuICM

def SelectedJetFactorOverBase (R : Type u) (B : Type v) (S : Type w)
    [CommRing R] [CommRing B] [CommRing S] [Algebra R B]
    (γ : B →+* S) (q : Ideal B) (I : Ideal R) (t : S) (N : ℕ) : Prop :=
  ∃ e : B ⧸ I.map (algebraMap R B), IsIdempotentElem e ∧
    Ideal.Quotient.mk (q.map (Ideal.Quotient.mk _)) e = 1 ∧
    (∀ p : MaximalSpectrum (B ⧸ I.map (algebraMap R B)),
      p.asIdeal ≠ q.map (Ideal.Quotient.mk _) → Ideal.Quotient.mk p.asIdeal e = 0) ∧
    ∃ E : ((B ⧸ I.map (algebraMap R B)) ⧸ Ideal.span {1-e}) ≃+*
        (S ⧸ Ideal.span {t ^ (N+1)}),
      (∀ b : B, E (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ b)) = Ideal.Quotient.mk _ (γ b)) ∧
      Nonempty ((R ⧸ I) ≃ₐ[R ⧸ I]
        ((B ⧸ I.map (algebraMap R B)) ⧸ Ideal.span {1-e}))

theorem selectedJetFactor_overBase
    (R : Type u) (B : Type v) (S : Type w)
    [CommRing R] [CommRing B] [CommRing S] [Algebra R B]
    (γ : B →+* S) (q : Ideal B) (I : Ideal R) (t : S) (N : ℕ)
    (hselected : SelectedJetFactor B S γ q (I.map (algebraMap R B)) t N)
    (F : (R ⧸ I) ≃+* (S ⧸ Ideal.span {t ^ (N+1)}))
    (hF : ∀ r : R, F (Ideal.Quotient.mk I r) =
      Ideal.Quotient.mk _ (γ (algebraMap R B r))) :
    SelectedJetFactorOverBase R B S γ q I t N := by
  obtain ⟨e, he, hq, hp, E, hE⟩ := hselected
  let G : (R ⧸ I) ≃ₐ[R ⧸ I]
      ((B ⧸ I.map (algebraMap R B)) ⧸ Ideal.span {1-e}) :=
    { F.trans E.symm with
      commutes' := by
        intro a
        change E.symm (F a) = algebraMap (R ⧸ I)
          ((B ⧸ I.map (algebraMap R B)) ⧸ Ideal.span {1-e}) a
        apply E.injective
        rw [E.apply_symm_apply]
        obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
        rw [hF]
        change Ideal.Quotient.mk _ (γ (algebraMap R B r)) =
          E (Ideal.Quotient.mk _ (algebraMap (R ⧸ I)
            (B ⧸ I.map (algebraMap R B)) (Ideal.Quotient.mk I r)))
        rw [Ideal.Quotient.algebraMap_quotient_map_quotient, hE] }
  exact ⟨e,he,hq,hp,E,hE,⟨G⟩⟩

end VasiuICM
#print axioms VasiuICM.selectedJetFactor_overBase
