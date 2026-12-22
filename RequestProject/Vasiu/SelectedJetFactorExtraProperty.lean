import RequestProject.Vasiu.SelectedJetFactorBaseAlgebra

/-! Retain one produced factor, its canonical base algebra, and an additional
property of that SAME idempotent. -/
noncomputable section
universe u v w
namespace VasiuICM

def SelectedJetFactorOverBaseWithProperty (R : Type u) (B : Type v) (S : Type w)
    [CommRing R] [CommRing B] [CommRing S] [Algebra R B]
    (γ : B →+* S) (q : Ideal B) (I : Ideal R) (t : S) (N : ℕ)
    (P : (B ⧸ I.map (algebraMap R B)) → Prop) : Prop :=
  ∃ e : B ⧸ I.map (algebraMap R B), IsIdempotentElem e ∧
    Ideal.Quotient.mk (q.map (Ideal.Quotient.mk _)) e = 1 ∧
    (∀ p : MaximalSpectrum (B ⧸ I.map (algebraMap R B)),
      p.asIdeal ≠ q.map (Ideal.Quotient.mk _) → Ideal.Quotient.mk p.asIdeal e = 0) ∧
    ∃ E : ((B ⧸ I.map (algebraMap R B)) ⧸ Ideal.span {1-e}) ≃+*
        (S ⧸ Ideal.span {t ^ (N+1)}),
      (∀ b : B, E (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ b)) = Ideal.Quotient.mk _ (γ b)) ∧
      Nonempty ((R ⧸ I) ≃ₐ[R ⧸ I]
        ((B ⧸ I.map (algebraMap R B)) ⧸ Ideal.span {1-e})) ∧ P e

theorem selectedJetFactor_with_property
    (R : Type u) (B : Type v) (S : Type w)
    [CommRing R] [CommRing B] [CommRing S] [Algebra R B]
    (γ : B →+* S) (q : Ideal B) (I : Ideal R) (t : S) (N : ℕ)
    (P : (B ⧸ I.map (algebraMap R B)) → Prop)
    (h : SelectedJetFactorOverBase R B S γ q I t N)
    (hP : ∀ e, IsIdempotentElem e →
      Ideal.Quotient.mk (q.map (Ideal.Quotient.mk _)) e = 1 → P e) :
    SelectedJetFactorOverBaseWithProperty R B S γ q I t N P := by
  obtain ⟨e,he,hq,hp,E,hE,G⟩ := h
  exact ⟨e,he,hq,hp,E,hE,G,hP e he hq⟩

theorem quotientEquivOfEq_selected_residue
    {B : Type u} [CommRing B] (J I q : Ideal B) (h : J = I) (e : B ⧸ J)
    (he : Ideal.Quotient.mk (q.map (Ideal.Quotient.mk J)) e = 1) :
    Ideal.Quotient.mk (q.map (Ideal.Quotient.mk I)) (Ideal.quotEquivOfEq h e) = 1 := by
  subst I
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective e
  simpa only [Ideal.quotEquivOfEq_mk] using! he

end VasiuICM
#print axioms VasiuICM.selectedJetFactor_with_property
#print axioms VasiuICM.quotientEquivOfEq_selected_residue
