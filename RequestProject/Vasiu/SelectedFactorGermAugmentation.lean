import RequestProject.Vasiu.SelectedJetFactorBaseAlgebra
import RequestProject.Vasiu.SelectedFactorAugmentation

/-! The canonical base algebra forces compatibility of ANY retained factor
algebra equivalence with the original germ and base-jet equivalences. -/
noncomputable section
universe u v w
namespace VasiuICM

theorem selectedFactor_baseComposite
    (R : Type u) (B : Type v) (S : Type w)
    [CommRing R] [CommRing B] [CommRing S] [Algebra R B]
    (I : Ideal R) (J : Ideal S) (γ : B →+* S)
    (e : B ⧸ I.map (algebraMap R B))
    (E : ((B ⧸ I.map (algebraMap R B)) ⧸ Ideal.span {1-e}) ≃+* (S ⧸ J))
    (G : (R ⧸ I) ≃ₐ[R ⧸ I] ((B ⧸ I.map (algebraMap R B)) ⧸ Ideal.span {1-e}))
    (F : (R ⧸ I) ≃+* (S ⧸ J))
    (hE : ∀ b : B, E (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ b)) = Ideal.Quotient.mk J (γ b))
    (hF : ∀ r : R, F (Ideal.Quotient.mk I r) = Ideal.Quotient.mk J (γ (algebraMap R B r))) :
    E.toRingHom.comp G.toRingHom = F.toRingHom := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro r
  change E (G (Ideal.Quotient.mk I r)) = F (Ideal.Quotient.mk I r)
  have hG := G.commutes (Ideal.Quotient.mk I r)
  change G (Ideal.Quotient.mk I r) = algebraMap (R ⧸ I)
    ((B ⧸ I.map (algebraMap R B)) ⧸ Ideal.span {1-e}) (Ideal.Quotient.mk I r) at hG
  rw [hG]
  change E (Ideal.Quotient.mk _ (algebraMap (R ⧸ I)
    (B ⧸ I.map (algebraMap R B)) (Ideal.Quotient.mk I r))) = _
  rw [Ideal.Quotient.algebraMap_quotient_map_quotient, hE, hF]

theorem selectedFactorAugmentation_eq_inverse_germ
    (R : Type u) (B : Type v) (S : Type w)
    [CommRing R] [CommRing B] [CommRing S] [Algebra R B]
    (I : Ideal R) (J : Ideal S) (γ : B →+* S)
    (e : B ⧸ I.map (algebraMap R B))
    (E : ((B ⧸ I.map (algebraMap R B)) ⧸ Ideal.span {1-e}) ≃+* (S ⧸ J))
    (G : (R ⧸ I) ≃ₐ[R ⧸ I] ((B ⧸ I.map (algebraMap R B)) ⧸ Ideal.span {1-e}))
    (F : (R ⧸ I) ≃+* (S ⧸ J))
    (hE : ∀ b : B, E (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ b)) = Ideal.Quotient.mk J (γ b))
    (hF : ∀ r : R, F (Ideal.Quotient.mk I r) = Ideal.Quotient.mk J (γ (algebraMap R B r)))
    (b : B) :
    selectedFactorAugmentation e G.symm (Ideal.Quotient.mk _ b) =
      F.symm (Ideal.Quotient.mk J (γ b)) := by
  have h := selectedFactor_baseComposite R B S I J γ e E G F hE hF
  have ha := RingHom.congr_fun h (G.symm (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ b)))
  change E (G (G.symm (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ b)))) =
    F (G.symm (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ b))) at ha
  rw [G.apply_symm_apply, hE] at ha
  apply F.injective
  change F (G.symm (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ b))) = _
  rw [F.apply_symm_apply]
  exact ha.symm

end VasiuICM
#print axioms VasiuICM.selectedFactor_baseComposite
#print axioms VasiuICM.selectedFactorAugmentation_eq_inverse_germ
