import RequestProject.Vasiu.CanonicalAwayBijectiveLocalization

/-! Canonical localized-map bijectivity transports along an exact square
of ring equivalences, retaining the actual denominator. -/
noncomputable section
universe u v w z
namespace VasiuICM

 theorem canonicalAway_bijective_of_equiv_square
    {B : Type u} {C : Type v} {B' : Type w} {C' : Type z}
    [CommRing B] [CommRing C] [CommRing B'] [CommRing C']
    (ψ : B →+* C) (φ : B' →+* C') (e : B ≃+* B') (f : C ≃+* C')
    (h : ∀ x, f (ψ x) = φ (e x)) (b : B)
    (hφ : Function.Bijective (Localization.awayMap φ (e b))) :
    Function.Bijective (Localization.awayMap ψ b) := by
  let E : Localization.Away b ≃+* Localization.Away (e b) :=
    IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers b)
      (T := Submonoid.powers (e b)) (Localization.Away b)
      (Localization.Away (e b)) e (Submonoid.map_powers e.toMonoidHom b)
  let F : Localization.Away (ψ b) ≃+* Localization.Away (φ (e b)) :=
    IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers (ψ b))
      (T := Submonoid.powers (φ (e b))) (Localization.Away (ψ b))
      (Localization.Away (φ (e b))) f (by rw [Submonoid.map_powers]; exact congrArg Submonoid.powers (h b))
  have he : F.toRingHom.comp (Localization.awayMap ψ b) =
      (Localization.awayMap φ (e b)).comp E.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers b)
    ext x
    change F (Localization.awayMap ψ b (algebraMap B (Localization.Away b) x)) =
      Localization.awayMap φ (e b) (E (algebraMap B (Localization.Away b) x))
    have hψx : Localization.awayMap ψ b (algebraMap B (Localization.Away b) x) =
        algebraMap C (Localization.Away (ψ b)) (ψ x) := by
      simp [Localization.awayMap,IsLocalization.Away.map]
    rw [hψx]
    dsimp only [F,E]
    rw [IsLocalization.ringEquivOfRingEquiv_eq,IsLocalization.ringEquivOfRingEquiv_eq]
    rw [h x]
    simp [Localization.awayMap,IsLocalization.Away.map]
  have hb : Function.Bijective (F.toRingHom.comp (Localization.awayMap ψ b)) := by
    rw [he]
    exact hφ.comp E.bijective
  exact (Function.Bijective.of_comp_iff' F.bijective _).mp hb

end VasiuICM
#print axioms VasiuICM.canonicalAway_bijective_of_equiv_square
