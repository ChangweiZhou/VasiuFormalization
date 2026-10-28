import RequestProject.Vasiu.CoefficientBaseChangeAway

/-! Naturality for the SAME canonical localized map. The denominator on the
right is definitionally the image of b ⊗ 1 under the base-changed map. -/
noncomputable section
universe u
open scoped TensorProduct
namespace VasiuICM
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {R S B C : Type u} [CommRing R] [CommRing S] [CommRing B] [CommRing C]
variable [Algebra R S] [Algebra R B] [Algebra R C]

theorem coefficientBaseChangeAway_naturality (ψ : B →ₐ[R] C) (b : B)
    (EB : (Localization.Away b ⊗[R] S) ≃ₐ[S]
      Localization.Away (b ⊗ₜ[R] (1 : S)))
    (EC : (Localization.Away (ψ b) ⊗[R] S) ≃ₐ[S]
      Localization.Away (ψ b ⊗ₜ[R] (1 : S)))
    (hEB : ∀ (a : B) (s : S),
      EB (algebraMap B (Localization.Away b) a ⊗ₜ[R] s) =
        algebraMap (B ⊗[R] S) (Localization.Away (b ⊗ₜ[R] (1 : S))) (a ⊗ₜ[R] s))
    (hEC : ∀ (a : C) (s : S),
      EC (algebraMap C (Localization.Away (ψ b)) a ⊗ₜ[R] s) =
        algebraMap (C ⊗[R] S) (Localization.Away (ψ b ⊗ₜ[R] (1 : S))) (a ⊗ₜ[R] s))
    (z : Localization.Away b ⊗[R] S) :
    EC (Algebra.TensorProduct.map (Localization.awayMapₐ ψ b) (AlgHom.id R S) z) =
      Localization.awayMap (Algebra.TensorProduct.map ψ (AlgHom.id R S)).toRingHom
        (b ⊗ₜ[R] (1 : S)) (EB z) := by
  let L := Algebra.TensorProduct.map (Localization.awayMapₐ ψ b) (AlgHom.id R S)
  let T := Localization.awayMap (Algebra.TensorProduct.map ψ (AlgHom.id R S)).toRingHom
    (b ⊗ₜ[R] (1 : S))
  have he : EC.toRingHom.comp L.toRingHom = T.comp EB.toRingHom := by
    apply Algebra.TensorProduct.ringHom_ext
    · apply IsLocalization.ringHom_ext (Submonoid.powers b)
      ext a
      change EC (Localization.awayMapₐ ψ b (algebraMap B (Localization.Away b) a) ⊗ₜ[R] (1 : S)) =
        T (EB (algebraMap B (Localization.Away b) a ⊗ₜ[R] (1 : S)))
      have ha : Localization.awayMapₐ ψ b (algebraMap B (Localization.Away b) a) =
          algebraMap C (Localization.Away (ψ b)) (ψ a) := by
        simp [Localization.awayMapₐ, IsLocalization.Away.mapₐ, IsLocalization.Away.map]
      rw [ha,hEC,hEB]
      simp [T,Localization.awayMap,IsLocalization.Away.map]
    · ext s
      change EC (Localization.awayMapₐ ψ b (1 : Localization.Away b) ⊗ₜ[R] s) =
        T (EB ((1 : Localization.Away b) ⊗ₜ[R] s))
      rw [map_one]
      have hb := hEB 1 s
      have hc := hEC 1 s
      simp only [map_one] at hb hc
      rw [hb,hc]
      simp [T,Localization.awayMap,IsLocalization.Away.map]
  exact RingHom.congr_fun he z

/-- The two canonical scalar-extension identifications are produced with
simultaneous naturality; no map/isomorphism comparison is supplied. -/
theorem exists_coefficientBaseChangeAway_naturality (ψ : B →ₐ[R] C) (b : B) :
    ∃ (EB : (Localization.Away b ⊗[R] S) ≃ₐ[S]
        Localization.Away (b ⊗ₜ[R] (1 : S)))
      (EC : (Localization.Away (ψ b) ⊗[R] S) ≃ₐ[S]
        Localization.Away (ψ b ⊗ₜ[R] (1 : S))),
      ∀ z : Localization.Away b ⊗[R] S,
        EC (Algebra.TensorProduct.map (Localization.awayMapₐ ψ b) (AlgHom.id R S) z) =
          Localization.awayMap (Algebra.TensorProduct.map ψ (AlgHom.id R S)).toRingHom
            (b ⊗ₜ[R] (1 : S)) (EB z) := by
  obtain ⟨EB,hEB⟩ := exists_coefficientBaseChangeAwayEquiv (R := R) (S := S) b
  obtain ⟨EC,hEC⟩ := exists_coefficientBaseChangeAwayEquiv (R := R) (S := S) (ψ b)
  exact ⟨EB,EC,coefficientBaseChangeAway_naturality ψ b EB EC hEB hEC⟩

end VasiuICM
#print axioms VasiuICM.coefficientBaseChangeAway_naturality
#print axioms VasiuICM.exists_coefficientBaseChangeAway_naturality
