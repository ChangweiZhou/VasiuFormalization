import RequestProject.Reuse.NormalOriginalSourceMorphismReduction

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (r : A →+* B)
  (I : Ideal A) (J : Ideal B) (hr : Function.Surjective r) (hIJ : Ideal.comap r J = I)
  (l t l' t' : Type*) [Fintype l] [Fintype t]
  (P P' : Type*) [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P']
  (Q : Submodule A P) (Q' : Submodule A P')
  (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (e' : ((l' → A) × (t' → A)) ≃ₗ[A] P')
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hQ' : Q'.comap e'.toLinearMap = LinearMap.range (idealNormalInclusion A I l' t'))
  (g : P →ₗ[A] P') (hg : ∀ q : Q, g q ∈ Q')
local notation "QB" => LinearMap.range (idealNormalInclusion B J l t)
local notation "QB'" => LinearMap.range (idealNormalInclusion B J l' t')

include hr hIJ hQ hQ' hg in
theorem normalOriginalSourceMorphismReduction_preserves (q : QB) :
    normalOriginalSourceMorphismReduction A B r l t l' t' P P' e e' g q ∈ QB' := by
  obtain ⟨v,hv⟩ := normalOriginalSourceQReduction_surjective A B r I J l t P Q e hQ hIJ hr q
  have hm := hg v
  rw [← normalOriginalSourceReduction_preimage A B r I J l' t' P' Q' e' hQ' hIJ] at hm
  change normalOriginalSourceReduction A B r l' t' P' e' (g v) ∈ QB' at hm
  rw [← normalOriginalSourceMorphismReduction_readback A B r l t l' t' P P' e e' g v] at hm
  change normalOriginalSourceMorphismReduction A B r l t l' t' P P' e e' g
    (normalOriginalSourceQReduction A B r I J l t P Q e hQ hIJ v : (l → B) × (t → B)) ∈ QB' at hm
  rw [hv] at hm
  exact hm

def normalOriginalSourceQMorphismReduction : QB →ₗ[B] QB' :=
  ((normalOriginalSourceMorphismReduction A B r l t l' t' P P' e e' g).comp
    (LinearMap.range (idealNormalInclusion B J l t)).subtype).codRestrict QB'
      (normalOriginalSourceMorphismReduction_preserves A B r I J hr hIJ l t l' t' P P' Q Q' e e' hQ hQ' g hg)

theorem normalOriginalSourceQMorphismReduction_coe (q : QB) :
    (normalOriginalSourceQMorphismReduction A B r I J hr hIJ l t l' t' P P' Q Q' e e' hQ hQ' g hg q : (l' → B) × (t' → B)) =
      normalOriginalSourceMorphismReduction A B r l t l' t' P P' e e' g q := rfl

end VasiuICM
