import RequestProject.Reuse.NormalCoordinateOriginalReduction

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (l t : Type*)
  (P : Type*) [AddCommGroup P] [Module A P]
  (Q : Submodule A P) (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))
  (hIJ : Ideal.comap f J = I)
local notation "CB" => ((l → B) × (t → B))
local notation "QB" => LinearMap.range (idealNormalInclusion B J l t)

def normalOriginalSourceReduction : P →ₛₗ[f] CB :=
  (finiteCoordinateReduction A B f l t).comp e.symm.toLinearMap

include hQ hIJ in
theorem normalOriginalSourceReduction_preimage :
    (LinearMap.range (idealNormalInclusion B J l t)).comap (normalOriginalSourceReduction A B f l t P e) = Q := by
  ext v
  change e.symm v ∈ (LinearMap.range (idealNormalInclusion B J l t)).comap (finiteCoordinateReduction A B f l t) ↔ v ∈ Q
  rw [idealNormalCoordinate_preimage A B f I J l t hIJ, ← hQ]
  change e (e.symm v) ∈ Q ↔ v ∈ Q
  rw [e.apply_symm_apply]

def normalOriginalSourceQReduction : Q →ₛₗ[f] QB :=
  ((normalOriginalSourceReduction A B f l t P e).comp Q.subtype).codRestrict QB (by
    intro q
    change (q:P) ∈ (LinearMap.range (idealNormalInclusion B J l t)).comap (normalOriginalSourceReduction A B f l t P e)
    rw [normalOriginalSourceReduction_preimage A B f I J l t P Q e hQ hIJ]
    exact q.property)

theorem normalOriginalSourceQReduction_coe (q : Q) :
    (normalOriginalSourceQReduction A B f I J l t P Q e hQ hIJ q : CB) =
      normalOriginalSourceReduction A B f l t P e q := rfl

theorem normalOriginalSourceReduction_surjective (hf : Function.Surjective f) :
    Function.Surjective (normalOriginalSourceReduction A B f l t P e) :=
  (finiteCoordinateReduction_surjective A B f hf l t).comp e.symm.surjective

theorem normalOriginalSourceQReduction_surjective (hf : Function.Surjective f) :
    Function.Surjective (normalOriginalSourceQReduction A B f I J l t P Q e hQ hIJ) := by
  intro q
  obtain ⟨v, hv⟩ := normalOriginalSourceReduction_surjective A B f l t P e hf (q:CB)
  have hm : v ∈ Q := by
    rw [← normalOriginalSourceReduction_preimage A B f I J l t P Q e hQ hIJ]
    change normalOriginalSourceReduction A B f l t P e v ∈ QB
    rw [hv]
    exact q.property
  exact ⟨⟨v,hm⟩, Subtype.ext hv⟩

end VasiuICM
