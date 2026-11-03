import RequestProject.Reuse.NormalCoordinateSubmoduleEquiv
import RequestProject.Reuse.IdealNormalSubmoduleReduction
import RequestProject.Reuse.IdealNormalReductionLift

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
  (I : Ideal A) (J : Ideal B) (l t : Type*)
  (P : Type*) [AddCommGroup P] [Module B P]
  (Q : Submodule B P) (e : ((l → B) × (t → B)) ≃ₗ[B] P)
  (hQ : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion B J l t))
  (hIJ : Ideal.comap f J = I)
local notation "C" => ((l → A) × (t → A))
local notation "Q0" => LinearMap.range (idealNormalInclusion A I l t)

def normalCoordinateOriginalReduction : C →ₛₗ[f] P :=
  e.toLinearMap.comp (finiteCoordinateReduction A B f l t)

def normalCoordinateOriginalQReduction : Q0 →ₛₗ[f] Q :=
  (normalCoordinateSubmoduleEquiv B P J l t Q e hQ).toLinearMap.comp
    (idealNormalSubmoduleReduction A B f I J l t hIJ)

theorem normalCoordinateOriginalQReduction_coe (q : Q0) :
    (normalCoordinateOriginalQReduction A B f I J l t P Q e hQ hIJ q : P) =
      normalCoordinateOriginalReduction A B f l t P e (q : C) := rfl

include hQ hIJ in
theorem normalCoordinateOriginalReduction_preimage :
    Q.comap (normalCoordinateOriginalReduction A B f l t P e) = Q0 := by
  change (Q.comap e.toLinearMap).comap (finiteCoordinateReduction A B f l t) = Q0
  rw [hQ]
  exact idealNormalCoordinate_preimage A B f I J l t hIJ

theorem normalCoordinateOriginalReduction_surjective (hf : Function.Surjective f) :
    Function.Surjective (normalCoordinateOriginalReduction A B f l t P e) :=
  e.surjective.comp (finiteCoordinateReduction_surjective A B f hf l t)

theorem normalCoordinateOriginalQReduction_surjective (hf : Function.Surjective f) :
    Function.Surjective (normalCoordinateOriginalQReduction A B f I J l t P Q e hQ hIJ) := by
  intro q
  obtain ⟨v, hv⟩ := normalCoordinateOriginalReduction_surjective A B f l t P e hf (q : P)
  have hmem : v ∈ Q0 := by
    rw [← normalCoordinateOriginalReduction_preimage A B f I J l t P Q e hQ hIJ]
    change normalCoordinateOriginalReduction A B f l t P e v ∈ Q
    rw [hv]
    exact q.property
  refine ⟨⟨v, hmem⟩, ?_⟩
  apply Subtype.ext
  exact (normalCoordinateOriginalQReduction_coe A B f I J l t P Q e hQ hIJ ⟨v,hmem⟩).trans hv

end VasiuICM
