import Mathlib.RingTheory.Ideal.Span

/-! A surjective conormal map on a principal ideal has a unit coefficient
relative to the retained differential frame. These explicit intermediate
hypotheses are supplied by the actual diagonal/localization producers. -/
noncomputable section
namespace VasiuICM
variable {L T M : Type*} [CommRing L] [CommRing T] [AddCommGroup M]
  [Module L M] [Module T M]

theorem principalConormal_coefficient_isUnit
    (μ : L →+* T) (hact : ∀ a w, (a • w : M) = μ a • w)
    (I : Ideal L) (t : L) (ht : t ∈ I) (hI : I = Ideal.span {t})
    (F : I →ₗ[L] M) (hF : Function.Surjective F) (e : M ≃ₗ[T] T) :
    IsUnit (e (F ⟨t,ht⟩)) := by
  obtain ⟨z,hz⟩ := hF (e.symm 1)
  have hzI : (z : L) ∈ Ideal.span {t} := hI ▸ z.property
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp hzI
  have heq : a • (⟨t,ht⟩ : I) = z := by
    apply Subtype.ext
    exact ha
  have hone : μ a * e (F ⟨t,ht⟩) = 1 := by
    calc
      μ a * e (F ⟨t,ht⟩) = e (μ a • F ⟨t,ht⟩) := (e.map_smul _ _).symm
      _ = e (F (a • ⟨t,ht⟩)) := by rw [F.map_smul,hact]
      _ = 1 := by rw [heq,hz,e.apply_symm_apply]
  exact IsUnit.of_mul_eq_one_right (μ a) hone

theorem principalConormal_coefficient_ideal
    (μ : L →+* T) (hact : ∀ a w, (a • w : M) = μ a • w)
    (I : Ideal L) (t : L) (ht : t ∈ I) (hI : I = Ideal.span {t})
    (F : I →ₗ[L] M) (hF : Function.Surjective F) (e : M ≃ₗ[T] T)
    (a r : L) (hr : r ∈ I) (hra : r = t*a) :
    Ideal.span {μ a} = Ideal.span {e (F ⟨r,hr⟩)} := by
  have hu := principalConormal_coefficient_isUnit μ hact I t ht hI F hF e
  have heq : (⟨r,hr⟩ : I) = a • (⟨t,ht⟩ : I) := by
    apply Subtype.ext
    change r = a*t
    rw [hra,mul_comm t a]
  have hcoeff : e (F ⟨r,hr⟩) = μ a * e (F ⟨t,ht⟩) := by
    rw [heq,F.map_smul,hact,e.map_smul]
    rfl
  rw [hcoeff,Ideal.span_singleton_mul_right_unit hu]

end VasiuICM
#print axioms VasiuICM.principalConormal_coefficient_isUnit
#print axioms VasiuICM.principalConormal_coefficient_ideal

