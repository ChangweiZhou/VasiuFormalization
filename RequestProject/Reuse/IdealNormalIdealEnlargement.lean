import RequestProject.Reuse.IdealNormalSubmoduleOperators
import RequestProject.Reuse.IdealNormalCoordinatePreimage
import Mathlib.RingTheory.Ideal.Operations

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (H I : Ideal A) (hHI : H ≤ I) (l t : Type*)

include hHI in
theorem idealNormalInclusion_mono :
    LinearMap.range (idealNormalInclusion A H l t) ≤ LinearMap.range (idealNormalInclusion A I l t) := by
  intro v hv
  rw [idealNormalInclusion_mem_iff] at hv ⊢
  exact fun j => hHI (hv j)

def idealNormalIdealInclusion :
    LinearMap.range (idealNormalInclusion A H l t) →ₗ[A] LinearMap.range (idealNormalInclusion A I l t) :=
  Submodule.inclusion (idealNormalInclusion_mono A H I hHI l t)

theorem idealNormalIdealInclusion_coe (q : LinearMap.range (idealNormalInclusion A H l t)) :
    (idealNormalIdealInclusion A H I hHI l t q : (l → A) × (t → A)) = q := rfl

theorem idealNormal_ideal_smul_top_le :
    I • (⊤ : Submodule A ((l → A) × (t → A))) ≤ LinearMap.range (idealNormalInclusion A I l t) := by
  apply Submodule.smul_le.mpr
  intro a ha v hv
  exact ⟨idealNormalScalarElement A I l t ⟨a,ha⟩ v, idealNormalScalarElement_inclusion A I l t ⟨a,ha⟩ v⟩

include hHI in
theorem idealNormalIdealEnlargement_sup [Fintype t] :
    LinearMap.range (idealNormalInclusion A H l t) ⊔ I • (⊤ : Submodule A ((l → A) × (t → A))) =
      LinearMap.range (idealNormalInclusion A I l t) := by
  classical
  apply le_antisymm
  · exact sup_le (idealNormalInclusion_mono A H I hHI l t) (idealNormal_ideal_smul_top_le A I l t)
  · intro v hv
    have hvI := (idealNormalInclusion_mem_iff A I l t v).mp hv
    have hl : (v.1, (0 : t → A)) ∈ LinearMap.range (idealNormalInclusion A H l t) := by
      apply (idealNormalInclusion_mem_iff A H l t _).mpr
      intro j
      exact H.zero_mem
    have he : ((0 : l → A), v.2) = ∑ j : t, v.2 j • ((0 : l → A), (Pi.single j (1:A) : t → A)) := by
      apply Prod.ext
      · have hh : (∑ j : t, v.2 j • ((0 : l → A), (Pi.single j (1:A) : t → A))).1 =
            ∑ j : t, (v.2 j • ((0 : l → A), (Pi.single j (1:A) : t → A))).1 :=
          map_sum (LinearMap.fst A (l → A) (t → A)) _ _
        change 0 = _
        rw [hh]
        simp
      · have hh : (∑ j : t, v.2 j • ((0 : l → A), (Pi.single j (1:A) : t → A))).2 =
            ∑ j : t, (v.2 j • ((0 : l → A), (Pi.single j (1:A) : t → A))).2 :=
          map_sum (LinearMap.snd A (l → A) (t → A)) _ _
        change v.2 = _
        rw [hh]
        funext j
        simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    have hr : ((0 : l → A), v.2) ∈ I • (⊤ : Submodule A ((l → A) × (t → A))) := by
      rw [he]
      exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem_smul (hvI j) (by trivial))
    exact Submodule.mem_sup.mpr ⟨(v.1,0),hl,(0,v.2),hr,by ext i <;> simp⟩

end VasiuICM
