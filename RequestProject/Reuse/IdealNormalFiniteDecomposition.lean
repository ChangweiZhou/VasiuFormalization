import RequestProject.Reuse.IdealNormalSubmoduleOperators

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (I : Ideal A) (l t : Type*) [Fintype t] [DecidableEq t]
local notation "P" => ((l → A) × (t → A))

theorem idealNormalScalarElement_single (a : I) (j : t) :
    idealNormalScalarElement A I l t a (0,Pi.single j 1) = (0,Pi.single j a) := by
  apply Prod.ext
  · simp [idealNormalScalarElement]
  · funext i
    by_cases h : i=j
    · subst i; simp [idealNormalScalarElement]
    · simp [idealNormalScalarElement,h,Ne.symm h]

theorem idealNormalFiniteDecomposition (v : (l → A) × (t → I)) :
    v = (v.1,0) + ∑ j : t, idealNormalScalarElement A I l t (v.2 j) (0,Pi.single j 1) := by
  simp_rw [idealNormalScalarElement_single]
  apply Prod.ext
  · have hf : (∑ j : t, ((0 : l → A), Pi.single j (v.2 j))).1 = ∑ j : t, (0 : l → A) :=
      map_sum (LinearMap.fst A (l → A) (t → I)) _ _
    change v.1 = v.1 + _
    rw [hf]
    simp
  · have hs : (∑ j : t, ((0 : l → A), Pi.single j (v.2 j))).2 = ∑ j : t, Pi.single j (v.2 j) :=
      map_sum (LinearMap.snd A (l → A) (t → I)) _ _
    change v.2 = 0 + _
    rw [hs,zero_add]
    funext i
    simp [Finset.sum_apply]

theorem idealNormalSubmoduleFiniteDecomposition (v : (l → A) × (t → I)) :
    idealNormalCoordinateEquiv A I l t v = idealNormalCoordinateEquiv A I l t (v.1,0) +
      ∑ j : t, idealNormalSubmoduleScalarElement A I l t (v.2 j) (0,Pi.single j 1) := by
  have h := congrArg (idealNormalCoordinateEquiv A I l t) (idealNormalFiniteDecomposition A I l t v)
  simpa only [map_add,map_sum,idealNormalCoordinateEquiv_scalar] using! h

end VasiuICM
