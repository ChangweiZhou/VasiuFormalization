import RequestProject.Vasiu.DeuringThreeLocalizedOriginMap
import Mathlib.RingTheory.Ideal.Span

/-! Literal two-coordinate kernel ideal on the constructed H-neighborhood.
This does not assert that this neighborhood covers the entire global kernel. -/
namespace VasiuICM.DeuringThreeCandidate
variable {R : Type*} [CommRing R]

theorem originL_of_source_relation (a b u v : R)
    (hs : v * originG a b u v = u ^ 3) :
    originL a b u v = 1 + a * u + b * u ^ 3 := by
  calc
    _ = 1 + a * u + b * (v * originG a b u v) := by
      unfold originL originG
      ring
    _ = _ := by rw [hs]

theorem origin_parameter_certificate (a b u v h : R)
    (hs : v * originG a b u v = u ^ 3)
    (hh : originH a b u v * h = 1) :
    u = ((1 - a * u) * originH a b u v) * (u * originL a b u v * h) +
      ((a ^ 2 - b * u + a * b * u ^ 2) * originH a b u v) * (u ^ 3 * h) := by
  have hu : u = (1 - a * u) * (u * originL a b u v) +
      (a ^ 2 - b * u + a * b * u ^ 2) * u ^ 3 := by
    rw [originL_of_source_relation a b u v hs]
    ring
  calc
    u = u * (originH a b u v * h) := by rw [hh, mul_one]
    _ = ((1 - a * u) * (u * originL a b u v) +
        (a ^ 2 - b * u + a * b * u ^ 2) * u ^ 3) * (originH a b u v * h) :=
      congrArg (fun z => z * (originH a b u v * h)) hu
    _ = _ := by ring

theorem origin_output_ideal (a b u v h : R)
    (hs : v * originG a b u v = u ^ 3)
    (hh : originH a b u v * h = 1) :
    Ideal.span ({u * originL a b u v * h, u ^ 3 * h} : Set R) =
      Ideal.span ({u} : Set R) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact (Ideal.span ({u} : Set R)).mul_mem_right h
        ((Ideal.span ({u} : Set R)).mul_mem_right _ (Ideal.subset_span (Set.mem_singleton u)))
    · apply (Ideal.span ({u} : Set R)).mul_mem_right h
      rw [pow_succ]
      exact (Ideal.span ({u} : Set R)).mul_mem_left _ (Ideal.subset_span (Set.mem_singleton u))
  · apply Ideal.span_le.mpr
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    have hm :
        ((1 - a * u) * originH a b u v) * (u * originL a b u v * h) +
          ((a ^ 2 - b * u + a * b * u ^ 2) * originH a b u v) * (u ^ 3 * h) ∈
        Ideal.span ({u * originL a b u v * h, u ^ 3 * h} : Set R) := by
      apply Ideal.add_mem
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    exact (congrArg (fun z => z ∈
      Ideal.span ({u * originL a b u v * h, u ^ 3 * h} : Set R))
      (origin_parameter_certificate a b u v h hs hh)).mpr hm

noncomputable section
universe u
variable {A : Type u} [CommRing A] (a b : A)

theorem localizedOrigin_kernel_coordinate_ideal :
    Ideal.span ({originOutputU a b, originOutputV a b} : Set (LocalizedOrigin a b)) =
      Ideal.span ({originLocalizedU a b} : Set (LocalizedOrigin a b)) :=
  origin_output_ideal (originLocalizedBase a b a) (originLocalizedBase a b b)
    (originLocalizedU a b) (originLocalizedV a b) (originInvH a b)
    (originLocalized_source_equation a b) (originLocalized_inverse a b)

end
end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.origin_parameter_certificate
#print axioms VasiuICM.DeuringThreeCandidate.origin_output_ideal
#print axioms VasiuICM.DeuringThreeCandidate.localizedOrigin_kernel_coordinate_ideal
