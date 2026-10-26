import RequestProject.Vasiu.AbelianIdentityCartierChart
import RequestProject.Vasiu.FieldSectionPointPrime

/-! Literal original identity parameter from a fixed actual Cartier chart.
The localization proof is extracted from exact baseline ea7784c
AbelianIdentityStalkDVR.lean, blob 9d0e74dac2f54decbd4886d67f1fc3ba5983f442.
Unused DVR/frame producers are omitted; the existential wrapper invokes the
actual regular Cartier-chart producer only once. Supplied chart t is unchanged.
-/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry IsLocalRing nonZeroDivisors
namespace VasiuICM.AbelianSchemeCore

variable {K : Type u} [Field K]
  (A : AbelianSchemeCore (Spec (CommRingCat.of K)))
  [SmoothOfRelativeDimension 1 A.hom]

theorem identity_stalk_regular_parameter_of_chart
    (s : Spec (CommRingCat.of K))
    (V : (Spec (CommRingCat.of K)).affineOpens) (U : A.carrier.affineOpens)
    (hs : s ∈ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1)
    (t : Γ(A.carrier, U.1)) (ht : t ∈ nonZeroDivisors Γ(A.carrier, U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t}) :
    ∃ hx : A.one s ∈ U.1,
      A.carrier.presheaf.germ U.1 (A.one s) hx t ∈
        nonZeroDivisors (A.carrier.presheaf.stalk (A.one s)) ∧
      maximalIdeal (A.carrier.presheaf.stalk (A.one s)) =
        Ideal.span {A.carrier.presheaf.germ U.1 (A.one s) hx t} := by
  have hx : A.one s ∈ U.1 := by
    change s ∈ A.one ⁻¹ᵁ U.1
    rw [hpre]
    exact hs
  letI := A.carrier.presheaf.algebra_section_stalk ⟨A.one s, hx⟩
  let P := (U.2.primeIdealOf ⟨A.one s, hx⟩).asIdeal
  letI : P.IsPrime := (U.2.primeIdealOf ⟨A.one s, hx⟩).isPrime
  letI := U.2.isLocalization_stalk ⟨A.one s, hx⟩
  have hP : P = A.one.ker.ideal U :=
    (IdentityChart.sectionIdeal_eq_primeIdealOf A.one U V hpre s hs).symm
  let f := algebraMap Γ(A.carrier, U.1) (A.carrier.presheaf.stalk (A.one s))
  refine ⟨hx, IsLocalization.nonZeroDivisors_le_comap P.primeCompl _ ht, ?_⟩
  change maximalIdeal (A.carrier.presheaf.stalk (A.one s)) = Ideal.span {f t}
  calc
    maximalIdeal (A.carrier.presheaf.stalk (A.one s)) = P.map f :=
      (IsLocalization.AtPrime.map_eq_maximalIdeal P _).symm
    _ = (Ideal.span {t}).map f := congrArg (fun I => I.map f) (hP.trans hI)
    _ = Ideal.span {f t} := by rw [Ideal.map_span, Set.image_singleton]

theorem identity_stalk_nonzero_nonunit_of_chart
    (s : Spec (CommRingCat.of K))
    (V : (Spec (CommRingCat.of K)).affineOpens) (U : A.carrier.affineOpens)
    (hs : s ∈ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1)
    (t : Γ(A.carrier, U.1)) (ht : t ∈ nonZeroDivisors Γ(A.carrier, U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t}) :
    ∃ hx : A.one s ∈ U.1,
      A.carrier.presheaf.germ U.1 (A.one s) hx t ≠ 0 ∧
      ¬ IsUnit (A.carrier.presheaf.germ U.1 (A.one s) hx t) := by
  obtain ⟨hx, hreg, hmax⟩ := A.identity_stalk_regular_parameter_of_chart s V U hs hpre t ht hI
  refine ⟨hx, nonZeroDivisors.ne_zero hreg, ?_⟩
  have hm : A.carrier.presheaf.germ U.1 (A.one s) hx t ∈
      maximalIdeal (A.carrier.presheaf.stalk (A.one s)) := by
    rw [hmax]
    exact Ideal.subset_span (Set.mem_singleton _)
  exact (mem_maximalIdeal _).mp hm

theorem exists_identity_stalk_nonzero_nonunit (s : Spec (CommRingCat.of K)) :
    ∃ t : A.carrier.presheaf.stalk (A.one s), t ≠ 0 ∧ ¬ IsUnit t := by
  obtain ⟨V, U, hs, hUV, hpre, t, ht, hI⟩ := A.exists_identity_cartier_affineChart s
  obtain ⟨hx, hne, hnu⟩ := A.identity_stalk_nonzero_nonunit_of_chart s V U hs hpre t ht hI
  exact ⟨A.carrier.presheaf.germ U.1 (A.one s) hx t, hne, hnu⟩

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identity_stalk_regular_parameter_of_chart
#print axioms VasiuICM.AbelianSchemeCore.identity_stalk_nonzero_nonunit_of_chart
#print axioms VasiuICM.AbelianSchemeCore.exists_identity_stalk_nonzero_nonunit
