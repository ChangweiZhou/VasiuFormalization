import RequestProject.Vasiu.OriginalPoleHighestCoefficient
import Mathlib.Data.Finset.Max

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped BigOperators
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- Actual finite independence of normalized sections at DISTINCT positive
pole weights ≥2, together with constants. Maximal nonzero support eliminates
the highest coefficient; no field or reduced-base hypothesis is used. -/
theorem identityComplement_finite_distinct_poles_independent
    (U : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ U.1 = ⊤)
    (t : Γ(A.carrier,U.1)) (ht : t ∈ nonZeroDivisors Γ(A.carrier,U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t})
    (ξ : ∀ n : ℕ, Γ((A.one.ker ^ n).toModules,U.1))
    (hξ : ∀ n, IsFrameOn (ξ n) U.1)
    (he : ∀ n, Hom.app (A.one.ker ^ n).toModulesι U.1 (ξ n) = t^n)
    (hconst : Function.Injective (A.identityDivisorBaseConstants 1 ⊤))
    {ι : Type v} [Fintype ι] (w : ι → ℕ) (hw : ∀ i, 2 ≤ w i)
    (hwinj : Function.Injective w)
    (s : ∀ i, Γ((pushforward A.hom).obj (A.identityDivisorModule (w i)),⊤))
    (hs : ∀ i, A.identityDivisorLeadingCoefficient (w i) U ⟨⊤,isAffineOpen_top S⟩
      le_top hpre (ξ (w i)) (s i) = 1)
    (a : Γ(S,⊤)) (c : ι → Γ(S,⊤))
    (hrel : (A.hom.appLE ⊤ A.identityComplement (by simp)).hom a +
      ∑ i, (A.hom.appLE ⊤ A.identityComplement (by simp)).hom (c i) *
        A.identityDivisorOffIdentityCoordinate (w i) A.identityComplement (fun _ h => h) (s i) = 0) :
    a = 0 ∧ ∀ i, c i = 0 := by
  classical
  let ρ := (A.hom.appLE ⊤ A.identityComplement (by simp)).hom
  have hself (n : ℕ) (z : Γ((pushforward A.hom).obj (A.identityDivisorModule n),⊤)) :
      A.identityDivisorBaseOrderMap (le_refl n) z = z := by
    apply A.identityComplement_coordinate_injective U hpre t ht hI n (ξ n) (hξ n)
    exact A.identityDivisorOffIdentityCoordinate_order A.identityComplement (fun _ h => h)
      (le_refl n) z
  have hc : ∀ i, c i = 0 := by
    by_contra hn
    obtain ⟨i,hi⟩ := not_forall.mp hn
    let T : Finset ι := Finset.univ.filter (fun i => c i ≠ 0)
    have hT : T.Nonempty := ⟨i,by simp [T,hi]⟩
    obtain ⟨j,hj,hmax⟩ := T.exists_max_image w hT
    obtain ⟨k,hk⟩ : ∃ k, w j = k+2 := ⟨w j-2,by have := hw j; omega⟩
    let jT : T := ⟨j,hj⟩
    have hwT (i : T) : w i ≤ k+2 := by rw [← hk]; exact hmax i i.property
    have hother (i : T) (hij : i ≠ jT) : w i ≤ k+1 := by
      have hle := hwT i
      have hne : w i ≠ w j := by
        intro heq
        apply hij
        exact Subtype.ext (hwinj heq)
      rw [hk] at hne
      omega
    have hhigh : A.identityDivisorLeadingCoefficient (k+2) U ⟨⊤,isAffineOpen_top S⟩
        le_top hpre (ξ (k+2))
        (A.identityDivisorBaseOrderMap (hwT jT) (s jT)) = 1 := by
      have hjweight : w jT = k+2 := hk
      have hnorm {m n : ℕ} (hmn : m = n) (hle : m ≤ n)
          (v : Γ((pushforward A.hom).obj (A.identityDivisorModule m),⊤)) :
          A.identityDivisorLeadingCoefficient n U ⟨⊤,isAffineOpen_top S⟩
            le_top hpre (ξ n) (A.identityDivisorBaseOrderMap hle v) =
          A.identityDivisorLeadingCoefficient m U ⟨⊤,isAffineOpen_top S⟩
            le_top hpre (ξ m) v := by
        subst n
        rw [hself]
      exact (hnorm hjweight (hwT jT) (s jT)).trans (hs jT)
    have hsum : (∑ i : T, ρ (c i) *
        A.identityDivisorOffIdentityCoordinate (w i) A.identityComplement (fun _ h => h) (s i)) =
        ∑ i : ι, ρ (c i) *
          A.identityDivisorOffIdentityCoordinate (w i) A.identityComplement (fun _ h => h) (s i) := by
      let f : ι → Γ(A.carrier,A.identityComplement) := fun i => ρ (c i) *
        A.identityDivisorOffIdentityCoordinate (w i) A.identityComplement (fun _ h => h) (s i)
      change (∑ i : T, f i) = ∑ i : ι, f i
      trans ∑ i ∈ T, f i
      · exact Finset.sum_coe_sort T f
      apply Finset.sum_subset (Finset.subset_univ T)
      intro i hi hin
      have hci : c i = 0 := by simpa only [T,Finset.mem_filter,Finset.mem_univ,true_and,not_not] using! hin
      dsimp only [f]
      rw [hci,map_zero,zero_mul]
    have hrelT : ρ a + ∑ i : T, ρ (c i) *
        A.identityDivisorOffIdentityCoordinate (w i) A.identityComplement (fun _ h => h) (s i) = 0 := by
      rw [hsum]
      exact hrel
    have hjzero := A.identityComplement_highest_coefficient_zero U hpre t ht hI ξ hξ he
      k (fun i : T => w i) hwT (fun i : T => s i) jT hother hhigh a (fun i : T => c i) hrelT
    have hjnonzero : c j ≠ 0 := (Finset.mem_filter.mp hj).2
    exact hjnonzero hjzero
  refine ⟨?_,hc⟩
  have hρa : ρ a = 0 := by
    simpa only [hc,map_zero,zero_mul,Finset.sum_const_zero,add_zero] using! hrel
  apply hconst
  apply A.identityComplement_coordinate_injective U hpre t ht hI 1 (ξ 1) (hξ 1)
  rw [A.identityDivisorOffIdentityCoordinate_constants,
    A.identityDivisorOffIdentityCoordinate_constants,map_zero]
  exact hρa

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityComplement_finite_distinct_poles_independent
