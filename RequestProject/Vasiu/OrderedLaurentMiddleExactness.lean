import RequestProject.Vasiu.OrderedLaurentWeightDifferentialLinear
import RequestProject.Vasiu.OrderedLaurentCocycleBoundary

/-! Exactness and the finite upper bound for the literal ordered fixed-weight
Laurent differential. No alternating-realization premise is supplied. -/
noncomputable section
universe u
namespace VasiuICM
variable (R : Type u) [CommRing R]

theorem orderedLaurentWeightDifferential_range_eq_ker {N m : ℕ}
    (hm : m + 1 < N) (n : ℤ) :
    LinearMap.range (orderedLaurentWeightDifferential R N m n) =
      LinearMap.ker (orderedLaurentWeightDifferential R N (m+1) n) := by
  apply le_antisymm
  · rintro z ⟨b,rfl⟩
    exact orderedLaurentWeightDifferential_sq R N m n b
  · intro z hz
    have hzero : ∀ S, orderedLaurentDifferential R (fun T => (z T).val) S = 0 := by
      intro S
      exact congrArg (fun t : OrderedLaurentWeightTerm R N (m+2) n => (t S).val) hz
    obtain ⟨b,hb,hw⟩ := exists_orderedLaurent_homogeneous_cocycle_boundary R hm
      (fun T => (z T).val) n (fun T => (z T).property) hzero
    refine ⟨fun S => ⟨b S,hw S⟩,?_⟩
    funext S
    apply Subtype.ext
    exact hb S

theorem orderedLaurentWeightTerm_eq_zero_of_lt {N m : ℕ} (hm : N < m)
    (n : ℤ) (s : OrderedLaurentWeightTerm R N m n) : s = 0 := by
  funext S
  have hcard := Finset.card_le_univ S.val
  have hs := S.property
  change S.val.card = m at hs
  simp only [Fintype.card_fin] at hcard
  omega

theorem orderedLaurentWeightDifferential_top_zero (N : ℕ) (n : ℤ) :
    orderedLaurentWeightDifferential R N N n = 0 := by
  apply LinearMap.ext
  intro s
  exact orderedLaurentWeightTerm_eq_zero_of_lt R (Nat.lt_succ_self N) n _

theorem orderedLaurentWeightDifferential_top_ker (N : ℕ) (n : ℤ) :
    LinearMap.ker (orderedLaurentWeightDifferential R N N n) = ⊤ := by
  rw [orderedLaurentWeightDifferential_top_zero,LinearMap.ker_zero]

end VasiuICM
#print axioms VasiuICM.orderedLaurentWeightDifferential_range_eq_ker
#print axioms VasiuICM.orderedLaurentWeightTerm_eq_zero_of_lt
#print axioms VasiuICM.orderedLaurentWeightDifferential_top_zero
#print axioms VasiuICM.orderedLaurentWeightDifferential_top_ker
