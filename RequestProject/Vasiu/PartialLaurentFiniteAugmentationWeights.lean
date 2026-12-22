import RequestProject.Vasiu.PartialLaurentWeightGrading
import Mathlib.RingTheory.Finiteness.Finsupp
import RequestProject.Vasiu.FiniteNegativeLaurentWeights

/-! Actual augmentation weight modules are finite; one-coordinate Laurent
weight modules are separately finite in EVERY integer degree. The latter is
the honest projective-dimension-zero edge, not the below-top contraction. -/
noncomputable section
universe u
open scoped BigOperators
namespace VasiuICM

theorem partialLaurent_empty_weight_exponents_finite (N : ℕ) (n : ℤ) :
    {e : partialLaurentExponent N ∅ | partialLaurentWeight N ∅ e = n}.Finite := by
  have hbox := Set.Finite.pi' (fun _ : Fin N => Set.finite_Icc (0 : ℤ) n)
  apply (hbox.preimage (f := Subtype.val) Subtype.val_injective.injOn).subset
  intro e he i
  change (∑ j, e.val j) = n at he
  have hn (j : Fin N) : 0 ≤ e.val j := e.property j (by simp)
  have hsum : e.val i ≤ ∑ j, e.val j := by
    calc
      e.val i = ∑ j : Fin N, if j = i then e.val i else 0 := by simp
      _ ≤ ∑ j, e.val j := by
        apply Finset.sum_le_sum
        intro j hj
        by_cases hji : j = i
        · simp [hji]
        · simpa [hji] using! hn j
  exact ⟨hn i,by rwa [he] at hsum⟩

theorem partialLaurent_empty_weight_finite (R : Type u) [CommRing R] (N : ℕ) (n : ℤ) :
    Module.Finite R (partialLaurentWeightComponent N ∅ R n) := by
  classical
  letI := (partialLaurent_empty_weight_exponents_finite N n).fintype
  exact Module.Finite.of_surjective
    (partialLaurentWeightComponentEquiv N ∅ R n).symm.toLinearMap
    (partialLaurentWeightComponentEquiv N ∅ R n).symm.surjective

theorem partialLaurent_one_weight_finite (R : Type u) [CommRing R]
    (J : Finset (Fin 1)) (n : ℤ) :
    Module.Finite R (partialLaurentWeightComponent 1 J R n) := by
  letI : Subsingleton {e : partialLaurentExponent 1 J | partialLaurentWeight 1 J e = n} := by
    constructor
    intro e f
    apply Subtype.ext
    apply Subtype.ext
    funext i
    have he : e.val.val 0 = n := by simpa [partialLaurentWeight] using! e.property
    have hf : f.val.val 0 = n := by simpa [partialLaurentWeight] using! f.property
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    simpa only [hi] using! he.trans hf.symm
  letI : Fintype {e : partialLaurentExponent 1 J | partialLaurentWeight 1 J e = n} :=
    Fintype.ofFinite _
  exact Module.Finite.of_surjective
    (partialLaurentWeightComponentEquiv 1 J R n).symm.toLinearMap
    (partialLaurentWeightComponentEquiv 1 J R n).symm.surjective

end VasiuICM
#print axioms VasiuICM.partialLaurent_empty_weight_finite
#print axioms VasiuICM.partialLaurent_one_weight_finite
