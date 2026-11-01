import RequestProject.Vasiu.OriginalActualStageBaseChangeColimit
import Mathlib.Algebra.Category.Ring.FilteredColimits

/-! Finite coefficients at one genuine original base-changed stage.
The fixed algebra C may be Ri[1/s]; the original R and index are unchanged. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
  (C : CommRingCat) (f : (originalPrescribedDrinfeldRingDiagram R).obj i ⟶ C)

theorem originalBaseChange_exists_stage_finset
    (s : Finset (originalStageBaseChangeCocone R i C f).pt) :
    ∃ j : Under i, ∀ x ∈ s,
      x ∈ Set.range ((originalStageBaseChangeCocone R i C f).ι.app j) := by
  classical
  let D := originalStageBaseChangeDiagram R i C f
  let c := originalStageBaseChangeCocone R i C f
  have reps (x : s) : ∃ (j : Under i) (a : D.obj j), c.ι.app j a = x.val :=
    Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves (forget CommRingCat) (originalStageBaseChangeIsColimit R i C f)) x.val
  choose j a ha using reps
  obtain ⟨k,hk⟩ := IsFiltered.sup_objs_exists (Finset.univ.image j)
  let h (x : s) : j x ⟶ k :=
    Classical.choice (hk (Finset.mem_image.mpr ⟨x,Finset.mem_univ x,rfl⟩))
  refine ⟨k,?_⟩
  intro x hx
  let z : s := ⟨x,hx⟩
  refine ⟨D.map (h z) (a z),?_⟩
  have e := congrArg (fun t : D.obj (j z) ⟶ c.pt => t (a z)) (c.w (h z))
  exact e.trans (ha z)

theorem originalBaseChange_exists_stage_polynomial_lifts
    (n m : ℕ) (p : Fin m → MvPolynomial (Fin n) (originalStageBaseChangeCocone R i C f).pt) :
    ∃ j : Under i, ∃ p0 : Fin m → MvPolynomial (Fin n)
      ((originalStageBaseChangeDiagram R i C f).obj j),
      ∀ k, MvPolynomial.map ((originalStageBaseChangeCocone R i C f).ι.app j).hom (p0 k) = p k := by
  classical
  let s := Finset.univ.biUnion (fun k => (p k).coeffs)
  obtain ⟨j,hj⟩ := originalBaseChange_exists_stage_finset R i C f s
  have h (k : Fin m) : p k ∈ Set.range
      (MvPolynomial.map ((originalStageBaseChangeCocone R i C f).ι.app j).hom) := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro a ha
    exact hj a (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ k,ha⟩)
  choose p0 hp0 using h
  exact ⟨j,p0,hp0⟩
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalBaseChange_exists_stage_polynomial_lifts
