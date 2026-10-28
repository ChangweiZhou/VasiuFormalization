import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

/-- RECEIVER: properness plus finiteness of the SAME map's actual
scheme-theoretic target-residue fibres implies finiteness. No equality of
underlying fibre point sets is assumed or constructed. -/
theorem isFinite_of_isProper_of_finite_residue_fibres
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    (hf : ∀ y : Y, IsFinite (f.fiberToSpecResidueField y)) : IsFinite f := by
  letI : LocallyQuasiFinite f :=
    LocallyQuasiFinite.of_fiberToSpecResidueField f fun y => by
      letI := hf y
      infer_instance
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

/-- RECEIVER for actual cartesian field-realizations. A finite comparison map
must come with the displayed pullback square for the SAME original fibre;
an independently chosen finite map on an isomorphic-looking curve does not
satisfy the input. -/
theorem isFinite_of_isProper_of_finite_cartesian_fibres
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    (hf : ∀ y : Y, ∃ (Z W : Scheme.{u}) (v : Z ⟶ W)
      (a : f.fiber y ⟶ Z) (b : Spec (Y.residueField y) ⟶ W),
      IsFinite v ∧ IsPullback a (f.fiberToSpecResidueField y) v b) : IsFinite f := by
  apply isFinite_of_isProper_of_finite_residue_fibres f
  intro y
  obtain ⟨Z,W,v,a,b,hv,H⟩ := hf y
  exact MorphismProperty.of_isPullback (P := @IsFinite) H hv

end VasiuICM
#print axioms VasiuICM.isFinite_of_isProper_of_finite_cartesian_fibres
