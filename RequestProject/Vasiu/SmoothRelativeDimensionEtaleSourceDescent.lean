import RequestProject.Vasiu.EtaleSourceStandardChartRelativeDimension

/-! Conditional geometric relative-dimension reflection through an actual
surjective affine étale source. Target Smooth remains an EXPLICIT hypothesis;
this does not assert the pending independent smoothness-descent producer.
The present chart application is explicitly restricted to Scheme.{0}. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM

theorem smoothRelativeDimension_of_surjective_affine_etale_source
    {X Y S : Scheme.{0}} (d : ℕ) (q : X ⟶ Y) (p : Y ⟶ S)
    [IsAffineHom q] [Etale q] [Surjective q]
    [SmoothOfRelativeDimension d (q ≫ p)] [Smooth p] :
    SmoothOfRelativeDimension d p := by
  constructor
  intro y
  obtain ⟨U, hU, V, hV, hy, e, hstd⟩ := Smooth.exists_isStandardSmooth p y
  exact ⟨U, hU, V, hV, hy, e,
    etaleSource_standardChart_relativeDimension d q p U hU V hV e y hy hstd⟩

#print axioms smoothRelativeDimension_of_surjective_affine_etale_source
end VasiuICM
