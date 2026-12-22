import RequestProject.Vasiu.SpecEtaleStandardTargetRelativeDimension
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-! Actual common chart for étale-source relative-dimension reflection.
The source is the literal pullback of the given affine target chart; its
point, affineness, étaleness, and relative dimension are all derived.
This application is explicitly in Scheme.{0}, as are its ring-chart providers. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
namespace VasiuICM

theorem etaleSource_standardChart_relativeDimension
    {X Y S : Scheme.{0}} (d : ℕ) (q : X ⟶ Y) (p : Y ⟶ S)
    [IsAffineHom q] [Etale q] [Surjective q] [SmoothOfRelativeDimension d (q ≫ p)]
    (U : S.Opens) (hU : IsAffineOpen U) (V : Y.Opens) (hV : IsAffineOpen V)
    (e : V ≤ p ⁻¹ᵁ U) (y : Y) (hy : y ∈ V)
    (hstd : (p.appLE U V e).hom.IsStandardSmooth) :
    RingHom.IsStandardSmoothOfRelativeDimension d (p.appLE U V e).hom := by
  let j := hV.fromSpec
  let qs := pullback.snd q j
  let φ := p.appLE U V e
  let ps := Spec.map φ
  let z : Spec Γ(Y,V) := hV.isoSpec.hom ⟨y, hy⟩
  obtain ⟨x, hx⟩ := (pullback.snd q j).surjective z
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension d) :=
    smoothOfRelativeDimension_isStableUnderBaseChange d
  have heq : (qs ≫ ps) ≫ hU.fromSpec = pullback.fst q j ≫ (q ≫ p) := by
    dsimp only [qs, ps, φ, j]
    rw [Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec p hU hV e,
      ← Category.assoc, ← pullback.condition, Category.assoc]
  have hsrc : SmoothOfRelativeDimension d (pullback.fst q j ≫ (q ≫ p)) := by
    simpa only [Nat.zero_add] using!
      (inferInstance : SmoothOfRelativeDimension (0 + d) (pullback.fst q j ≫ (q ≫ p)))
  letI : SmoothOfRelativeDimension d (qs ≫ ps) :=
    MorphismProperty.of_postcomp (@SmoothOfRelativeDimension d) (W' := @IsOpenImmersion)
      (qs ≫ ps) hU.fromSpec inferInstance (heq.symm ▸ hsrc)
  exact specEtale_standardTarget_relativeDimension d φ.hom qs x hstd

#print axioms etaleSource_standardChart_relativeDimension
end VasiuICM
