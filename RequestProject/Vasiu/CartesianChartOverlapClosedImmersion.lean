import RequestProject.Vasiu.OriginalComplementChartCartesian
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! The same-map overlap inherits the actual complement closed immersion
by pullback pasting. No independently chosen source isomorphism is assumed. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

/-- Two actual cartesian target charts of one map. If the second chart is
restricted to an open mapping inside the first, its restriction is closed
immersed whenever the first chart map is. -/
theorem closedImmersion_on_overlap_of_cartesian_charts
    {X Y X0 Y0 X2 Y2 : Scheme.{u}}
    (g : X ⟶ Y) (j0 : Y0 ⟶ Y) [IsOpenImmersion j0]
    (j2 : Y2 ⟶ Y) (i0 : X0 ⟶ X) (i2 : X2 ⟶ X)
    (γ0 : X0 ⟶ Y0) (γ2 : X2 ⟶ Y2)
    (H0 : IsPullback γ0 i0 j0 g) (H2 : IsPullback γ2 i2 j2 g)
    [IsClosedImmersion γ0]
    (W : Y2.Opens) (hW : ∀ y ∈ W, j2 y ∈ j0.opensRange) :
    IsClosedImmersion (γ2 ∣_ W) := by
  have hrange : Set.range (W.ι ≫ j2).base ⊆ Set.range j0.base := by
    rintro _ ⟨y,rfl⟩
    exact hW y.val y.property
  let k : W.toScheme ⟶ Y0 := IsOpenImmersion.lift j0 (W.ι ≫ j2) hrange
  have hk : k ≫ j0 = W.ι ≫ j2 := IsOpenImmersion.lift_fac _ _ _
  have Houter := (isPullback_morphismRestrict γ2 W).paste_vert H2
  rw [← hk] at Houter
  have Htop := Houter.of_bot' H0
  exact MorphismProperty.of_isPullback Htop.flip (inferInstance : IsClosedImmersion γ0)

/-- Same conclusion at the native section map: actual surjectivity, not a
separately chosen localization ring map. -/
theorem app_surjective_on_overlap_of_cartesian_charts
    {X Y X0 Y0 X2 Y2 : Scheme.{u}}
    (g : X ⟶ Y) (j0 : Y0 ⟶ Y) [IsOpenImmersion j0]
    (j2 : Y2 ⟶ Y) (i0 : X0 ⟶ X) (i2 : X2 ⟶ X)
    (γ0 : X0 ⟶ Y0) (γ2 : X2 ⟶ Y2)
    (H0 : IsPullback γ0 i0 j0 g) (H2 : IsPullback γ2 i2 j2 g)
    [IsClosedImmersion γ0]
    (W : Y2.Opens) (hWa : IsAffineOpen W)
    (hW : ∀ y ∈ W, j2 y ∈ j0.opensRange) : Function.Surjective (γ2.app W) := by
  letI : IsClosedImmersion (γ2 ∣_ W) :=
    closedImmersion_on_overlap_of_cartesian_charts g j0 j2 i0 i2 γ0 γ2 H0 H2 W hW
  letI : IsAffine W.toScheme := hWa
  have hs : Function.Surjective ((γ2 ∣_ W).appTop.hom) :=
    (γ2 ∣_ W).app_surjective ⊤ (isAffineOpen_top W.toScheme)
  rw [morphismRestrict_appTop,CommRingCat.hom_comp,
    RingHom.surjective_respectsIso.cancel_right_isIso] at hs
  have hs' : Function.Surjective (γ2.app (W.ι ''ᵁ ⊤)).hom := hs
  rw [Scheme.Opens.ι_image_top] at hs'
  exact hs'

end VasiuICM
#print axioms VasiuICM.closedImmersion_on_overlap_of_cartesian_charts
#print axioms VasiuICM.app_surjective_on_overlap_of_cartesian_charts
