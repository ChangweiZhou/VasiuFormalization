import RequestProject.Vasiu.WeierstrassCubicTriplingMarkedFibrePushout

/-! # The whole projective fibre above the actual affine marking

The affine source is the entire inverse image of the target Z-chart.
Pasting its proved open pullback square with the explicit ring pushout
identifies the whole scheme fibre, including its structure map to the base.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic.Tripling
open AlgebraicGeometry CategoryTheory Limits
universe u
variable {A : Type u} [CommRing A] (a1 a3 p q : A)
variable (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3)))
variable (hP : q ^ 2 + a1 * p * q + a3 * q = p ^ 3)
variable (hD : IsUnit (2 * q + a1 * p + a3))

/-- The fibre inclusion retains the actual source affine coordinates. -/
def markedFibreInclusion : Spec (CommRingCat.of (AffineMarkedFibreRing a1 a3 p)) ⟶
    projectiveScheme (curve a1 a3) :=
  Spec.map (CommRingCat.ofHom (fibreLocalizedEvaluation a1 a3 p q hΔ hP hD)) ≫
    triplingAffineSourceι a1 a3

theorem markedFibre_isPullback :
    IsPullback (markedFibreInclusion a1 a3 p q hΔ hP hD)
      (Spec.map (CommRingCat.ofHom (algebraMap A (AffineMarkedFibreRing a1 a3 p))))
      (projectiveTripling a1 a3 hΔ) (markedTargetSection a1 a3 p q hP) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _
    (markedFibre_isPushout a1 a3 p q hΔ hP hD)).paste_horiz
      (triplingAffine_isPullback a1 a3 hΔ).flip

/-- The monic algebra represents the whole marked fibre of the constructed morphism. -/
def markedFibreSchemeIso :
    Spec (CommRingCat.of (AffineMarkedFibreRing a1 a3 p)) ≅
      pullback (projectiveTripling a1 a3 hΔ) (markedTargetSection a1 a3 p q hP) :=
  (markedFibre_isPullback a1 a3 p q hΔ hP hD).isoPullback

@[reassoc] theorem markedFibreSchemeIso_fst :
    (markedFibreSchemeIso a1 a3 p q hΔ hP hD).hom ≫ pullback.fst _ _ =
      markedFibreInclusion a1 a3 p q hΔ hP hD := IsPullback.isoPullback_hom_fst _

@[reassoc] theorem markedFibreSchemeIso_over :
    (markedFibreSchemeIso a1 a3 p q hΔ hP hD).hom ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap A (AffineMarkedFibreRing a1 a3 p))) :=
  IsPullback.isoPullback_hom_snd _

end VasiuICM.WeierstrassCubic.Tripling
#print axioms VasiuICM.WeierstrassCubic.Tripling.markedFibreSchemeIso
#print axioms VasiuICM.WeierstrassCubic.Tripling.markedFibreSchemeIso_over
