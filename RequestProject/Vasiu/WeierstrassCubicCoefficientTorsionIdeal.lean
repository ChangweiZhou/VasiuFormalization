import RequestProject.Vasiu.WeierstrassCubicCoefficientTestPullback
import RequestProject.Vasiu.WeierstrassCubicTorsionCoefficient
import RequestProject.Crystalline.DrinfeldCarrierGraphTransport
import RequestProject.Crystalline.IntrinsicDrinfeldBasis

/-! # The intrinsic torsion ideal under actual coefficient base change

The actual cartesian torsion and carrier squares give the cartesian square
of torsion inclusions. Kernel-ideal comap then identifies the literal torsion
ideals after every test base change, without any reducedness hypothesis.
-/

set_option autoImplicit false

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits

universe u
variable {A B : Type u} [CommRing A] [CommRing B]
variable (W : WeierstrassCurve A) [W.IsElliptic] (f : A →+* B)

theorem projectiveTorsionCoefficientIncl_isPullback (n : ℕ) :
    IsPullback ((projectiveCommGroupScheme (W.map f)).torsionIncl n)
      (projectiveTorsionCoefficientMap W f n) (projectiveCoefficientMap W f)
      ((projectiveCommGroupScheme W).torsionIncl n) := by
  have h : IsPullback (projectiveTorsionCoefficientMap W f n)
      ((projectiveCommGroupScheme (W.map f)).torsionIncl n ≫
        (projectiveCommGroupScheme (W.map f)).hom)
      ((projectiveCommGroupScheme W).torsionIncl n ≫ (projectiveCommGroupScheme W).hom)
      (Spec.map (CommRingCat.ofHom f)) := by
    simpa only [CommGroupSchemeOver.torsionIncl_comp_hom] using!
      projectiveTorsionCoefficient_isPullback W f n
  exact (h.of_bot (projectiveTorsionCoefficientMap_incl W f n)
    (projectiveCoefficient_isPullback W f)).flip

theorem torsionIdealOver_comap_projectiveCoefficient (n : ℕ)
    {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of B)) :
    ((projectiveCommGroupScheme W).torsionIdealOver n
      (t ≫ Spec.map (CommRingCat.ofHom f))).comap
        (projectiveCoefficientTestIso W f t).hom =
    (projectiveCommGroupScheme (W.map f)).torsionIdealOver n t := by
  letI : IsSeparated (projectiveCommGroupScheme W).hom := by
    change IsSeparated (structureMorphism W)
    dsimp only [structureMorphism]
    infer_instance
  have hk : ((projectiveCommGroupScheme W).torsionIncl n).ker.comap
      (projectiveCoefficientMap W f) =
      ((projectiveCommGroupScheme (W.map f)).torsionIncl n).ker :=
    DrinfeldCarrierTransport.ker_comap_of_isPullback
      (projectiveTorsionCoefficientIncl_isPullback W f n)
  have hfst : (projectiveCoefficientTestIso W f t).hom ≫
      pullback.fst (projectiveCommGroupScheme W).hom
        (t ≫ Spec.map (CommRingCat.ofHom f)) =
      pullback.fst (projectiveCommGroupScheme (W.map f)).hom t ≫
        projectiveCoefficientMap W f :=
    projectiveCoefficientTestIso_hom_fst W f t
  unfold CommGroupSchemeOver.torsionIdealOver
  rw [← Scheme.IdealSheafData.comap_comp, hfst, Scheme.IdealSheafData.comap_comp]
  change (((projectiveCommGroupScheme W).torsionIncl n).ker.comap
    (projectiveCoefficientMap W f)).comap
      (pullback.fst (projectiveCommGroupScheme (W.map f)).hom t) = _
  rw [hk]

end VasiuICM.WeierstrassCubic
