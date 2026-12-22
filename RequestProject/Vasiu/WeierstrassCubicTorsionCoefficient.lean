import RequestProject.Vasiu.WeierstrassCubicMultiplicationCoefficient
import RequestProject.Vasiu.WeierstrassCubicProjectiveBaseChange
import RequestProject.Crystalline.TorsionScheme

/-! # Coefficient base change of the actual intrinsic torsion kernel

The projective coefficient square and the proved compatibility of the
actual multiplier and origin give a cartesian square on the original
pullback kernel. No rank or flatness assumption is introduced.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits
universe u
variable {A B : Type u} [CommRing A] [CommRing B]
variable (W : WeierstrassCurve A) [W.IsElliptic] (f : A →+* B) (n : ℕ)
local notation "G" => projectiveCommGroupScheme W
local notation "Gf" => projectiveCommGroupScheme (W.map f)

/-- The multiplier itself has the actual coefficient-change cartesian square. -/
theorem projectiveMulByN_coefficient_isPullback :
    IsPullback (projectiveCoefficientMap W f) ((Gf).mulByN n)
      ((G).mulByN n) (projectiveCoefficientMap W f) := by
  have h : IsPullback ((Gf).mulByN n ≫ (Gf).hom) (projectiveCoefficientMap W f)
      (Spec.map (CommRingCat.ofHom f)) ((G).mulByN n ≫ (G).hom) := by
    simpa only [CommGroupSchemeOver.mulByN_comp_hom] using!
      (projectiveCoefficient_isPullback W f).flip
  exact (h.of_right (projectiveMulByN_coefficient W f n)
    (projectiveCoefficient_isPullback W f).flip).flip

/-- The coefficient morphism between the original intrinsic n-torsion carriers. -/
def projectiveTorsionCoefficientMap : ((Gf).torsion n).carrier ⟶ ((G).torsion n).carrier :=
  pullback.map ((Gf).mulByN n) (Gf).one ((G).mulByN n) (G).one
    (projectiveCoefficientMap W f) (Spec.map (CommRingCat.ofHom f))
    (projectiveCoefficientMap W f)
    (projectiveMulByN_coefficient W f n) (yOriginSection_projectiveCoefficientMap W f)

@[reassoc] theorem projectiveTorsionCoefficientMap_incl :
    projectiveTorsionCoefficientMap W f n ≫ (G).torsionIncl n =
      (Gf).torsionIncl n ≫ projectiveCoefficientMap W f :=
  pullback.lift_fst _ _ _

@[reassoc] theorem projectiveTorsionCoefficientMap_over :
    projectiveTorsionCoefficientMap W f n ≫ ((G).torsion n).hom =
      ((Gf).torsion n).hom ≫ Spec.map (CommRingCat.ofHom f) :=
  pullback.lift_snd _ _ _

/-- The actual intrinsic torsion kernel commutes with arbitrary coefficient change. -/
theorem projectiveTorsionCoefficient_isPullback :
    IsPullback (projectiveTorsionCoefficientMap W f n) ((Gf).torsion n).hom
      ((G).torsion n).hom (Spec.map (CommRingCat.ofHom f)) := by
  have h := (IsPullback.of_hasPullback ((Gf).mulByN n) (Gf).one).paste_horiz
    (projectiveMulByN_coefficient_isPullback W f n)
  change IsPullback ((Gf).torsionIncl n ≫ projectiveCoefficientMap W f)
    ((Gf).torsion n).hom ((G).mulByN n)
    (yOriginSection (W.map f) ≫ projectiveCoefficientMap W f) at h
  rw [yOriginSection_projectiveCoefficientMap,
    ← projectiveTorsionCoefficientMap_incl] at h
  exact h.of_right (projectiveTorsionCoefficientMap_over W f n)
    (IsPullback.of_hasPullback ((G).mulByN n) (G).one)

end VasiuICM.WeierstrassCubic
