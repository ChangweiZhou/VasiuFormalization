import RequestProject.Vasiu.WeierstrassCubicCoefficientDrinfeldLevelMap

/-! # The actual coefficient classifying square is cartesian -/

set_option autoImplicit false
noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits
universe u

private theorem isPullback_of_comparison {P X Y S : Scheme.{u}}
    (a : P ⟶ X) (b : P ⟶ Y) (f : X ⟶ S) (g : Y ⟶ S)
    (e : P ≅ pullback f g)
    (ha : e.hom ≫ pullback.fst f g = a)
    (hb : e.hom ≫ pullback.snd f g = b) : IsPullback a b f g := by
  refine IsPullback.of_iso_pullback ?_ e ha hb
  constructor
  rw [← ha, ← hb, Category.assoc, Category.assoc, pullback.condition]

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (W : WeierstrassCurve A) [W.IsElliptic] (n : ℕ) (j₀ : A)

local instance coefficientCartesian_separated {R : Type u} [CommRing R]
    (U : WeierstrassCurve R) [U.IsElliptic] :
    IsSeparated (projectiveCommGroupScheme U).hom := by
  change IsSeparated (structureMorphism U)
  dsimp only [structureMorphism]
  infer_instance

variable (P : LevelModuli.LevelModuliPackageAbs A
  ((projectiveCommGroupScheme W).drinfeldLevelModuliDatum (R := A) n j₀))
variable (Q : LevelModuli.LevelModuliPackageAbs B
  ((projectiveCommGroupScheme (W.map (algebraMap A B))).drinfeldLevelModuliDatum
    (R := B) n (algebraMap A B j₀)))

theorem coefficientDrinfeldLevel_isPullback :
    letI : Algebra A Q.B₀ := ((algebraMap B Q.B₀).comp (algebraMap A B)).toAlgebra
    IsPullback
      (Spec.map (CommRingCat.ofHom (coefficientDrinfeldLevelHom W n j₀ P Q).toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap B Q.B₀)))
      (Spec.map (CommRingCat.ofHom (algebraMap A P.B₀)))
      (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
  letI : Algebra A Q.B₀ := ((algebraMap B Q.B₀).comp (algebraMap A B)).toAlgebra
  exact isPullback_of_comparison _ _ _ _
    (coefficientDrinfeldLevelBaseChangeIso W n j₀ P Q)
    (coefficientDrinfeldLevelBaseChangeIso_fst_classify W n j₀ P Q)
    (coefficientDrinfeldLevelBaseChangeIso_over W n j₀ P Q)

end VasiuICM.WeierstrassCubic
