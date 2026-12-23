import RequestProject.Vasiu.WeierstrassCubicCoefficientDrinfeldClassifying
import RequestProject.Vasiu.WeierstrassCubicCoefficientDrinfeldBaseMarking
import RequestProject.Crystalline.IntrinsicDrinfeldCompatibleLevel

/-! # The original prescribed marking has the actual coefficient classifying square -/
set_option autoImplicit false
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory
universe u

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (W : WeierstrassCurve A) [W.IsElliptic] (n : ℕ) (j₀ : A)

local instance coefficientMarkingScheme_separated {R : Type u} [CommRing R]
    (U : WeierstrassCurve R) [U.IsElliptic] :
    IsSeparated (projectiveCommGroupScheme U).hom := by
  change IsSeparated (structureMorphism U)
  dsimp only [structureMorphism]
  infer_instance

variable (P : LevelModuli.LevelModuliPackageAbs A
  (CommGroupSchemeOver.drinfeldLevelModuliDatum (R := A)
    (projectiveCommGroupScheme W) n j₀))
variable (Q : LevelModuli.LevelModuliPackageAbs B
  (CommGroupSchemeOver.drinfeldLevelModuliDatum (R := B)
    (projectiveCommGroupScheme (W.map (algebraMap A B))) n (algebraMap A B j₀)))



theorem coefficientDrinfeldLevelHom_marking
    (b : (projectiveCommGroupScheme W).DrinfeldPoints (R := A) n A) :
    letI : Algebra A Q.B₀ := ((algebraMap B Q.B₀).comp (algebraMap A B)).toAlgebra
    (Q.classify (coefficientDrinfeldBaseMarking W (algebraMap A B) n b)).toRingHom.comp
        (coefficientDrinfeldLevelHom W n j₀ P Q).toRingHom =
      (algebraMap A B).comp (P.classify b).toRingHom := by
  let f : A →+* B := algebraMap A B
  letI : Algebra A Q.B₀ := ((algebraMap B Q.B₀).comp f).toAlgebra
  have hc := coefficientDrinfeldLevelHom_classify W n j₀ P Q
    (coefficientDrinfeldBaseMarking W f n b)
  letI : Algebra A B := ((algebraMap B B).comp f).toAlgebra
  have hb := coefficientDrinfeldBaseMarking_equiv W f n b
  have hp : P.classify ((projectiveCommGroupScheme W).drinfeldPointMap (R := A) n
      (Algebra.ofId A B) b) = (Algebra.ofId A B).comp (P.classify b) := by
    symm
    apply P.classify_unique
    exact ((projectiveCommGroupScheme W).drinfeldLevelModuliDatum n j₀).map_comp
      (P.classify b) (Algebra.ofId A B) P.univ |>.trans
        (congrArg (fun x => (projectiveCommGroupScheme W).drinfeldPointMap
          (R := A) n (Algebra.ofId A B) x) (P.map_classify b))
  rw [hb, hp] at hc
  have hr := congrArg AlgHom.toRingHom hc
  simpa only [AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom,
    coefficientDrinfeldTestAlgHom_toRingHom, Algebra.toRingHom_ofId,
    RingHom.id_comp] using! hr

@[reassoc] theorem drinfeldBasisSection_coefficient
    (b : (projectiveCommGroupScheme W).DrinfeldPoints (R := A) n A) :
    letI : Algebra A Q.B₀ := ((algebraMap B Q.B₀).comp (algebraMap A B)).toAlgebra
    (projectiveCommGroupScheme (W.map (algebraMap A B))).drinfeldBasisSection
        (R := B) (coefficientDrinfeldBaseMarking W (algebraMap A B) n b)
        (algebraMap A B j₀) Q ≫
      Spec.map (CommRingCat.ofHom (coefficientDrinfeldLevelHom W n j₀ P Q).toRingHom) =
    Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫
      (projectiveCommGroupScheme W).drinfeldBasisSection (R := A) b j₀ P := by
  letI : Algebra A Q.B₀ := ((algebraMap B Q.B₀).comp (algebraMap A B)).toAlgebra
  simp only [CommGroupSchemeOver.drinfeldBasisSection, ← Spec.map_comp]
  exact congrArg (fun g : P.B₀ →+* B => Spec.map (CommRingCat.ofHom g))
    (coefficientDrinfeldLevelHom_marking W n j₀ P Q b)

end VasiuICM.WeierstrassCubic
