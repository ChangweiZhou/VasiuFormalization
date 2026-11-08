import RequestProject.Vasiu.WeierstrassCubicCoefficientDrinfeldForgetting

/-! # The actual finite-level forgetting square under coefficient change -/

set_option autoImplicit false
noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory
universe u

private theorem specMap_ringHom_square
    {K L M N : Type u} [CommRing K] [CommRing L] [CommRing M] [CommRing N]
    (a : K →+* L) (b : L →+* N) (c : K →+* M) (d : M →+* N)
    (h : b.comp a = d.comp c) :
    Spec.map (CommRingCat.ofHom b) ≫ Spec.map (CommRingCat.ofHom a) =
      Spec.map (CommRingCat.ofHom d) ≫ Spec.map (CommRingCat.ofHom c) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f : K →+* N => Spec.map (CommRingCat.ofHom f)) h

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (W : WeierstrassCurve A) [W.IsElliptic]

local instance coefficientForgettingScheme_separated {R : Type u} [CommRing R]
    (U : WeierstrassCurve R) [U.IsElliptic] :
    IsSeparated (projectiveCommGroupScheme U).hom := by
  change IsSeparated (structureMorphism U)
  dsimp only [structureMorphism]
  infer_instance

local instance coefficientForgettingScheme_dimension {R : Type u} [CommRing R]
    (U : WeierstrassCurve R) [U.IsElliptic] :
    SmoothOfRelativeDimension 1 (projectiveCommGroupScheme U).hom :=
  projectiveScheme_structure_smoothOfRelativeDimension U

variable {m n : ℕ}
variable [Etale ((projectiveCommGroupScheme W).torsion m).hom]
variable [Etale ((projectiveCommGroupScheme W).torsion n).hom]
variable [Etale ((projectiveCommGroupScheme (W.map (algebraMap A B))).torsion m).hom]
variable [Etale ((projectiveCommGroupScheme (W.map (algebraMap A B))).torsion n).hom]
variable (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m ∣ n) (j₀ : A)
variable (Pm : LevelModuli.LevelModuliPackageAbs A
  ((projectiveCommGroupScheme W).drinfeldLevelModuliDatum (R := A) m j₀))
variable (Pn : LevelModuli.LevelModuliPackageAbs A
  ((projectiveCommGroupScheme W).drinfeldLevelModuliDatum (R := A) n j₀))
variable (Qm : LevelModuli.LevelModuliPackageAbs B
  ((projectiveCommGroupScheme (W.map (algebraMap A B))).drinfeldLevelModuliDatum
    (R := B) m (algebraMap A B j₀)))
variable (Qn : LevelModuli.LevelModuliPackageAbs B
  ((projectiveCommGroupScheme (W.map (algebraMap A B))).drinfeldLevelModuliDatum
    (R := B) n (algebraMap A B j₀)))

/-- The original scheme forgetting maps commute with actual coefficient classification. -/
@[reassoc] theorem drinfeldLevelForgetScheme_coefficient :
    letI : Algebra A Qm.B₀ := ((algebraMap B Qm.B₀).comp (algebraMap A B)).toAlgebra
    letI : Algebra A Qn.B₀ := ((algebraMap B Qn.B₀).comp (algebraMap A B)).toAlgebra
    (projectiveCommGroupScheme (W.map (algebraMap A B))).drinfeldLevelForgetScheme
        (R := B) hm hn hmn (algebraMap A B j₀) Qm Qn ≫
      Spec.map (CommRingCat.ofHom (coefficientDrinfeldLevelHom W m j₀ Pm Qm).toRingHom) =
    Spec.map (CommRingCat.ofHom (coefficientDrinfeldLevelHom W n j₀ Pn Qn).toRingHom) ≫
      (projectiveCommGroupScheme W).drinfeldLevelForgetScheme
        (R := A) hm hn hmn j₀ Pm Pn := by
  letI : Algebra A Qm.B₀ := ((algebraMap B Qm.B₀).comp (algebraMap A B)).toAlgebra
  letI : Algebra A Qn.B₀ := ((algebraMap B Qn.B₀).comp (algebraMap A B)).toAlgebra
  apply specMap_ringHom_square
  exact congrArg AlgHom.toRingHom
    (coefficientDrinfeldLevelHom_forget W hm hn hmn j₀ Pm Pn Qm Qn)

end VasiuICM.WeierstrassCubic
