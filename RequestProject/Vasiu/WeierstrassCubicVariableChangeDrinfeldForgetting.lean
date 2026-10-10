import RequestProject.Vasiu.WeierstrassCubicVariableChangeDrinfeldLevelIso
import RequestProject.Vasiu.WeierstrassCubicVariableChangeDrinfeldLowering
import RequestProject.Crystalline.IntrinsicDrinfeldCompatibleLevel

/-! # The constructed finite-level isomorphisms preserve actual forgetting

The square is proved on the original universal bases in the representing
packages. The lower marking-section square is the corresponding classification
identity for the prescribed basis itself.
-/

set_option autoImplicit false

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory NeronModelInfra

universe u
variable {A : Type u} [CommRing A]

private theorem specMap_algHom_comp
    {B C D : Type u} [CommRing B] [CommRing C] [CommRing D]
    [Algebra A B] [Algebra A C] [Algebra A D]
    (f : B →ₐ[A] C) (g : C →ₐ[A] D) :
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫
        Spec.map (CommRingCat.ofHom f.toRingHom) =
      Spec.map (CommRingCat.ofHom (g.comp f).toRingHom) :=
  (Spec.map_comp (CommRingCat.ofHom f.toRingHom)
    (CommRingCat.ofHom g.toRingHom)).symm

private theorem specMap_algHom_square
    {B C D E : Type u} [CommRing B] [CommRing C] [CommRing D] [CommRing E]
    [Algebra A B] [Algebra A C] [Algebra A D] [Algebra A E]
    (a : B →ₐ[A] C) (b : C →ₐ[A] E) (c : B →ₐ[A] D) (d : D →ₐ[A] E)
    (h : b.comp a = d.comp c) :
    Spec.map (CommRingCat.ofHom b.toRingHom) ≫
        Spec.map (CommRingCat.ofHom a.toRingHom) =
      Spec.map (CommRingCat.ofHom d.toRingHom) ≫
        Spec.map (CommRingCat.ofHom c.toRingHom) := by
  rw [specMap_algHom_comp, specMap_algHom_comp, h]

variable (W : WeierstrassCurve A) [W.IsElliptic]
variable (v : WeierstrassCurve.VariableChange A)


local instance variableChangeForgetting_separated (U : WeierstrassCurve A)
    [U.IsElliptic] : IsSeparated (projectiveCommGroupScheme U).hom := by
  change IsSeparated (structureMorphism U)
  dsimp only [structureMorphism]
  infer_instance

local instance variableChangeForgetting_relativeDimension (U : WeierstrassCurve A)
    [U.IsElliptic] : SmoothOfRelativeDimension 1 (projectiveCommGroupScheme U).hom :=
  projectiveScheme_structure_smoothOfRelativeDimension U

theorem variableChangeDrinfeldLevelSchemeIso_hom (n : ℕ) (j₀ : A)
    (Pv : LevelModuli.LevelModuliPackageAbs A ((projectiveCommGroupScheme (v • W)).drinfeldLevelModuliDatum (R := A) n j₀))
    (P : LevelModuli.LevelModuliPackageAbs A ((projectiveCommGroupScheme W).drinfeldLevelModuliDatum (R := A) n j₀)) :
    (variableChangeDrinfeldLevelSchemeIso W v n j₀ Pv P).hom =
      Spec.map (CommRingCat.ofHom
        (variableChangeDrinfeldLevelHom W v n j₀ Pv P).toRingHom) := rfl

/-- The actual classifying section of the fixed lower basis is transported. -/
@[reassoc] theorem drinfeldBasisSection_variableChange (m : ℕ) (j₀ : A)
    (Pv : LevelModuli.LevelModuliPackageAbs A ((projectiveCommGroupScheme (v • W)).drinfeldLevelModuliDatum (R := A) m j₀))
    (P : LevelModuli.LevelModuliPackageAbs A ((projectiveCommGroupScheme W).drinfeldLevelModuliDatum (R := A) m j₀))
    (b : (projectiveCommGroupScheme (v • W)).DrinfeldPoints (R := A) m A) :
    (projectiveCommGroupScheme (v • W)).drinfeldBasisSection (R := A) b j₀ Pv ≫
        (variableChangeDrinfeldLevelSchemeIso W v m j₀ Pv P).hom =
      (projectiveCommGroupScheme W).drinfeldBasisSection (R := A) (variableChangeDrinfeldPointsEquiv W v m A b) j₀ P := by
  simp only [CommGroupSchemeOver.drinfeldBasisSection,
    variableChangeDrinfeldLevelSchemeIso_hom]
  have hclass : P.classify (variableChangeDrinfeldPointsEquiv W v m A b) =
      (Pv.classify b).comp (variableChangeDrinfeldLevelHom W v m j₀ Pv P) :=
    variableChangeDrinfeldLevelHom_classify W v m j₀ Pv P b
  rw [hclass]
  exact specMap_algHom_comp _ _

variable {m n : ℕ}
variable [Etale ((projectiveCommGroupScheme W).torsion m).hom] [Etale ((projectiveCommGroupScheme W).torsion n).hom]
variable [Etale ((projectiveCommGroupScheme (v • W)).torsion m).hom] [Etale ((projectiveCommGroupScheme (v • W)).torsion n).hom]
variable (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m ∣ n) (j₀ : A)
variable (Pvm : LevelModuli.LevelModuliPackageAbs A ((projectiveCommGroupScheme (v • W)).drinfeldLevelModuliDatum (R := A) m j₀))
variable (Pvn : LevelModuli.LevelModuliPackageAbs A ((projectiveCommGroupScheme (v • W)).drinfeldLevelModuliDatum (R := A) n j₀))
variable (Pm : LevelModuli.LevelModuliPackageAbs A ((projectiveCommGroupScheme W).drinfeldLevelModuliDatum (R := A) m j₀))
variable (Pn : LevelModuli.LevelModuliPackageAbs A ((projectiveCommGroupScheme W).drinfeldLevelModuliDatum (R := A) n j₀))

/-- Equality of the actual algebra maps, proved by their universal bases. -/
theorem variableChangeDrinfeldLevelHom_forget :
    (LevelModuli.levelHom Pvm Pvn ((projectiveCommGroupScheme (v • W)).drinfeldModuliForget (R := A) j₀ hm hn hmn)).comp
        (variableChangeDrinfeldLevelHom W v m j₀ Pvm Pm) =
      (variableChangeDrinfeldLevelHom W v n j₀ Pvn Pn).comp
        (LevelModuli.levelHom Pm Pn ((projectiveCommGroupScheme W).drinfeldModuliForget (R := A) j₀ hm hn hmn)) := by
  have hv : (projectiveCommGroupScheme (v • W)).drinfeldPointMap (R := A) m
      (LevelModuli.levelHom Pvm Pvn ((projectiveCommGroupScheme (v • W)).drinfeldModuliForget (R := A) j₀ hm hn hmn)) Pvm.univ =
      (projectiveCommGroupScheme (v • W)).drinfeldPointLower (R := A) hm hn hmn Pvn.univ :=
    LevelModuli.map_levelHom Pvm Pvn ((projectiveCommGroupScheme (v • W)).drinfeldModuliForget (R := A) j₀ hm hn hmn)
  have h : (projectiveCommGroupScheme W).drinfeldPointMap (R := A) m
      (LevelModuli.levelHom Pm Pn ((projectiveCommGroupScheme W).drinfeldModuliForget (R := A) j₀ hm hn hmn)) Pm.univ =
      (projectiveCommGroupScheme W).drinfeldPointLower (R := A) hm hn hmn Pn.univ :=
    LevelModuli.map_levelHom Pm Pn ((projectiveCommGroupScheme W).drinfeldModuliForget (R := A) j₀ hm hn hmn)
  have hmu : (projectiveCommGroupScheme W).drinfeldPointMap (R := A) m
      (variableChangeDrinfeldLevelHom W v m j₀ Pvm Pm) Pm.univ =
      variableChangeDrinfeldPointsEquiv W v m Pvm.B₀ Pvm.univ :=
    variableChangeDrinfeldLevelHom_univ W v m j₀ Pvm Pm
  have hnu : (projectiveCommGroupScheme W).drinfeldPointMap (R := A) n
      (variableChangeDrinfeldLevelHom W v n j₀ Pvn Pn) Pn.univ =
      variableChangeDrinfeldPointsEquiv W v n Pvn.B₀ Pvn.univ :=
    variableChangeDrinfeldLevelHom_univ W v n j₀ Pvn Pn
  apply Pm.algHom_ext
  change (projectiveCommGroupScheme W).drinfeldPointMap (R := A) m _ Pm.univ = (projectiveCommGroupScheme W).drinfeldPointMap (R := A) m _ Pm.univ
  rw [CommGroupSchemeOver.drinfeldPointMap_comp,
    CommGroupSchemeOver.drinfeldPointMap_comp,
    hmu, ← variableChangeDrinfeldPointsEquiv_map,
    hv, h, ← CommGroupSchemeOver.drinfeldPointLower_map, hnu]
  exact variableChangeDrinfeldPointsEquiv_lower W v hm hn hmn Pvn.univ

/-- The original finite-level forgetting square commutes with the constructed isomorphisms. -/
@[reassoc] theorem drinfeldLevelForgetScheme_variableChange :
    (projectiveCommGroupScheme (v • W)).drinfeldLevelForgetScheme (R := A) hm hn hmn j₀ Pvm Pvn ≫
        (variableChangeDrinfeldLevelSchemeIso W v m j₀ Pvm Pm).hom =
      (variableChangeDrinfeldLevelSchemeIso W v n j₀ Pvn Pn).hom ≫
        (projectiveCommGroupScheme W).drinfeldLevelForgetScheme (R := A) hm hn hmn j₀ Pm Pn := by
  simp only [CommGroupSchemeOver.drinfeldLevelForgetScheme,
    variableChangeDrinfeldLevelSchemeIso_hom]
  exact specMap_algHom_square _ _ _ _
    (variableChangeDrinfeldLevelHom_forget W v hm hn hmn j₀ Pvm Pvn Pm Pn)

end VasiuICM.WeierstrassCubic
