import RequestProject.Vasiu.WeierstrassCubicVariableChangeDrinfeldForgetting

/-! # Actual compatible-fibre isomorphism with the prescribed marking retained

The target is the existing fibre over the original lower basis. The source
uses its literal inverse image under the constructed point equivalence. The
proved forgetting and marking squares give an isomorphism of the actual
pullbacks, retaining their upper-level and base projections.
-/

set_option autoImplicit false

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits NeronModelInfra

universe u
variable {A : Type u} [CommRing A]
variable (W : WeierstrassCurve A) [W.IsElliptic]
variable (v : WeierstrassCurve.VariableChange A)


local instance variableChangeCompatibleLevel_separated (U : WeierstrassCurve A)
    [U.IsElliptic] : IsSeparated (projectiveCommGroupScheme U).hom := by
  change IsSeparated (structureMorphism U)
  dsimp only [structureMorphism]
  infer_instance

local instance variableChangeCompatibleLevel_relativeDimension (U : WeierstrassCurve A)
    [U.IsElliptic] : SmoothOfRelativeDimension 1 (projectiveCommGroupScheme U).hom :=
  projectiveScheme_structure_smoothOfRelativeDimension U

variable {m n : ℕ}
variable [Etale ((projectiveCommGroupScheme W).torsion m).hom] [Etale ((projectiveCommGroupScheme W).torsion n).hom]
variable [Etale ((projectiveCommGroupScheme (v • W)).torsion m).hom] [Etale ((projectiveCommGroupScheme (v • W)).torsion n).hom]
variable (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m ∣ n)
variable (b : (projectiveCommGroupScheme W).DrinfeldPoints (R := A) m A) (j₀ : A)
variable (Pvm : LevelModuli.LevelModuliPackageAbs A ((projectiveCommGroupScheme (v • W)).drinfeldLevelModuliDatum (R := A) m j₀))
variable (Pvn : LevelModuli.LevelModuliPackageAbs A ((projectiveCommGroupScheme (v • W)).drinfeldLevelModuliDatum (R := A) n j₀))
variable (Pm : LevelModuli.LevelModuliPackageAbs A ((projectiveCommGroupScheme W).drinfeldLevelModuliDatum (R := A) m j₀))
variable (Pn : LevelModuli.LevelModuliPackageAbs A ((projectiveCommGroupScheme W).drinfeldLevelModuliDatum (R := A) n j₀))


/-- The map of the original compatible pullbacks induced by the proved squares. -/
def variableChangeDrinfeldCompatibleLevelMap :
    (projectiveCommGroupScheme (v • W)).DrinfeldCompatibleLevel (R := A) hm hn hmn (Equiv.symm (variableChangeDrinfeldPointsEquiv W v m A) b) j₀ Pvm Pvn ⟶
      (projectiveCommGroupScheme W).DrinfeldCompatibleLevel (R := A) hm hn hmn b j₀ Pm Pn :=
  pullback.map
    ((projectiveCommGroupScheme (v • W)).drinfeldLevelForgetScheme (R := A) hm hn hmn j₀ Pvm Pvn)
    ((projectiveCommGroupScheme (v • W)).drinfeldBasisSection (R := A) (Equiv.symm (variableChangeDrinfeldPointsEquiv W v m A) b) j₀ Pvm)
    ((projectiveCommGroupScheme W).drinfeldLevelForgetScheme (R := A) hm hn hmn j₀ Pm Pn)
    ((projectiveCommGroupScheme W).drinfeldBasisSection (R := A) b j₀ Pm)
    (variableChangeDrinfeldLevelSchemeIso W v n j₀ Pvn Pn).hom (𝟙 _)
    (variableChangeDrinfeldLevelSchemeIso W v m j₀ Pvm Pm).hom
    (drinfeldLevelForgetScheme_variableChange W v hm hn hmn j₀ Pvm Pvn Pm Pn)
    (by
      simpa only [Category.id_comp, Equiv.apply_symm_apply] using!
        drinfeldBasisSection_variableChange W v m j₀ Pvm Pm (Equiv.symm (variableChangeDrinfeldPointsEquiv W v m A) b))

instance variableChangeDrinfeldCompatibleLevelMap_isIso :
    IsIso (variableChangeDrinfeldCompatibleLevelMap W v hm hn hmn b j₀ Pvm Pvn Pm Pn) := by
  unfold variableChangeDrinfeldCompatibleLevelMap
  exact pullback.map_isIso _ _ _ _ _ _ _ _ _

/-- The constructed isomorphism retains the original prescribed target marking. -/
def variableChangeDrinfeldCompatibleLevelIso :
    (projectiveCommGroupScheme (v • W)).DrinfeldCompatibleLevel (R := A) hm hn hmn (Equiv.symm (variableChangeDrinfeldPointsEquiv W v m A) b) j₀ Pvm Pvn ≅
      (projectiveCommGroupScheme W).DrinfeldCompatibleLevel (R := A) hm hn hmn b j₀ Pm Pn :=
  asIso (variableChangeDrinfeldCompatibleLevelMap W v hm hn hmn b j₀ Pvm Pvn Pm Pn)

@[reassoc] theorem variableChangeDrinfeldCompatibleLevelIso_upper :
    (variableChangeDrinfeldCompatibleLevelIso W v hm hn hmn b j₀ Pvm Pvn Pm Pn).hom ≫
        (projectiveCommGroupScheme W).drinfeldCompatibleLevelUpper (R := A) hm hn hmn b j₀ Pm Pn =
      (projectiveCommGroupScheme (v • W)).drinfeldCompatibleLevelUpper (R := A) hm hn hmn (Equiv.symm (variableChangeDrinfeldPointsEquiv W v m A) b) j₀ Pvm Pvn ≫
        (variableChangeDrinfeldLevelSchemeIso W v n j₀ Pvn Pn).hom := by
  simp only [variableChangeDrinfeldCompatibleLevelIso, asIso_hom,
    variableChangeDrinfeldCompatibleLevelMap, CommGroupSchemeOver.drinfeldCompatibleLevelUpper,
    pullback.map, pullback.lift_fst]

@[reassoc] theorem variableChangeDrinfeldCompatibleLevelIso_over :
    (variableChangeDrinfeldCompatibleLevelIso W v hm hn hmn b j₀ Pvm Pvn Pm Pn).hom ≫
        (projectiveCommGroupScheme W).drinfeldCompatibleLevelStruct (R := A) hm hn hmn b j₀ Pm Pn =
      (projectiveCommGroupScheme (v • W)).drinfeldCompatibleLevelStruct (R := A) hm hn hmn (Equiv.symm (variableChangeDrinfeldPointsEquiv W v m A) b) j₀ Pvm Pvn := by
  simp only [variableChangeDrinfeldCompatibleLevelIso, asIso_hom,
    variableChangeDrinfeldCompatibleLevelMap, CommGroupSchemeOver.drinfeldCompatibleLevelStruct,
    pullback.map, pullback.lift_snd, Category.comp_id]

end VasiuICM.WeierstrassCubic
