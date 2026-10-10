import RequestProject.Vasiu.WeierstrassCubicVariableChangeCompatibleLevel
import RequestProject.Crystalline.IntrinsicDrinfeldCompatibleTower

/-! # The actual compatible-fibre isomorphisms commute with level transitions

All levels retain the same prescribed original lower basis. The upper
projection reduces coherence to the proved finite forgetting square; the
base projection retains the identity on the original coefficient base.
-/

set_option autoImplicit false

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits NeronModelInfra

universe u
variable {A : Type u} [CommRing A]
variable (W : WeierstrassCurve A) [W.IsElliptic]
variable (v : WeierstrassCurve.VariableChange A)


local instance variableChangeCompatibleTransitions_separated (U : WeierstrassCurve A)
    [U.IsElliptic] : IsSeparated (projectiveCommGroupScheme U).hom := by
  change IsSeparated (structureMorphism U)
  dsimp only [structureMorphism]
  infer_instance

local instance variableChangeCompatibleTransitions_relativeDimension
    (U : WeierstrassCurve A) [U.IsElliptic] :
    SmoothOfRelativeDimension 1 (projectiveCommGroupScheme U).hom :=
  projectiveScheme_structure_smoothOfRelativeDimension U

variable {r m n : ℕ}
variable [Etale ((projectiveCommGroupScheme W).torsion r).hom] [Etale ((projectiveCommGroupScheme W).torsion m).hom]
variable [Etale ((projectiveCommGroupScheme W).torsion n).hom]
variable [Etale ((projectiveCommGroupScheme (v • W)).torsion r).hom] [Etale ((projectiveCommGroupScheme (v • W)).torsion m).hom]
variable [Etale ((projectiveCommGroupScheme (v • W)).torsion n).hom]
variable (hr : 2 ≤ r) (hm : 2 ≤ m) (hn : 2 ≤ n) (hrm : r ∣ m) (hmn : m ∣ n)
variable (b : (projectiveCommGroupScheme W).DrinfeldPoints (R := A) r A) (j₀ : A)
variable (Pvr : LevelModuli.LevelModuliPackageAbs A ((projectiveCommGroupScheme (v • W)).drinfeldLevelModuliDatum (R := A) r j₀))
variable (Pvm : LevelModuli.LevelModuliPackageAbs A ((projectiveCommGroupScheme (v • W)).drinfeldLevelModuliDatum (R := A) m j₀))
variable (Pvn : LevelModuli.LevelModuliPackageAbs A ((projectiveCommGroupScheme (v • W)).drinfeldLevelModuliDatum (R := A) n j₀))
variable (Pr : LevelModuli.LevelModuliPackageAbs A ((projectiveCommGroupScheme W).drinfeldLevelModuliDatum (R := A) r j₀))
variable (Pm : LevelModuli.LevelModuliPackageAbs A ((projectiveCommGroupScheme W).drinfeldLevelModuliDatum (R := A) m j₀))
variable (Pn : LevelModuli.LevelModuliPackageAbs A ((projectiveCommGroupScheme W).drinfeldLevelModuliDatum (R := A) n j₀))


/-- The constructed fibre comparisons intertwine the original nested-level transitions. -/
@[reassoc] theorem drinfeldCompatibleLevelTransition_variableChange :
    (projectiveCommGroupScheme (v • W)).drinfeldCompatibleLevelTransition (R := A) hr hm hn hrm hmn (Equiv.symm (variableChangeDrinfeldPointsEquiv W v r A) b) j₀ Pvr Pvm Pvn ≫
        (variableChangeDrinfeldCompatibleLevelIso W v hr hm hrm b j₀ Pvr Pvm Pr Pm).hom =
      (variableChangeDrinfeldCompatibleLevelIso W v hr hn (dvd_trans hrm hmn)
          b j₀ Pvr Pvn Pr Pn).hom ≫
        (projectiveCommGroupScheme W).drinfeldCompatibleLevelTransition (R := A) hr hm hn hrm hmn b j₀ Pr Pm Pn := by
  apply pullback.hom_ext
  · change _ ≫ (projectiveCommGroupScheme W).drinfeldCompatibleLevelUpper (R := A) hr hm hrm b j₀ Pr Pm =
      _ ≫ (projectiveCommGroupScheme W).drinfeldCompatibleLevelUpper (R := A) hr hm hrm b j₀ Pr Pm
    simp only [Category.assoc, variableChangeDrinfeldCompatibleLevelIso_upper,
      variableChangeDrinfeldCompatibleLevelIso_upper_assoc,
      CommGroupSchemeOver.drinfeldCompatibleLevelTransition_upper,
      CommGroupSchemeOver.drinfeldCompatibleLevelTransition_upper_assoc]
    exact congrArg
      (fun f : Spec (CommRingCat.of Pvn.B₀) ⟶ Spec (CommRingCat.of Pm.B₀) =>
        (projectiveCommGroupScheme (v • W)).drinfeldCompatibleLevelUpper (R := A)
          hr hn (dvd_trans hrm hmn)
          ((variableChangeDrinfeldPointsEquiv W v r A).symm b) j₀ Pvr Pvn ≫ f)
      (drinfeldLevelForgetScheme_variableChange W v hm hn hmn j₀ Pvm Pvn Pm Pn)
  · change _ ≫ (projectiveCommGroupScheme W).drinfeldCompatibleLevelStruct (R := A) hr hm hrm b j₀ Pr Pm =
      _ ≫ (projectiveCommGroupScheme W).drinfeldCompatibleLevelStruct (R := A) hr hm hrm b j₀ Pr Pm
    simp only [Category.assoc, variableChangeDrinfeldCompatibleLevelIso_over,
      CommGroupSchemeOver.drinfeldCompatibleLevelTransition_over]

end VasiuICM.WeierstrassCubic
