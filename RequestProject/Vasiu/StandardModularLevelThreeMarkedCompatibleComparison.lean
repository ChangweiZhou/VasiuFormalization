import RequestProject.Vasiu.StandardModularLevelThreeMarkedDrinfeldComparison
import RequestProject.Vasiu.WeierstrassCubicVariableChangeCompatibleLevel

/-! # The actual marked-family comparison on prescribed-level fibres -/
set_option autoImplicit false
noncomputable section
namespace VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation
open AlgebraicGeometry CategoryTheory Limits WeierstrassCubic
universe u
private def transportFibreSource {I : Type u} (X : I → Scheme.{u})
    {Y : Scheme.{u}} {i j : I} (h : i = j) (e : X i ≅ Y) : X j ≅ Y :=
  eqToIso (congrArg X h.symm) ≪≫ e

private theorem transportFibreSource_over {I : Type u} (X : I → Scheme.{u})
    {Y S : Scheme.{u}} {i j : I} (h : i = j) (e : X i ≅ Y)
    (f : ∀ k, X k ⟶ S) (g : Y ⟶ S) (he : e.hom ≫ g = f i) :
    (transportFibreSource X h e).hom ≫ g = f j := by
  subst j
  simpa only [transportFibreSource, eqToIso_refl, Iso.trans_hom, Iso.refl_hom,
    Category.id_comp] using he

variable {A : Type u} [CommRing A]

local instance markedCompatibleComparison_separated
    (W : WeierstrassCurve A) [W.IsElliptic] :
    IsSeparated (projectiveCommGroupScheme W).hom := by
  change IsSeparated (structureMorphism W)
  dsimp only [structureMorphism]
  infer_instance

local instance markedCompatibleComparison_dimension
    (W : WeierstrassCurve A) [W.IsElliptic] :
    SmoothOfRelativeDimension 1 (projectiveCommGroupScheme W).hom :=
  projectiveScheme_structure_smoothOfRelativeDimension W

variable (P Q : MarkedPresentation A)
variable (C : WeierstrassCurve.VariableChange A) (h : P.variableChange C = Q)
variable {m n : ℕ}
variable [Etale ((projectiveCommGroupScheme P.curve).torsion m).hom]
variable [Etale ((projectiveCommGroupScheme P.curve).torsion n).hom]
variable [hQm : Etale ((projectiveCommGroupScheme Q.curve).torsion m).hom]
variable [hQn : Etale ((projectiveCommGroupScheme Q.curve).torsion n).hom]
variable (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m ∣ n)
variable (b : (projectiveCommGroupScheme Q.curve).DrinfeldPoints (R := A) m A) (j₀ : A)
variable (Pm : LevelModuli.LevelModuliPackageAbs A
  ((projectiveCommGroupScheme P.curve).drinfeldLevelModuliDatum (R := A) m j₀))
variable (Pn : LevelModuli.LevelModuliPackageAbs A
  ((projectiveCommGroupScheme P.curve).drinfeldLevelModuliDatum (R := A) n j₀))
variable (Qm : LevelModuli.LevelModuliPackageAbs A
  ((projectiveCommGroupScheme Q.curve).drinfeldLevelModuliDatum (R := A) m j₀))
variable (Qn : LevelModuli.LevelModuliPackageAbs A
  ((projectiveCommGroupScheme Q.curve).drinfeldLevelModuliDatum (R := A) n j₀))

/-- The constructed original marked coordinate change transports the actual
compatible fibre with the same input basis, computing its image marking. -/
def drinfeldCompatibleLevelIsoOfChange :
    (projectiveCommGroupScheme Q.curve).DrinfeldCompatibleLevel
      (R := A) hm hn hmn b j₀ Qm Qn ≅
    (projectiveCommGroupScheme P.curve).DrinfeldCompatibleLevel
      (R := A) hm hn hmn (P.drinfeldPointsEquivOfChange Q C h m A b) j₀ Pm Pn := by
  subst Q
  letI : Etale ((projectiveCommGroupScheme (C • P.curve)).torsion m).hom := hQm
  letI : Etale ((projectiveCommGroupScheme (C • P.curve)).torsion n).hom := hQn
  exact transportFibreSource
    (fun x => (projectiveCommGroupScheme (C • P.curve)).DrinfeldCompatibleLevel
      (R := A) hm hn hmn x j₀ Qm Qn)
    ((variableChangeDrinfeldPointsEquiv P.curve C m A).symm_apply_apply b)
    (variableChangeDrinfeldCompatibleLevelIso P.curve C hm hn hmn
      (variableChangeDrinfeldPointsEquiv P.curve C m A b) j₀ Qm Qn Pm Pn)

@[reassoc] theorem drinfeldCompatibleLevelIsoOfChange_over :
    (P.drinfeldCompatibleLevelIsoOfChange Q C h hm hn hmn b j₀ Pm Pn Qm Qn).hom ≫
      (projectiveCommGroupScheme P.curve).drinfeldCompatibleLevelStruct
        (R := A) hm hn hmn (P.drinfeldPointsEquivOfChange Q C h m A b) j₀ Pm Pn =
    (projectiveCommGroupScheme Q.curve).drinfeldCompatibleLevelStruct
      (R := A) hm hn hmn b j₀ Qm Qn := by
  subst Q
  letI : Etale ((projectiveCommGroupScheme (C • P.curve)).torsion m).hom := hQm
  letI : Etale ((projectiveCommGroupScheme (C • P.curve)).torsion n).hom := hQn
  exact transportFibreSource_over
    (fun x => (projectiveCommGroupScheme (C • P.curve)).DrinfeldCompatibleLevel
      (R := A) hm hn hmn x j₀ Qm Qn)
    ((variableChangeDrinfeldPointsEquiv P.curve C m A).symm_apply_apply b)
    (variableChangeDrinfeldCompatibleLevelIso P.curve C hm hn hmn
      (variableChangeDrinfeldPointsEquiv P.curve C m A b) j₀ Qm Qn Pm Pn)
    (fun x => (projectiveCommGroupScheme (C • P.curve)).drinfeldCompatibleLevelStruct
      (R := A) hm hn hmn x j₀ Qm Qn) _
    (variableChangeDrinfeldCompatibleLevelIso_over P.curve C hm hn hmn
      (variableChangeDrinfeldPointsEquiv P.curve C m A b) j₀ Qm Qn Pm Pn)

end VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation
