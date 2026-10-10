import RequestProject.Vasiu.StandardModularLevelThreeMarkedCompatibleComparison
import RequestProject.Vasiu.WeierstrassCubicVariableChangeCompatibleTransitions

/-! # The actual marked-change fibre comparisons commute with transitions

The same original lower basis is retained at all nested levels. The proved
variable-change transition square is transported along the equality recovering
that basis from its image and inverse image. Equality casts are handled by an
abstract square lemma, without unfolding the group schemes or fibre geometry.
-/

set_option autoImplicit false
noncomputable section

namespace VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation

open AlgebraicGeometry CategoryTheory Limits WeierstrassCubic

universe u

private theorem transportNestedFibreSource_square {I : Type u}
    (X Y : I → Scheme.{u}) {X' Y' : Scheme.{u}}
    {i j : I} (h : i = j) (f : ∀ k, X k ⟶ Y k) (g : X' ⟶ Y')
    (eX : X i ≅ X') (eY : Y i ≅ Y')
    (hcomm : f i ≫ eY.hom = eX.hom ≫ g) :
    f j ≫ (eqToIso (congrArg Y h.symm) ≪≫ eY).hom =
      (eqToIso (congrArg X h.symm) ≪≫ eX).hom ≫ g := by
  subst j
  simpa only [eqToIso_refl, Iso.trans_hom, Iso.refl_hom,
    Category.id_comp] using hcomm

variable {A : Type u} [CommRing A]

local instance markedCompatibleTransitions_separated
    (W : WeierstrassCurve A) [W.IsElliptic] :
    IsSeparated (projectiveCommGroupScheme W).hom := by
  change IsSeparated (structureMorphism W)
  dsimp only [structureMorphism]
  infer_instance

local instance markedCompatibleTransitions_dimension
    (W : WeierstrassCurve A) [W.IsElliptic] :
    SmoothOfRelativeDimension 1 (projectiveCommGroupScheme W).hom :=
  projectiveScheme_structure_smoothOfRelativeDimension W

variable (P Q : MarkedPresentation A)
variable (C : WeierstrassCurve.VariableChange A) (h : P.variableChange C = Q)
variable {r m n : ℕ}
variable [Etale ((projectiveCommGroupScheme P.curve).torsion r).hom]
variable [Etale ((projectiveCommGroupScheme P.curve).torsion m).hom]
variable [Etale ((projectiveCommGroupScheme P.curve).torsion n).hom]
variable [hQr : Etale ((projectiveCommGroupScheme Q.curve).torsion r).hom]
variable [hQm : Etale ((projectiveCommGroupScheme Q.curve).torsion m).hom]
variable [hQn : Etale ((projectiveCommGroupScheme Q.curve).torsion n).hom]
variable (hr : 2 ≤ r) (hm : 2 ≤ m) (hn : 2 ≤ n) (hrm : r ∣ m) (hmn : m ∣ n)
variable (b : (projectiveCommGroupScheme Q.curve).DrinfeldPoints (R := A) r A) (j₀ : A)
variable (Pr : LevelModuli.LevelModuliPackageAbs A
  ((projectiveCommGroupScheme P.curve).drinfeldLevelModuliDatum (R := A) r j₀))
variable (Pm : LevelModuli.LevelModuliPackageAbs A
  ((projectiveCommGroupScheme P.curve).drinfeldLevelModuliDatum (R := A) m j₀))
variable (Pn : LevelModuli.LevelModuliPackageAbs A
  ((projectiveCommGroupScheme P.curve).drinfeldLevelModuliDatum (R := A) n j₀))
variable (Qr : LevelModuli.LevelModuliPackageAbs A
  ((projectiveCommGroupScheme Q.curve).drinfeldLevelModuliDatum (R := A) r j₀))
variable (Qm : LevelModuli.LevelModuliPackageAbs A
  ((projectiveCommGroupScheme Q.curve).drinfeldLevelModuliDatum (R := A) m j₀))
variable (Qn : LevelModuli.LevelModuliPackageAbs A
  ((projectiveCommGroupScheme Q.curve).drinfeldLevelModuliDatum (R := A) n j₀))

/-- The constructed marked-change comparisons retain actual nested-level forgetting. -/
@[reassoc] theorem drinfeldCompatibleLevelTransition_ofChange :
    (projectiveCommGroupScheme Q.curve).drinfeldCompatibleLevelTransition
        (R := A) hr hm hn hrm hmn b j₀ Qr Qm Qn ≫
      (P.drinfeldCompatibleLevelIsoOfChange Q C h hr hm hrm b j₀ Pr Pm Qr Qm).hom =
    (P.drinfeldCompatibleLevelIsoOfChange Q C h hr hn (dvd_trans hrm hmn)
        b j₀ Pr Pn Qr Qn).hom ≫
      (projectiveCommGroupScheme P.curve).drinfeldCompatibleLevelTransition
        (R := A) hr hm hn hrm hmn (P.drinfeldPointsEquivOfChange Q C h r A b)
        j₀ Pr Pm Pn := by
  subst Q
  letI : Etale ((projectiveCommGroupScheme (C • P.curve)).torsion r).hom := hQr
  letI : Etale ((projectiveCommGroupScheme (C • P.curve)).torsion m).hom := hQm
  letI : Etale ((projectiveCommGroupScheme (C • P.curve)).torsion n).hom := hQn
  exact transportNestedFibreSource_square
    (fun x => (projectiveCommGroupScheme (C • P.curve)).DrinfeldCompatibleLevel
      (R := A) hr hn (dvd_trans hrm hmn) x j₀ Qr Qn)
    (fun x => (projectiveCommGroupScheme (C • P.curve)).DrinfeldCompatibleLevel
      (R := A) hr hm hrm x j₀ Qr Qm)
    ((variableChangeDrinfeldPointsEquiv P.curve C r A).symm_apply_apply b)
    (fun x => (projectiveCommGroupScheme (C • P.curve)).drinfeldCompatibleLevelTransition
      (R := A) hr hm hn hrm hmn x j₀ Qr Qm Qn)
    ((projectiveCommGroupScheme P.curve).drinfeldCompatibleLevelTransition
      (R := A) hr hm hn hrm hmn (variableChangeDrinfeldPointsEquiv P.curve C r A b)
      j₀ Pr Pm Pn)
    (variableChangeDrinfeldCompatibleLevelIso P.curve C hr hn (dvd_trans hrm hmn)
      (variableChangeDrinfeldPointsEquiv P.curve C r A b) j₀ Qr Qn Pr Pn)
    (variableChangeDrinfeldCompatibleLevelIso P.curve C hr hm hrm
      (variableChangeDrinfeldPointsEquiv P.curve C r A b) j₀ Qr Qm Pr Pm)
    (drinfeldCompatibleLevelTransition_variableChange P.curve C hr hm hn hrm hmn
      (variableChangeDrinfeldPointsEquiv P.curve C r A b) j₀ Qr Qm Qn Pr Pm Pn)

end VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation
