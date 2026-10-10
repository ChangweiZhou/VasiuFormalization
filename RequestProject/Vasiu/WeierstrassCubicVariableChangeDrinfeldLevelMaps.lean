import RequestProject.Vasiu.WeierstrassCubicVariableChangeDrinfeldPoints
import RequestProject.Concrete.LevelModuliNaturalEquiv

/-! # The two actual classifying maps under a variable change

The classifying maps of the transported universal bases are inverse by the
representing property and the proved natural equivalence on actual sections.
No algebra or scheme comparison is supplied as an assumption.
At invertible levels, the existing finite packages give the finite comparison.
-/

set_option autoImplicit false

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra

namespace VasiuICM.WeierstrassCubic

variable {A : Type u} [instA : CommRing A]
variable (W : WeierstrassCurve A) [hW : W.IsElliptic]
variable (v : WeierstrassCurve.VariableChange A)

local instance variableChangeLevelMaps_separated (U : WeierstrassCurve A) [U.IsElliptic] :
    IsSeparated (projectiveCommGroupScheme U).hom := by
  change IsSeparated (structureMorphism U)
  dsimp only [structureMorphism]
  infer_instance

def variableChangeDrinfeldDatumEquiv (n : ℕ) (j₀ : A) :
    ∀ (B : Type u) [CommRing B] [Algebra A B],
      ((projectiveCommGroupScheme (v • W)).drinfeldLevelModuliDatum (R := A) n j₀).Pt B ≃
        ((projectiveCommGroupScheme W).drinfeldLevelModuliDatum (R := A) n j₀).Pt B :=
  fun B _ _ => by
    change (projectiveCommGroupScheme (v • W)).DrinfeldPoints (R := A) n B ≃ (projectiveCommGroupScheme W).DrinfeldPoints (R := A) n B
    exact variableChangeDrinfeldPointsEquiv W v n B

theorem variableChangeDrinfeldDatumEquiv_map (n : ℕ) (j₀ : A)
    {B C : Type u} [CommRing B] [Algebra A B] [CommRing C] [Algebra A C]
    (φ : B →ₐ[A] C) (x : ((projectiveCommGroupScheme (v • W)).drinfeldLevelModuliDatum (R := A) n j₀).Pt B) :
    variableChangeDrinfeldDatumEquiv W v n j₀ C (((projectiveCommGroupScheme (v • W)).drinfeldLevelModuliDatum (R := A) n j₀).map φ x) =
      ((projectiveCommGroupScheme W).drinfeldLevelModuliDatum (R := A) n j₀).map φ
        (variableChangeDrinfeldDatumEquiv W v n j₀ B x) := by
  change variableChangeDrinfeldPointsEquiv W v n C ((projectiveCommGroupScheme (v • W)).drinfeldPointMap (R := A) n φ x) =
    (projectiveCommGroupScheme W).drinfeldPointMap (R := A) n φ (variableChangeDrinfeldPointsEquiv W v n B x)
  exact variableChangeDrinfeldPointsEquiv_map W v n φ x

-- Infer the datums from the original packages before checking the equivalence.
private def levelHomFromPackages
    {Ds Dt : LevelModuli.LevelModuliDatum A}
    (Ps : LevelModuli.LevelModuliPackageAbs A Ds)
    (Pt : LevelModuli.LevelModuliPackageAbs A Dt)
    (e : ∀ (B : Type u) [CommRing B] [Algebra A B], Ds.Pt B ≃ Dt.Pt B) :=
  LevelModuli.NaturalEquivConstruction.hom Ds Dt e Ps Pt

private def levelInvHomFromPackages
    {Ds Dt : LevelModuli.LevelModuliDatum A}
    (Ps : LevelModuli.LevelModuliPackageAbs A Ds)
    (Pt : LevelModuli.LevelModuliPackageAbs A Dt)
    (e : ∀ (B : Type u) [CommRing B] [Algebra A B], Ds.Pt B ≃ Dt.Pt B) :=
  LevelModuli.NaturalEquivConstruction.invHom Ds Dt e Ps Pt



/-- Classify the transported original universal basis in the target package. -/
def variableChangeDrinfeldLevelHom (n : ℕ) (j₀ : A)
    (Pv : LevelModuli.LevelModuliPackageAbs A
      (CommGroupSchemeOver.drinfeldLevelModuliDatum (R := A)
        (projectiveCommGroupScheme (v • W)) n j₀))
    (P : LevelModuli.LevelModuliPackageAbs A
      (CommGroupSchemeOver.drinfeldLevelModuliDatum (R := A)
        (projectiveCommGroupScheme W) n j₀)) : P.B₀ →ₐ[A] Pv.B₀ :=
  levelHomFromPackages (A := A) Pv P
    (fun B instB algB =>
      @variableChangeDrinfeldDatumEquiv A instA W hW v n j₀ B instB algB)

/-- Classify the inverse-transported original universal basis. -/
def variableChangeDrinfeldLevelInvHom (n : ℕ) (j₀ : A)
    (Pv : LevelModuli.LevelModuliPackageAbs A
      (CommGroupSchemeOver.drinfeldLevelModuliDatum (R := A)
        (projectiveCommGroupScheme (v • W)) n j₀))
    (P : LevelModuli.LevelModuliPackageAbs A
      (CommGroupSchemeOver.drinfeldLevelModuliDatum (R := A)
        (projectiveCommGroupScheme W) n j₀)) : Pv.B₀ →ₐ[A] P.B₀ :=
  levelInvHomFromPackages (A := A) Pv P
    (fun B instB algB =>
      @variableChangeDrinfeldDatumEquiv A instA W hW v n j₀ B instB algB)


end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.variableChangeDrinfeldLevelHom
#print axioms VasiuICM.WeierstrassCubic.variableChangeDrinfeldLevelInvHom
