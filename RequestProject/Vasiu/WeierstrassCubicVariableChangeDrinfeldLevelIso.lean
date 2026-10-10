import RequestProject.Vasiu.WeierstrassCubicVariableChangeDrinfeldLevelMaps

/-! # The actual representing-algebra and scheme isomorphisms

The two checked classifying maps are inverse by naturality and representability.
-/

set_option autoImplicit false

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra

namespace VasiuICM.WeierstrassCubic

variable {A : Type u} [instA : CommRing A]
variable (W : WeierstrassCurve A) [hW : W.IsElliptic]
variable (v : WeierstrassCurve.VariableChange A)

local instance variableChangeLevelIso_separated (U : WeierstrassCurve A) [U.IsElliptic] :
    IsSeparated (projectiveCommGroupScheme U).hom := by
  change IsSeparated (structureMorphism U)
  dsimp only [structureMorphism]
  infer_instance

variable (n : ℕ) (j₀ : A)
variable (Pv : LevelModuli.LevelModuliPackageAbs A (CommGroupSchemeOver.drinfeldLevelModuliDatum (R := A) (projectiveCommGroupScheme (v • W)) n j₀))
variable (P : LevelModuli.LevelModuliPackageAbs A (CommGroupSchemeOver.drinfeldLevelModuliDatum (R := A) (projectiveCommGroupScheme W) n j₀))


def variableChangeDrinfeldLevelHom_univ :=
  LevelModuli.NaturalEquivConstruction.hom_univ (A := A) (CommGroupSchemeOver.drinfeldLevelModuliDatum (R := A) (projectiveCommGroupScheme (v • W)) n j₀) (CommGroupSchemeOver.drinfeldLevelModuliDatum (R := A) (projectiveCommGroupScheme W) n j₀) (@variableChangeDrinfeldDatumEquiv A instA W hW v n j₀) Pv P

def variableChangeDrinfeldLevelInvHom_univ :=
  LevelModuli.NaturalEquivConstruction.invHom_univ (A := A) (CommGroupSchemeOver.drinfeldLevelModuliDatum (R := A) (projectiveCommGroupScheme (v • W)) n j₀) (CommGroupSchemeOver.drinfeldLevelModuliDatum (R := A) (projectiveCommGroupScheme W) n j₀) (@variableChangeDrinfeldDatumEquiv A instA W hW v n j₀) Pv P

theorem variableChangeDrinfeldLevelInvHom_comp_hom :
    (variableChangeDrinfeldLevelInvHom W v n j₀ Pv P).comp
      (variableChangeDrinfeldLevelHom W v n j₀ Pv P) = AlgHom.id A P.B₀ :=
  LevelModuli.NaturalEquivConstruction.invHom_comp_hom (A := A) (CommGroupSchemeOver.drinfeldLevelModuliDatum (R := A) (projectiveCommGroupScheme (v • W)) n j₀) (CommGroupSchemeOver.drinfeldLevelModuliDatum (R := A) (projectiveCommGroupScheme W) n j₀) (@variableChangeDrinfeldDatumEquiv A instA W hW v n j₀) (@variableChangeDrinfeldDatumEquiv_map A instA W hW v n j₀) Pv P

theorem variableChangeDrinfeldLevelHom_comp_invHom :
    (variableChangeDrinfeldLevelHom W v n j₀ Pv P).comp
      (variableChangeDrinfeldLevelInvHom W v n j₀ Pv P) = AlgHom.id A Pv.B₀ :=
  LevelModuli.NaturalEquivConstruction.hom_comp_invHom (A := A) (CommGroupSchemeOver.drinfeldLevelModuliDatum (R := A) (projectiveCommGroupScheme (v • W)) n j₀) (CommGroupSchemeOver.drinfeldLevelModuliDatum (R := A) (projectiveCommGroupScheme W) n j₀) (@variableChangeDrinfeldDatumEquiv A instA W hW v n j₀) (@variableChangeDrinfeldDatumEquiv_map A instA W hW v n j₀) Pv P

/-- The actual representing rings are isomorphic through the universal bases. -/
def variableChangeDrinfeldLevelAlgEquiv : P.B₀ ≃ₐ[A] Pv.B₀ :=
  LevelModuli.NaturalEquivConstruction.algEquiv (A := A) (CommGroupSchemeOver.drinfeldLevelModuliDatum (R := A) (projectiveCommGroupScheme (v • W)) n j₀) (CommGroupSchemeOver.drinfeldLevelModuliDatum (R := A) (projectiveCommGroupScheme W) n j₀) (@variableChangeDrinfeldDatumEquiv A instA W hW v n j₀) (@variableChangeDrinfeldDatumEquiv_map A instA W hW v n j₀) Pv P

/-- The comparison is an actual isomorphism of the original representing schemes. -/
def variableChangeDrinfeldLevelSchemeIso :
    Spec (CommRingCat.of Pv.B₀) ≅ Spec (CommRingCat.of P.B₀) :=
  Scheme.Spec.mapIso
    (variableChangeDrinfeldLevelAlgEquiv W v n j₀ Pv P).toRingEquiv.toCommRingCatIso.op

@[reassoc] theorem variableChangeDrinfeldLevelSchemeIso_over :
    (variableChangeDrinfeldLevelSchemeIso W v n j₀ Pv P).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap A P.B₀)) =
        Spec.map (CommRingCat.ofHom (algebraMap A Pv.B₀)) :=
  CommGroupSchemeOver.algebraSpecMap_over (R := A) (variableChangeDrinfeldLevelHom W v n j₀ Pv P)

/-- Classification commutes with the constructed comparison. -/
def variableChangeDrinfeldLevelHom_classify
    {B : Type u} [CommRing B] [Algebra A B] (x : ((CommGroupSchemeOver.drinfeldLevelModuliDatum (R := A) (projectiveCommGroupScheme (v • W)) n j₀)).Pt B) :=
  LevelModuli.NaturalEquivConstruction.hom_classify (A := A) (CommGroupSchemeOver.drinfeldLevelModuliDatum (R := A) (projectiveCommGroupScheme (v • W)) n j₀) (CommGroupSchemeOver.drinfeldLevelModuliDatum (R := A) (projectiveCommGroupScheme W) n j₀) (@variableChangeDrinfeldDatumEquiv A instA W hW v n j₀) (@variableChangeDrinfeldDatumEquiv_map A instA W hW v n j₀) Pv P x

end VasiuICM.WeierstrassCubic
