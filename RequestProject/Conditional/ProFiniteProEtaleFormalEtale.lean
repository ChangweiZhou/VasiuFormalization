import RequestProject.Foundations.FormallyEtaleAffineLimit
import RequestProject.Conditional.LevelProjectionProEtale

/-!
# Infinitesimal lifting for the actual compact-level projections

Va3 §3.2.3(2) supplies finite étale stages over a compact quotient; the
all-level component of Lemma 6.2.3 is formally smooth rather than smooth of
finite presentation. This file applies the proved affine inverse-limit
lifting theorem to the existing finite-stage presentations, including their
actual pullbacks to affine charts. A finite-stage hypothesis is retained
where needed to guarantee affine stages; it is derived for the actual
compact-open level system from its smooth tower.

The conclusion is formal étaleness of the actual coordinate-ring maps on
these affine pullbacks, not an assumed infinitesimal property and not
finite presentation of the all-level projection.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
universe u
namespace ProEtale

/-- An actual pro-finite étale presentation over an affine base proves formal
étaleness of the specified projection's coordinate-ring map. The specified
source is used through its actual isomorphism with the limiting cone. -/
theorem VasiuProEtaleCoverData.formallyEtale_appTop_of_finiteStages
    {X Y : Scheme.{u}} {f : X ⟶ Y} (D : VasiuProEtaleCoverData f)
    [IsAffine Y] (hfinite : ∀ i, IsFinite (D.tower.toBase i)) :
    f.appTop.hom.FormallyEtale := by
  haveI : ∀ i, IsFinite (D.tower.toBase i) := hfinite
  haveI : ∀ i, IsAffine (D.tower.overDiagram.obj i).left := fun i =>
    isAffine_of_isAffineHom (D.tower.toBase i.unop)
  haveI : ∀ i, Etale (D.tower.overDiagram.obj i).hom := fun i =>
    D.tower.toBase_etale i.unop
  let e : Over.mk f ≅ D.realization.cone.pt :=
    Over.isoMk D.iso D.iso_hom_structureMorphism
  exact FormallyEtaleAffineLimit.formallyEtale_appTop_of_isLimit
    D.tower.overDiagram (D.realization.cone.extend e.hom)
    (IsLimit.extendIso e.hom D.realization.isLimit)

/-- Every actual pullback to an affine base retains the finite étale stages,
so its coordinate-ring map has unique square-zero lifts. -/
theorem FiniteTransitionProEtaleCoverData.formallyEtale_appTop_baseChange
    {X Y Y' : Scheme.{u}} {f : X ⟶ Y}
    (D : FiniteTransitionProEtaleCoverData f)
    (hfinite : ∀ i, IsFinite (D.tower.toBase i)) (g : Y' ⟶ Y) [IsAffine Y'] :
    (pullback.snd f g).appTop.hom.FormallyEtale := by
  apply (D.baseChange g).toVasiuProEtaleCoverData.formallyEtale_appTop_of_finiteStages
  intro i
  haveI := hfinite i
  change IsFinite (pullback.snd (D.tower.toBase i) g)
  infer_instance

end ProEtale
namespace FiniteLevel
variable {Gamma : Type u} [Group Gamma] [TopologicalSpace Gamma]
  [IsTopologicalGroup Gamma] {S M : Scheme.{u}} {f : M ⟶ S}
  {rho : HeckeAction Gamma f} (D : FiniteLevelSystem rho)

/-- The actual projection to an affine smooth compact quotient has a
formally étale map on coordinate rings, derived from its actual level tower. -/
theorem proj_formallyEtale_appTop {H : CompactOpenSubgroup Gamma}
    (hD : IsSmoothLevelTower D H) (hlim : IsLimitOfLevels D) [IsAffine (D H).Q] :
    (D H).proj.appTop.hom.FormallyEtale := by
  let P := finiteTransitionPresentation_proj D hD hlim
  apply P.toVasiuProEtaleCoverData.formallyEtale_appTop_of_finiteStages
  intro i
  exact hD.finite i.2 le_rfl

/-- The infinitesimal lifting conclusion holds on every affine chart of an
arbitrary smooth finite quotient. No global affineness is required. -/
theorem proj_formallyEtale_appTop_affineChart {H : CompactOpenSubgroup Gamma}
    (hD : IsSmoothLevelTower D H) (hlim : IsLimitOfLevels D)
    (U : (D H).Q.affineOpens) :
    (pullback.snd (D H).proj U.1.ι).appTop.hom.FormallyEtale := by
  letI : IsAffine U.1 := U.2
  let P := finiteTransitionPresentation_proj D hD hlim
  apply P.formallyEtale_appTop_baseChange (fun i => hD.finite i.2 le_rfl) U.1.ι

end FiniteLevel
end VasiuICM
#print axioms VasiuICM.ProEtale.VasiuProEtaleCoverData.formallyEtale_appTop_of_finiteStages
#print axioms VasiuICM.ProEtale.FiniteTransitionProEtaleCoverData.formallyEtale_appTop_baseChange
#print axioms VasiuICM.FiniteLevel.proj_formallyEtale_appTop_affineChart
