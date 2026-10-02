import RequestProject.Conditional.ProFiniteProEtaleFormalEtale
import RequestProject.Conditional.ProFiniteProEtaleIntegral

/-!
# Actual formally smooth affine charts of the all-level model

Va3 §3.2.3(2) puts smoothness and finite type on the finite quotients; the
component in Lemma 6.2.3 is regular formally smooth. The unique infinitesimal
lifting theorem for the actual compact-level projections now composes with
smoothness of each affine chart of a finite quotient. Integrality of the
projection proves that its pulled-back chart is genuinely affine.

Thus the coordinate rings of these actual all-level affine charts are
formally smooth over the coordinate ring of an affine arithmetic base.
There is no finite-presentation assertion about the all-level scheme, and
regularity and healthiness are still separate mathematical requirements.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
universe u
namespace ProEtale

/-- Compose the actual unique infinitesimal lifting property with a smooth
finite-stage structure map. The resulting algebra need not be finitely
presented over the arithmetic base. -/
theorem formallySmooth_appTop_comp_of_formallyEtale
    {X Y S : Scheme.{u}} [IsAffine Y] [IsAffine S]
    (f : X ⟶ Y) (g : Y ⟶ S) [Smooth g]
    (hf : f.appTop.hom.FormallyEtale) :
    letI := (f ≫ g).appTop.hom.toAlgebra
    Algebra.FormallySmooth Γ(S, ⊤) Γ(X, ⊤) := by
  have hg : g.appTop.hom.Smooth :=
    (HasRingHomProperty.iff_of_isAffine (P := @Smooth)).mp inferInstance
  rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp]
  algebraize [g.appTop.hom, f.appTop.hom, f.appTop.hom.comp g.appTop.hom]
  exact Algebra.FormallySmooth.comp Γ(S, ⊤) Γ(Y, ⊤) Γ(X, ⊤)

/-- A genuine finite-stage pro-étale presentation over an affine smooth
model has a formally smooth coordinate ring over the arithmetic base. -/
theorem VasiuProEtaleCoverData.formallySmooth_appTop_comp
    {X Y S : Scheme.{u}} [IsAffine Y] [IsAffine S]
    {f : X ⟶ Y} (D : VasiuProEtaleCoverData f)
    (hfinite : ∀ i, IsFinite (D.tower.toBase i))
    (g : Y ⟶ S) [Smooth g] :
    letI := (f ≫ g).appTop.hom.toAlgebra
    Algebra.FormallySmooth Γ(S, ⊤) Γ(X, ⊤) :=
  formallySmooth_appTop_comp_of_formallyEtale f g
    (D.formallyEtale_appTop_of_finiteStages hfinite)

end ProEtale
namespace FiniteLevel
variable {Gamma : Type u} [Group Gamma] [TopologicalSpace Gamma]
  [IsTopologicalGroup Gamma] {S M : Scheme.{u}} {f : M ⟶ S}
  {rho : HeckeAction Gamma f} (D : FiniteLevelSystem rho)

/-- The pullback of an affine finite-level chart is an actual affine scheme:
the compact-level projection is integral by the actual finite-stage proof. -/
theorem proj_affineChart_isAffine {H : CompactOpenSubgroup Gamma}
    (hD : IsSmoothLevelTower D H) (hlim : IsLimitOfLevels D)
    (U : (D H).Q.affineOpens) : IsAffine (pullback (D H).proj U.1.ι) := by
  letI : IsAffine U.1 := U.2
  haveI := proj_integral D hD hlim
  exact isAffine_of_isAffineHom (pullback.snd (D H).proj U.1.ι)

/-- Every pulled-back affine chart of the actual compact quotient has a
formally smooth coordinate ring over the affine arithmetic base. The chart
is affine by `proj_affineChart_isAffine`; finite presentation of the
all-level scheme is not used. -/
theorem proj_affineChart_formallySmooth {H : CompactOpenSubgroup Gamma}
    (hD : IsSmoothLevelTower D H) (hlim : IsLimitOfLevels D)
    [IsAffine S] (U : (D H).Q.affineOpens) :
    letI := (pullback.snd (D H).proj U.1.ι ≫ U.1.ι ≫ (D H).structMor).appTop.hom.toAlgebra
    Algebra.FormallySmooth Γ(S, ⊤) Γ(pullback (D H).proj U.1.ι, ⊤) := by
  letI : IsAffine U.1 := U.2
  haveI : Smooth (D H).structMor := hD.smooth le_rfl
  exact ProEtale.formallySmooth_appTop_comp_of_formallyEtale
    (pullback.snd (D H).proj U.1.ι) (U.1.ι ≫ (D H).structMor)
    (proj_formallyEtale_appTop_affineChart D hD hlim U)

end FiniteLevel
end VasiuICM
#print axioms VasiuICM.ProEtale.VasiuProEtaleCoverData.formallySmooth_appTop_comp
#print axioms VasiuICM.FiniteLevel.proj_affineChart_isAffine
#print axioms VasiuICM.FiniteLevel.proj_affineChart_formallySmooth
