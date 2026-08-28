import RequestProject.Conditional.AE3H0PrimeRootBigCellSmoothness
import RequestProject.Conditional.AE3RepresentedComponentPiClosure
import RequestProject.Conditional.AE3SourceBaseAmalgam

/-!
# Root-built component closure family

The quotient-indexed AE.3 diagram is parameterised by one actual Hopf-closure
witness on each component chart.  This module supplies those witnesses from
an indexed family of root/big-cell principal covers.  The covers are genuine
principal-open data; no proposition asserting that a closure is smooth, flat,
or a Hopf subgroup is stored in the family.
-/

namespace VasiuICM

universe u

open scoped TensorProduct PiLocalizationBase
open PiLocalizationBase PiLocalizedAE3Group QuotientBaseGeometry

namespace AE3RepresentedComponentPiClosure

open H0PrimeRootBigCell

variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable (π : O) (hπ : Irreducible π)
variable (R₀ : Type u) [CommRing R₀] [Algebra O R₀]
variable (R : Type u) [CommRing R] [Algebra O R] [Algebra R₀ R]
variable [IsScalarTower O R₀ R] [IsReduced R] [IsNoetherianRing R]
variable [Module.FaithfullyFlat O R]
variable (M₀ : Type u) [AddCommGroup M₀] [Module R₀ M₀]
variable (G : PiLocalizedAE3Group.FreeSourceData O π R₀ M₀)
variable (Chart : Type u)
variable (I : ComponentIdealFamily R Chart)

/- The root and big-cell numerical parameters are shared by the component
   family, while the actual root data and principal covers may vary by chart. -/
structure RootCoverFamily (p s : ℕ) where
  rootData : ∀ i : Chart,
    AE3NormalizedRootRecoveryData p s
      (componentBase I.ideal i) G.Index
  bigCell : ∀ i : Chart,
    SGA3RepresentedBigCellData (rootData i)
  cover : ∀ i : Chart,
    RootBigCellPrincipalCover
      (closureInput O π hπ R₀ R M₀ G Chart I i).closureQuotient
      (rootData i) (bigCell i)

/-- Every chart receives an actual contracted Hopf-closure witness from the
corresponding root-built principal cover and the common source certificate. -/
noncomputable def hopfClosureFamily
    [IsNoetherianRing (R0PiLocalization O π R₀)]
    (source : Certificate O π R₀ M₀ G)
    {p s : ℕ} (covers : RootCoverFamily O π hπ R₀ R M₀ G Chart I p s) :
    ∀ i : Chart,
      HasHopfClosure O π hπ R₀ R M₀ G Chart I i :=
  fun i ↦ representedComponentHasHopfClosure
    O π hπ R₀ R M₀ G Chart I source i
    (covers.cover i)

@[simp]
theorem hopfClosureFamily_apply
    [IsNoetherianRing (R0PiLocalization O π R₀)]
    (source : Certificate O π R₀ M₀ G)
    {p s : ℕ} (covers : RootCoverFamily O π hπ R₀ R M₀ G Chart I p s)
    (i : Chart) :
    hopfClosureFamily O π hπ R₀ R M₀ G Chart I source covers i =
      representedComponentHasHopfClosure
        O π hπ R₀ R M₀ G Chart I source i (covers.cover i) := rfl

/-! ## Feeding the quotient-base affine diagram -/

/-- The actual affine group on a component chart obtained from its contracted
root-built closure. -/
noncomputable def localAffineGroupOfRootCovers
    [IsNoetherianRing (R0PiLocalization O π R₀)]
    (source : Certificate O π R₀ M₀ G)
    {p s : ℕ} (covers : RootCoverFamily O π hπ R₀ R M₀ G Chart I p s)
    (i : Chart) : AffineGroupHopf (componentBase I.ideal i) :=
  (closedSubgroup O π hπ R₀ R M₀ G Chart I i
      (hopfClosureFamily O π hπ R₀ R M₀ G Chart I source covers i)).toAffineGroup

/-- An actual component-indexed affine-group family for the quotient-base
amalgamation diagram. -/
noncomputable def componentBaseAffineGroupDataOfRootCovers
    [IsNoetherianRing (R0PiLocalization O π R₀)]
    (source : Certificate O π R₀ M₀ G)
    {p s : ℕ} (covers : RootCoverFamily O π hπ R₀ R M₀ G Chart I p s) :
    VasiuAE3ActualSourceData.ComponentBaseAffineGroupData I :=
  { localAffineGroup := localAffineGroupOfRootCovers
      O π hπ R₀ R M₀ G Chart I source covers }

end AE3RepresentedComponentPiClosure

end VasiuICM
