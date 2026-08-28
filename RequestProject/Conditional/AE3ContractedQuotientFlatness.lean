import RequestProject.Conditional.AE3RepresentedPiClosure
import RequestProject.Conditional.AE3RepresentedComponentMigration
import RequestProject.Verified.FlatCoverDescent
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Criteria for flatness of represented contracted quotients

The represented global and component closure adapters reduce the remaining
flatness question to the actual contracted coordinate quotient.  This module
provides two independently meaningful ways to discharge that obligation:

* the contracted quotient is smooth over its actual base; or
* at every maximal ideal of its actual base, the localized contracted quotient
  is a free module over the corresponding local ring.

The second criterion is local-to-global and is indexed by the genuine maximal
localizations of the quotient module.  It does not store or assume
`Module.Flat` under another name.  A globally free quotient satisfies it by
localizing a basis, which records a concrete non-vacuity witness.
-/

namespace VasiuICM

universe u v

open scoped PiLocalizationBase
open PiLocalizationBase PiLocalizedAE3Group QuotientBaseGeometry
  ComponentAE3Groups

open scoped TensorProduct

namespace PiContractedQuotientFlatness

/-- Every localization of the actual contracted quotient at a maximal ideal
of the actual base is free over that local ring. -/
abbrev MaximalLocalizationFree (D : PiGenericFibreSubgroupData.{u, v}) : Prop :=
  ∀ (P : Ideal D.R) [P.IsMaximal],
    Module.Free (Localization.AtPrime P)
      (LocalizedModule P.primeCompl D.closureQuotient)

/-- Maximal-localization freeness implies flatness of the actual contracted
quotient. -/
theorem flat_of_maximalLocalizationFree
    (D : PiGenericFibreSubgroupData.{u, v})
    (h : MaximalLocalizationFree D) :
    Module.Flat D.R D.closureQuotient := by
  apply Module.flat_of_localized_maximal
  intro P hP
  rw [← Module.flat_iff_of_isLocalization
    (Localization.AtPrime P) P.primeCompl]
  letI : Module.Free (Localization.AtPrime P)
      (LocalizedModule P.primeCompl D.closureQuotient) := h P
  exact Module.Flat.of_free

/-- A globally free contracted quotient satisfies the maximal-localization
criterion by localizing its basis.  Thus the criterion is not vacuous. -/
theorem maximalLocalizationFree_of_free
    (D : PiGenericFibreSubgroupData.{u, v})
    [Module.Free D.R D.closureQuotient] :
    MaximalLocalizationFree D := by
  intro P hP
  exact Module.free_of_isLocalizedModule P.primeCompl
    (LocalizedModule.mkLinearMap P.primeCompl D.closureQuotient)

/-- **Torsion-freeness criterion.**  Over an arithmetical domain base — one
whose localization at every maximal ideal is a valuation ring, i.e. a Prüfer
domain — the actual contracted quotient is flat as soon as it has no torsion.
Unlike the two criteria above this needs neither smoothness nor any freeness
input. -/
theorem flat_of_torsion_eq_bot
    (D : PiGenericFibreSubgroupData.{u, v}) [IsDomain D.R]
    (hval : ∀ (P : Ideal D.R), [P.IsMaximal] → ValuationRing (Localization P.primeCompl))
    (htors : Submodule.torsion D.R D.closureQuotient = ⊥) :
    Module.Flat D.R D.closureQuotient :=
  (Module.Flat.flat_iff_torsion_eq_bot_of_valuationRing_localization_isMaximal hval).mpr htors

/-- Over a Dedekind base the torsion-freeness criterion is unconditional. -/
theorem flat_of_torsion_eq_bot_of_isDedekindDomain
    (D : PiGenericFibreSubgroupData.{u, v}) [IsDedekindDomain D.R]
    (htors : Submodule.torsion D.R D.closureQuotient = ⊥) :
    Module.Flat D.R D.closureQuotient :=
  IsDedekindDomain.flat_iff_torsion_eq_bot.mpr htors

/-- **Flat-cover criterion.**  If finitely many flat algebras over the actual
base jointly cover its spectrum — every maximal ideal stays proper in at least
one of them — then flatness of the actual contracted quotient follows from
flatness of its base changes over the members of the cover.  No member has to
be faithfully flat on its own. -/
theorem flat_of_flatCover (D : PiGenericFibreSubgroupData.{u, v})
    {ι : Type} [Fintype ι] [DecidableEq ι] (S : ι → Type u)
    [∀ i, CommRing (S i)] [∀ i, Algebra D.R (S i)] [∀ i, Module.Flat D.R (S i)]
    (hcover : ∀ m : Ideal D.R, m.IsMaximal → ∃ i, Ideal.map (algebraMap D.R (S i)) m ≠ ⊤)
    (hflat : ∀ i, Module.Flat (S i) (S i ⊗[D.R] D.closureQuotient)) :
    Module.Flat D.R D.closureQuotient :=
  Module.Flat.of_flat_cover S D.closureQuotient hcover hflat

/-- **Zariski criterion.**  Flatness of the actual contracted quotient may be
checked on a finite principal open cover of the actual base. -/
theorem flat_of_localizationAway_cover (D : PiGenericFibreSubgroupData.{u, v})
    {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → D.R)
    (hf : Ideal.span (Set.range f) = ⊤)
    (hflat : ∀ i, Module.Flat (Localization.Away (f i))
      (Localization.Away (f i) ⊗[D.R] D.closureQuotient)) :
    Module.Flat D.R D.closureQuotient :=
  Module.Flat.of_flat_localizationAway_cover f hf D.closureQuotient hflat

/-- Smoothness of the actual contracted quotient implies its flatness.  This
is the infinitesimal/finite-presentation criterion supplied by Mathlib's
smooth-algebra API. -/
theorem flat_of_smooth
    (D : PiGenericFibreSubgroupData.{u, v})
    (h : Algebra.Smooth D.R D.closureQuotient) :
    Module.Flat D.R D.closureQuotient := by
  letI : Algebra.Smooth D.R D.closureQuotient := h
  exact Algebra.Smooth.flat _ _

end PiContractedQuotientFlatness

namespace AE3RepresentedPiClosure

open PiContractedQuotientFlatness

variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable (π : O) (hπ : Irreducible π)
variable (R₀ : Type u) [CommRing R₀] [Algebra O R₀]
variable (R : Type u) [CommRing R] [Algebra O R] [Algebra R₀ R]
variable [IsScalarTower O R₀ R] [IsReduced R] [IsNoetherianRing R]
variable [Module.FaithfullyFlat O R]
variable (M₀ : Type u) [AddCommGroup M₀] [Module R₀ M₀]
variable (G : PiLocalizedAE3Group.FreeSourceData O π R₀ M₀)

/-- Construct the global flat closure when the actual contracted quotient is
smooth over `R`. -/
noncomputable def flatClosureDataOfH0PrimeFlatOfSmooth
    (h0 : H0PrimeFlat O π R₀ M₀ G)
    (hsmooth : Algebra.Smooth R
      (closureInput O π hπ R₀ R M₀ G).closureQuotient) :
    PiFlatClosureGroupData (closureInput O π hπ R₀ R M₀ G) :=
  flatClosureDataOfH0PrimeFlat O π hπ R₀ R M₀ G h0
    (flat_of_smooth (closureInput O π hπ R₀ R M₀ G) hsmooth)

/-- Construct the global flat closure from freeness at every maximal
localization of its actual contracted quotient. -/
noncomputable def flatClosureDataOfH0PrimeFlatOfMaximalLocalizationFree
    (h0 : H0PrimeFlat O π R₀ M₀ G)
    (hlocal : MaximalLocalizationFree
      (closureInput O π hπ R₀ R M₀ G)) :
    PiFlatClosureGroupData (closureInput O π hπ R₀ R M₀ G) :=
  flatClosureDataOfH0PrimeFlat O π hπ R₀ R M₀ G h0
    (flat_of_maximalLocalizationFree
      (closureInput O π hπ R₀ R M₀ G) hlocal)

/-- Construct the global flat closure from torsion-freeness of the actual
contracted quotient over a Dedekind base. -/
noncomputable def flatClosureDataOfH0PrimeFlatOfTorsionFree
    (h0 : H0PrimeFlat O π R₀ M₀ G)
    (hded : IsDedekindDomain R)
    (htors : Submodule.torsion R
      (closureInput O π hπ R₀ R M₀ G).closureQuotient = ⊥) :
    PiFlatClosureGroupData (closureInput O π hπ R₀ R M₀ G) :=
  flatClosureDataOfH0PrimeFlat O π hπ R₀ R M₀ G h0
    (by
      letI : IsDedekindDomain (closureInput O π hπ R₀ R M₀ G).R := hded
      exact flat_of_torsion_eq_bot_of_isDedekindDomain
        (closureInput O π hπ R₀ R M₀ G) htors)

/-- Torsion-freeness of the actual global contracted quotient over a Dedekind
base derives its Hopf coideal condition. -/
noncomputable def hasHopfClosureOfH0PrimeFlatOfTorsionFree
    (h0 : H0PrimeFlat O π R₀ M₀ G)
    (hded : IsDedekindDomain R)
    (htors : Submodule.torsion R
      (closureInput O π hπ R₀ R M₀ G).closureQuotient = ⊥) :
    HasHopfClosure O π hπ R₀ R M₀ G :=
  (flatClosureDataOfH0PrimeFlatOfTorsionFree O π hπ R₀ R M₀ G h0 hded
    htors).toPiContractedClosureData

/-- Smoothness of the actual global contracted quotient derives its Hopf
coideal condition. -/
noncomputable def hasHopfClosureOfH0PrimeFlatOfSmooth
    (h0 : H0PrimeFlat O π R₀ M₀ G)
    (hsmooth : Algebra.Smooth R
      (closureInput O π hπ R₀ R M₀ G).closureQuotient) :
    HasHopfClosure O π hπ R₀ R M₀ G :=
  (flatClosureDataOfH0PrimeFlatOfSmooth O π hπ R₀ R M₀ G h0
    hsmooth).toPiContractedClosureData

/-- Construct the global flat closure from a finite flat cover of the base:
flatness of the actual contracted quotient is checked after base change to the
members of the cover. -/
noncomputable def flatClosureDataOfH0PrimeFlatOfFlatCover
    (h0 : H0PrimeFlat O π R₀ M₀ G)
    {ι : Type} [Fintype ι] [DecidableEq ι] (S : ι → Type u)
    [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)] [∀ i, Module.Flat R (S i)]
    (hcover : ∀ m : Ideal R, m.IsMaximal → ∃ i, Ideal.map (algebraMap R (S i)) m ≠ ⊤)
    (hflat : ∀ i, Module.Flat (S i)
      (S i ⊗[R] (closureInput O π hπ R₀ R M₀ G).closureQuotient)) :
    PiFlatClosureGroupData (closureInput O π hπ R₀ R M₀ G) :=
  flatClosureDataOfH0PrimeFlat O π hπ R₀ R M₀ G h0
    (Module.Flat.of_flat_cover S _ hcover hflat)

/-- Construct the global flat closure from a finite principal open cover of the
base. -/
noncomputable def flatClosureDataOfH0PrimeFlatOfLocalizationAwayCover
    (h0 : H0PrimeFlat O π R₀ M₀ G)
    {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → R)
    (hf : Ideal.span (Set.range f) = ⊤)
    (hflat : ∀ i, Module.Flat (Localization.Away (f i))
      (Localization.Away (f i) ⊗[R] (closureInput O π hπ R₀ R M₀ G).closureQuotient)) :
    PiFlatClosureGroupData (closureInput O π hπ R₀ R M₀ G) :=
  flatClosureDataOfH0PrimeFlat O π hπ R₀ R M₀ G h0
    (Module.Flat.of_flat_localizationAway_cover f hf _ hflat)

/-- The flat-cover criterion derives the global Hopf coideal condition. -/
noncomputable def hasHopfClosureOfH0PrimeFlatOfFlatCover
    (h0 : H0PrimeFlat O π R₀ M₀ G)
    {ι : Type} [Fintype ι] [DecidableEq ι] (S : ι → Type u)
    [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)] [∀ i, Module.Flat R (S i)]
    (hcover : ∀ m : Ideal R, m.IsMaximal → ∃ i, Ideal.map (algebraMap R (S i)) m ≠ ⊤)
    (hflat : ∀ i, Module.Flat (S i)
      (S i ⊗[R] (closureInput O π hπ R₀ R M₀ G).closureQuotient)) :
    HasHopfClosure O π hπ R₀ R M₀ G :=
  (flatClosureDataOfH0PrimeFlatOfFlatCover O π hπ R₀ R M₀ G h0 S hcover
    hflat).toPiContractedClosureData

/-- Maximal-localization freeness of the actual global contracted quotient
derives its Hopf coideal condition. -/
noncomputable def hasHopfClosureOfH0PrimeFlatOfMaximalLocalizationFree
    (h0 : H0PrimeFlat O π R₀ M₀ G)
    (hlocal : MaximalLocalizationFree
      (closureInput O π hπ R₀ R M₀ G)) :
    HasHopfClosure O π hπ R₀ R M₀ G :=
  (flatClosureDataOfH0PrimeFlatOfMaximalLocalizationFree O π hπ R₀ R M₀ G
    h0 hlocal).toPiContractedClosureData

end AE3RepresentedPiClosure

namespace AE3RepresentedComponentPiClosure

open PiContractedQuotientFlatness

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

/-- Construct the flat closure on chart `i` when its actual contracted
quotient is smooth over `R / I_i`. -/
noncomputable def flatClosureDataOfH0PrimeFlatOfSmooth
    (h0 : AE3RepresentedPiClosure.H0PrimeFlat O π R₀ M₀ G)
    (i : Chart)
    (hsmooth : Algebra.Smooth (chartBase R Chart I i)
      (closureInput O π hπ R₀ R M₀ G Chart I i).closureQuotient) :
    PiFlatClosureGroupData
      (closureInput O π hπ R₀ R M₀ G Chart I i) :=
  flatClosureDataOfH0PrimeFlat O π hπ R₀ R M₀ G Chart I h0 i
    (PiContractedQuotientFlatness.flat_of_smooth
      (closureInput O π hπ R₀ R M₀ G Chart I i) hsmooth)

/-- Assemble the flat closure packages for every component from the actual
smoothness statements on their contracted coordinate quotients.  This is the
family consumed by the quotient-indexed two-chart construction. -/
noncomputable def flatClosureFamilyOfH0PrimeFlatOfSmooth
    (h0 : AE3RepresentedPiClosure.H0PrimeFlat O π R₀ M₀ G)
    (hsmooth : ∀ i : Chart,
      Algebra.Smooth (chartBase R Chart I i)
        (closureInput O π hπ R₀ R M₀ G Chart I i).closureQuotient) :
    ∀ i : Chart,
      PiFlatClosureGroupData
        (closureInput O π hπ R₀ R M₀ G Chart I i) :=
  fun i => flatClosureDataOfH0PrimeFlatOfSmooth
    O π hπ R₀ R M₀ G Chart I h0 i (hsmooth i)

/-- The same smooth component data supplies the Hopf-closure family needed by
the represented quotient diagram; no independent coideal witness is chosen. -/
noncomputable def hopfClosureFamilyOfH0PrimeFlatOfSmooth
    (h0 : AE3RepresentedPiClosure.H0PrimeFlat O π R₀ M₀ G)
    (hsmooth : ∀ i : Chart,
      Algebra.Smooth (chartBase R Chart I i)
        (closureInput O π hπ R₀ R M₀ G Chart I i).closureQuotient) :
    ∀ i : Chart, HasHopfClosure O π hπ R₀ R M₀ G Chart I i :=
  fun i => (flatClosureFamilyOfH0PrimeFlatOfSmooth
    O π hπ R₀ R M₀ G Chart I h0 hsmooth i).toPiContractedClosureData

/-- Construct the flat closure on chart `i` from freeness at every maximal
localization of its actual contracted quotient. -/
noncomputable def flatClosureDataOfH0PrimeFlatOfMaximalLocalizationFree
    (h0 : AE3RepresentedPiClosure.H0PrimeFlat O π R₀ M₀ G)
    (i : Chart)
    (hlocal : MaximalLocalizationFree
      (closureInput O π hπ R₀ R M₀ G Chart I i)) :
    PiFlatClosureGroupData
      (closureInput O π hπ R₀ R M₀ G Chart I i) :=
  flatClosureDataOfH0PrimeFlat O π hπ R₀ R M₀ G Chart I h0 i
    (flat_of_maximalLocalizationFree
      (closureInput O π hπ R₀ R M₀ G Chart I i) hlocal)

/-- Construct the flat closure on chart `i` from torsion-freeness of its
actual contracted quotient over a Dedekind chart base. -/
noncomputable def flatClosureDataOfH0PrimeFlatOfTorsionFree
    (h0 : AE3RepresentedPiClosure.H0PrimeFlat O π R₀ M₀ G)
    (i : Chart)
    (hded : IsDedekindDomain (chartBase R Chart I i))
    (htors : Submodule.torsion (chartBase R Chart I i)
      (closureInput O π hπ R₀ R M₀ G Chart I i).closureQuotient = ⊥) :
    PiFlatClosureGroupData
      (closureInput O π hπ R₀ R M₀ G Chart I i) :=
  flatClosureDataOfH0PrimeFlat O π hπ R₀ R M₀ G Chart I h0 i
    (by
      letI : IsDedekindDomain (closureInput O π hπ R₀ R M₀ G Chart I i).R := hded
      exact PiContractedQuotientFlatness.flat_of_torsion_eq_bot_of_isDedekindDomain
        (closureInput O π hπ R₀ R M₀ G Chart I i) htors)

/-- Construct the flat closure on chart `i` from a finite flat cover of the
chart base. -/
noncomputable def flatClosureDataOfH0PrimeFlatOfFlatCover
    (h0 : AE3RepresentedPiClosure.H0PrimeFlat O π R₀ M₀ G)
    (i : Chart)
    {ι : Type} [Fintype ι] [DecidableEq ι] (S : ι → Type u)
    [∀ j, CommRing (S j)] [∀ j, Algebra (chartBase R Chart I i) (S j)]
    [∀ j, Module.Flat (chartBase R Chart I i) (S j)]
    (hcover : ∀ m : Ideal (chartBase R Chart I i), m.IsMaximal →
      ∃ j, Ideal.map (algebraMap (chartBase R Chart I i) (S j)) m ≠ ⊤)
    (hflat : ∀ j, Module.Flat (S j)
      (S j ⊗[chartBase R Chart I i]
        (closureInput O π hπ R₀ R M₀ G Chart I i).closureQuotient)) :
    PiFlatClosureGroupData
      (closureInput O π hπ R₀ R M₀ G Chart I i) :=
  flatClosureDataOfH0PrimeFlat O π hπ R₀ R M₀ G Chart I h0 i
    (Module.Flat.of_flat_cover S _ hcover hflat)

/-- The chartwise Hopf coideal condition is derived from the flat-cover
criterion on the chart base. -/
noncomputable def hasHopfClosureOfH0PrimeFlatOfFlatCover
    (h0 : AE3RepresentedPiClosure.H0PrimeFlat O π R₀ M₀ G)
    (i : Chart)
    {ι : Type} [Fintype ι] [DecidableEq ι] (S : ι → Type u)
    [∀ j, CommRing (S j)] [∀ j, Algebra (chartBase R Chart I i) (S j)]
    [∀ j, Module.Flat (chartBase R Chart I i) (S j)]
    (hcover : ∀ m : Ideal (chartBase R Chart I i), m.IsMaximal →
      ∃ j, Ideal.map (algebraMap (chartBase R Chart I i) (S j)) m ≠ ⊤)
    (hflat : ∀ j, Module.Flat (S j)
      (S j ⊗[chartBase R Chart I i]
        (closureInput O π hπ R₀ R M₀ G Chart I i).closureQuotient)) :
    HasHopfClosure O π hπ R₀ R M₀ G Chart I i :=
  (flatClosureDataOfH0PrimeFlatOfFlatCover O π hπ R₀ R M₀ G Chart I h0 i S
    hcover hflat).toPiContractedClosureData

/-- The chartwise Hopf coideal condition is derived from smoothness of the
actual contracted quotient; it is not an independent closure input. -/
noncomputable def hasHopfClosureOfH0PrimeFlatOfSmooth
    (h0 : AE3RepresentedPiClosure.H0PrimeFlat O π R₀ M₀ G)
    (i : Chart)
    (hsmooth : Algebra.Smooth (chartBase R Chart I i)
      (closureInput O π hπ R₀ R M₀ G Chart I i).closureQuotient) :
    HasHopfClosure O π hπ R₀ R M₀ G Chart I i :=
  (flatClosureDataOfH0PrimeFlatOfSmooth O π hπ R₀ R M₀ G Chart I
    h0 i hsmooth).toPiContractedClosureData

/-- The chartwise Hopf coideal condition is derived from the actual maximal-
localization freeness criterion. -/
noncomputable def hasHopfClosureOfH0PrimeFlatOfMaximalLocalizationFree
    (h0 : AE3RepresentedPiClosure.H0PrimeFlat O π R₀ M₀ G)
    (i : Chart)
    (hlocal : MaximalLocalizationFree
      (closureInput O π hπ R₀ R M₀ G Chart I i)) :
    HasHopfClosure O π hπ R₀ R M₀ G Chart I i :=
  (flatClosureDataOfH0PrimeFlatOfMaximalLocalizationFree O π hπ R₀ R M₀ G
    Chart I h0 i hlocal).toPiContractedClosureData

/-- The chartwise Hopf coideal condition is derived from the torsion-freeness
criterion over a Dedekind chart base. -/
noncomputable def hasHopfClosureOfH0PrimeFlatOfTorsionFree
    (h0 : AE3RepresentedPiClosure.H0PrimeFlat O π R₀ M₀ G)
    (i : Chart)
    (hded : IsDedekindDomain (chartBase R Chart I i))
    (htors : Submodule.torsion (chartBase R Chart I i)
      (closureInput O π hπ R₀ R M₀ G Chart I i).closureQuotient = ⊥) :
    HasHopfClosure O π hπ R₀ R M₀ G Chart I i :=
  (flatClosureDataOfH0PrimeFlatOfTorsionFree O π hπ R₀ R M₀ G Chart I
    h0 i hded htors).toPiContractedClosureData

/-- Construct the complete legacy component package from source flatness and
smoothness of every actual contracted chart quotient. -/
noncomputable def toComponentClosureDataOfSmooth
    (h0 : AE3RepresentedPiClosure.H0PrimeFlat O π R₀ M₀ G)
    (hsmooth : ∀ i, Algebra.Smooth (chartBase R Chart I i)
      (closureInput O π hπ R₀ R M₀ G Chart I i).closureQuotient) :
    ComponentClosureData O π R₀ R M₀ Chart I G.toSourceData :=
  toComponentClosureData O π hπ R₀ R M₀ G Chart I fun i ↦
    hasHopfClosureOfH0PrimeFlatOfSmooth O π hπ R₀ R M₀ G Chart I
      h0 i (hsmooth i)

/-- Construct the complete legacy component package from source flatness and
the maximal-localization freeness criterion on every actual chart quotient. -/
noncomputable def toComponentClosureDataOfMaximalLocalizationFree
    (h0 : AE3RepresentedPiClosure.H0PrimeFlat O π R₀ M₀ G)
    (hlocal : ∀ i, MaximalLocalizationFree
      (closureInput O π hπ R₀ R M₀ G Chart I i)) :
    ComponentClosureData O π R₀ R M₀ Chart I G.toSourceData :=
  toComponentClosureData O π hπ R₀ R M₀ G Chart I fun i ↦
    hasHopfClosureOfH0PrimeFlatOfMaximalLocalizationFree O π hπ R₀ R M₀ G
      Chart I h0 i (hlocal i)

/-- Construct the complete legacy component package from source flatness and a
finite flat cover of every chart base, with the chart quotients flat after base
change to the members of the cover.  The index type of the cover is shared by
the charts; different charts may of course use different covers of that shape. -/
noncomputable def toComponentClosureDataOfFlatCover
    (h0 : AE3RepresentedPiClosure.H0PrimeFlat O π R₀ M₀ G)
    {ι : Type} [Fintype ι] [DecidableEq ι] (S : Chart → ι → Type u)
    [∀ i j, CommRing (S i j)] [∀ i j, Algebra (chartBase R Chart I i) (S i j)]
    [∀ i j, Module.Flat (chartBase R Chart I i) (S i j)]
    (hcover : ∀ (i : Chart) (m : Ideal (chartBase R Chart I i)), m.IsMaximal →
      ∃ j, Ideal.map (algebraMap (chartBase R Chart I i) (S i j)) m ≠ ⊤)
    (hflat : ∀ (i : Chart) (j : ι), Module.Flat (S i j)
      (S i j ⊗[chartBase R Chart I i]
        (closureInput O π hπ R₀ R M₀ G Chart I i).closureQuotient)) :
    ComponentClosureData O π R₀ R M₀ Chart I G.toSourceData :=
  toComponentClosureData O π hπ R₀ R M₀ G Chart I fun i ↦
    hasHopfClosureOfH0PrimeFlatOfFlatCover O π hπ R₀ R M₀ G Chart I h0 i
      (S i) (hcover i) (hflat i)

/-- Construct the complete legacy component package from source flatness and
torsion-freeness of every actual contracted chart quotient over Dedekind chart
bases. -/
noncomputable def toComponentClosureDataOfTorsionFree
    (h0 : AE3RepresentedPiClosure.H0PrimeFlat O π R₀ M₀ G)
    (hded : ∀ i, IsDedekindDomain (chartBase R Chart I i))
    (htors : ∀ i, Submodule.torsion (chartBase R Chart I i)
      (closureInput O π hπ R₀ R M₀ G Chart I i).closureQuotient = ⊥) :
    ComponentClosureData O π R₀ R M₀ Chart I G.toSourceData :=
  toComponentClosureData O π hπ R₀ R M₀ G Chart I fun i ↦
    hasHopfClosureOfH0PrimeFlatOfTorsionFree O π hπ R₀ R M₀ G
      Chart I h0 i (hded i) (htors i)

end AE3RepresentedComponentPiClosure

end VasiuICM
