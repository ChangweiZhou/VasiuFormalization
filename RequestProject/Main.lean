import RequestProject.Conditional.EndTraceRestrictionData
import RequestProject.Conditional.DerivedOperatorTensorCarrierBridge
import RequestProject.Conditional.DerivedOperatorMixedTensorBridge
import RequestProject.Conditional.DerivedOperatorMixedTensorActionCompatibility
import RequestProject.Conditional.IntegralAdmissibleBaseTensorInvariance
import RequestProject.Conditional.DerivedAdmissibleTensorInvariance
import RequestProject.Conditional.HodgeSeparatedTensorComparison
import RequestProject.Conditional.HodgeTwoTierTensorComparison
import RequestProject.Conditional.ActualCompletedLocalTheorem
import RequestProject.Conditional.CompletedBranchComparison
import RequestProject.Conditional.WittLiftToCoverAdapter
import RequestProject.Conditional.GSTFiniteLevelFromWittDensity
import RequestProject.Conditional.GSTCanonicalLiftDensitySupplier
import RequestProject.Conditional.GSTProEtaleAndDnHApplication
import RequestProject.Conditional.ActualEtaleAwayPropagation
import RequestProject.Conditional.SourceDerivedCompletedLocalTheorem
import RequestProject.Conditional.SourceDerivedHorizontalLocalization
import RequestProject.Conditional.HodgeTensorFamilyCompletedLocal
import RequestProject.Conditional.HodgeRawTensorActionCompletedLocal
import RequestProject.Conditional.GenuineEtaleProductFactor
import RequestProject.Conditional.BottomBaseTransport
import RequestProject.Conditional.RelativeSelectedEquivalence
import RequestProject.Framework
import RequestProject.Bridge
import RequestProject.Tensors
import RequestProject.Descent
import RequestProject.Conditional.GoingUp
import RequestProject.Conditional.GSTFiniteLevel
import RequestProject.Conditional.ComponentwiseKummerInput
import RequestProject.Verified.SectionedQuadraticNormalization
import RequestProject.Verified.SectionedQuadraticEtale
import RequestProject.Verified.FiniteTwoGroupSeries
import RequestProject.Verified.TwoGroupTower
import RequestProject.Verified.TwoGroupTowerAlgebra
import RequestProject.Verified.AdjacentQuotientAction
import RequestProject.Verified.AdjacentStageProperties
import RequestProject.Verified.AdjacentQuotientAlgAction
import RequestProject.Verified.StageModuleFinite
import RequestProject.Verified.StageFractionField
import RequestProject.Verified.QuadraticFromOrderTwo
import RequestProject.Verified.AdjacentGenericFibre
import RequestProject.Verified.StagePrimes
import RequestProject.Verified.StageLocalization
import RequestProject.Verified.DecompositionSubgroup
import RequestProject.Verified.LocalizationInvariant
import RequestProject.Verified.AdjacentLocalizationInvariant
import RequestProject.Verified.SwapInvariants
import RequestProject.Conditional.StandardHenselianLocalAlgebra
import RequestProject.Conditional.HenselianFactorSelection
import RequestProject.Conditional.CompletedLocalBase
import RequestProject.Conditional.CompletedBaseChange
import RequestProject.Conditional.CompletedInvariantBaseChange
import RequestProject.Conditional.CanonicalCompletedNormalization
import RequestProject.Conditional.HenselianFactorTransitivity
import RequestProject.Conditional.CompletedFactorDichotomy
import RequestProject.Conditional.CompletedAdjacentAlternative
import RequestProject.Conditional.CompletedFirstBadStage
import RequestProject.Conditional.DeconditionedCompletedTower
import RequestProject.Conditional.SelectedFactorMaps
import RequestProject.Conditional.TameFiniteEtaleInvariant
import RequestProject.Conditional.RawCompletedStageSystem
import RequestProject.Conditional.RelativeAdjacentBridge
import RequestProject.Verified.QuadraticHorizontalParity
import RequestProject.Conditional.ExcellentCompletedBaseChange
import RequestProject.Conditional.EtaleAwayBaseChange
import RequestProject.Conditional.CompletedRawTerminalComparison
import RequestProject.Verified.RawLocalCoverAtPrime
import RequestProject.Verified.StageBaseAlgebra
import RequestProject.Verified.MixedTensorConventions
import RequestProject.Verified.DerivedToricTensorDegrees
import RequestProject.Open.GSTOrdinaryDensity

/-!
# Main results and the type hierarchy (Sections 1, 2.1, 9)

This file assembles the abstract layer of the formalization of
`Vasiu_integral_models_streamlined.tex`.  **It is not the endpoint of the Vasiu
programme** (audit N01, N14 of `VASIU_HOSTILE_AUDIT_2026-09-20_ROUND2.md`): its import
closure contains no module under `RequestProject/Vasiu/`, and its main statements are
over arbitrary categories `Sch`, `Gen` with arbitrary predicates, not over schemes.  The
scheme-level public specification is `RequestProject/Vasiu/TargetMSourceFaithful.lean`;
the legacy `RequestProject/Vasiu/TargetMSpine.lean` and
`RequestProject/Vasiu/M1Production.lean` paths are superseded.  It contains:

* the Shimura *type hierarchy* of §2.1 (Definition *Types*: Hodge / abelian
  (narrow) / preabelian), with the genuine implications between the types;
* abstract **assembly lemmas** shaped like the main results of §1.2 (Theorems *Hodge
  type*, *Vasiu's abelian type*, *Preabelian type*), which repackage their hypotheses —
  the extension property among them — along the source's dependency ledger (§1.3); they
  do not prove the source's theorems; the *Practical large-prime form* is only named
  (`PracticalLargePrimeStatement`), not proved; and
* the frozen source-derived finite-level GST kernel, exported as
  `Conditional.gst_preabelian_finiteLevel_sourceDerived`; and
* the arithmetic core of the representative orthogonal example of §9.2.

The deep geometric packages (crystalline bridge, deformation, purity, good Hodge
cover, component lifting) enter as the named hypotheses defined in the other
files, exactly as the source's ledger prescribes; nothing is assumed as an
`axiom`.
-/

open CategoryTheory

namespace VasiuICM

/-! ## The type hierarchy — Definition *Types*, §2.1 -/

section Types

variable {SD AD : Type*} (adjoint : SD → AD)
  (EmbedsSiegel : SD → Prop) (DerivedCovers : SD → SD → Prop)

/-- **Definition (Types: Hodge type) — §2.1 of the source.**

The source: "A datum is of Hodge type if it embeds in a Siegel datum."  Here a
Shimura datum is an element of the abstract type `SD`, and `EmbedsSiegel`
captures the existence of a symplectic (Siegel) embedding. -/
def HodgeType (d : SD) : Prop := EmbedsSiegel d

/-- **Definition (Types: abelian type in Vasiu's narrower terminology) — §2.1 of
the source.**

The source: "[a datum] is of abelian type in Vasiu's narrower terminology if the
Hodge datum can be chosen so that its derived group covers the derived group
under consideration."  We formalize this as: there is a Hodge-type datum `d'`
with the same adjoint datum whose derived group covers that of `d`
(`DerivedCovers d' d`). -/
def AbelianTypeNarrow (d : SD) : Prop :=
  ∃ d' : SD, HodgeType EmbedsSiegel d' ∧ adjoint d' = adjoint d ∧ DerivedCovers d' d

/-- **Definition (Types: preabelian type) — §2.1 of the source.**

The source: "[a datum] is of *preabelian type* in Vasiu's terminology if its
adjoint datum is isomorphic to the adjoint datum of a Hodge-type datum."  We
formalize this as the existence of a Hodge-type datum with equal adjoint
datum. -/
def PreabelianType (d : SD) : Prop :=
  ∃ d' : SD, HodgeType EmbedsSiegel d' ∧ adjoint d' = adjoint d

/-- **Consequence of Definition *Types* (§2.1): Hodge type ⊆ abelian type.**

A Hodge-type datum is abelian type in Vasiu's narrower sense (take the datum
itself as the covering Hodge datum), provided the derived-covering relation is
reflexive on it. -/
theorem hodgeType_abelianTypeNarrow {d : SD} (hd : HodgeType EmbedsSiegel d)
    (hrefl : DerivedCovers d d) :
    AbelianTypeNarrow adjoint EmbedsSiegel DerivedCovers d :=
  ⟨d, hd, rfl, hrefl⟩

/-- **Consequence of Definition *Types* (§2.1): abelian type ⊆ preabelian
type.**

An abelian-type datum (narrow sense) is of preabelian type, by forgetting the
derived-covering clause. -/
theorem abelianTypeNarrow_preabelianType {d : SD}
    (hd : AbelianTypeNarrow adjoint EmbedsSiegel DerivedCovers d) :
    PreabelianType adjoint EmbedsSiegel d := by
  obtain ⟨d', hHodge, hadj, _⟩ := hd
  exact ⟨d', hHodge, hadj⟩

end Types

/-! ## Main results — §1.2 -/

section MainResults

variable {Sch : Type u} [Category Sch] {Gen : Type v} [Category Gen]

/-- **Conditional assembly lemma for the Hodge-type theorem — Theorem
`thm:hodge-main`, §1.2.**

**Status: this is a logical assembly lemma, not the concrete production
endpoint.**  `Sch` and `Gen` are arbitrary categories and `Healthy`, `Smooth`,
`FormallySmooth` are arbitrary predicates on them; the substantive content —
the extension property `hep`, the formal-smoothness chain `hchain` and the
generic identification `hi` — enters as hypotheses.  Discharging them at the
actual modular objects is the production work, and is *not* done here.  For the
source-faithful full-object statement see
`VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion`.

The source: "Let `p > 2`, let `(G,X)` be of Hodge type, and let `G_{Q_p}` be
unramified.  Suppose there are a symplectic embedding, a self-dual `ℤ_{(p)}`
lattice `L`, a finite family `(s_α)` of `G`-fixed rational tensors with generic
stabilizer `G`, and an admissible subfamily (Definition `def:admissible-tensors`)
of degree at most `2(p-2)`.  Then the normalization `𝒩` of the closure of
`Sh_H(G,X)` in the Siegel integral model is smooth over `O_{E,(v)}`, has the
extension property, and is the integral canonical model of `Sh_H(G,X)`."

Proof (source's dependency ledger, §1.3): the admissible tensor family produces,
through the crystalline bridge and the group-adapted deformation, formal
smoothness of `𝒩` (`hchain`, i.e. `FormalSmoothnessFromAdmissible`); formal
smoothness with local finite presentation gives smoothness (`fs_smooth`);
Proposition `prop:normalization-criterion` supplies EP (`hep`) and identifies
`𝒩` as the integral canonical model.

This is formalized as the genuine assembly of those steps.  The operative
hypotheses are the admissibility of the tensor family (`hadm`), the crystalline
formal-smoothness chain, the smoothness output, the extension property of the
normalization, and the generic identification with the Shimura variety. -/
theorem hodge_main (genFib : Sch ⥤ Gen) (Healthy Smooth FormallySmooth : Sch → Prop)
    {Sh : Gen} {N : Sch} {Admissible : Prop}
    (hadm : Admissible)
    (hchain : FormalSmoothnessFromAdmissible Admissible FormallySmooth N)
    (fs_smooth : FormallySmooth N → Smooth N)
    (hep : HasEP genFib Healthy N)
    (hi : genFib.obj N ≅ Sh) :
    IsICM genFib Healthy Smooth Sh N :=
  ⟨fs_smooth (hchain hadm), hep, ⟨hi⟩⟩

/-- **Conditional assembly lemma for the abelian-type theorem — Theorem
`thm:abelian-main`, §1.2.**

**Status: this is a logical assembly lemma, not the concrete production
endpoint.**  It transports an assumed `IsICM` along assumed descent of
smoothness and of the extension property, over arbitrary categories and
arbitrary predicates.  It does not construct an integral canonical model.

The source: "Let `p ≥ 5`.  Suppose `(G,X)` is of abelian type in Vasiu's
narrower sense … If `G` is unramified at `p`, then `Sh_H(G,X)` has an integral
canonical model over `O_{E,(v)}`.  It is a pro-étale cover of a smooth
quasi-projective scheme."

Proof (source): the good Hodge cover (Proposition `prop:good-cover`) together
with Theorem `thm:hodge-main` supplies the integral canonical model `𝒩₁` of the
covering datum; Proposition `prop:downward-descent` then produces the required
model as a free/pro-étale quotient.

We formalize the descent step: from the integral canonical model `N₁` of the
covering datum and the EP/smoothness descent along the central quotient, the
target `N` is the integral canonical model of `Sh`.  This is a direct
application of `downward_descent`. -/
theorem abelian_main (genFib : Sch ⥤ Gen) (Healthy Smooth : Sch → Prop)
    {Sh₁ Sh : Gen} (N₁ N : Sch)
    (hN₁ : IsICM genFib Healthy Smooth Sh₁ N₁)
    (smooth_descends : Smooth N₁ → Smooth N)
    (ep_descends : HasEP genFib Healthy N₁ → HasEP genFib Healthy N)
    (hi : genFib.obj N ≅ Sh) :
    IsICM genFib Healthy Smooth Sh N :=
  downward_descent genFib Healthy Smooth N₁ N hN₁ smooth_descends ep_descends hi

/-- **Theorem (Preabelian type; exact status of the 2003 source) — §1.2.**

The source: "Let `p ≥ 5` and suppose `(G,X)` has the same adjoint datum as a
Hodge-type datum.  The construction of Theorem `thm:abelian-main` extends to
`(G,X)` provided the tame going-up hypothesis (GU) of §8 holds for the required
finite map."

Consistently with the source's *starred* status (see the Warning in §8, and the
`RequestProject.Conditional.GoingUp` module documentation), the preabelian
conclusion is stated *conditionally*: given the concrete local Kummer data of the
finite cover, component lifting (CL) in its faithful *generic* form
(`hCL_generic`, a root over `Frac(R)`), and the purity/pro-étale-invariance
inputs keyed on the *proved* per-component unramifiedness, the tame going-up
criterion (`Conditional.tame_going_up_of_density_purity_and_descent`) makes the
normalized cover `N₁` an integral canonical model.  The Kummer step is genuinely
proved inside that criterion (via `RequestProject.Kummer.no_vertical_ramification`,
hence `RequestProject.Verified.generic_kummer_root_forces_exponent_zero`); only
the purity/pro-étale inputs remain assumed.  Deleting the conditionality "would
be a mathematical error, not streamlining." -/
theorem preabelian_conditional {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R]
    (genFib : Sch ⥤ Gen) (Healthy Smooth : Sch → Prop)
    {Sh₁ : Gen} (N₁ : Sch)
    (D : Kummer.LocalKummerData R)
    (hCL_generic : ∀ C : D.Comp, ∃ (x : D.Pt) (b : FractionRing R),
      D.InComponent x C ∧
      b ^ D.ℓ =
        algebraMap R (FractionRing R) (D.uAt C) *
        algebraMap R (FractionRing R) D.π ^ (D.exponent C))
    (smooth_of_unramified : (∀ C : D.Comp, D.UnramifiedComp C) → Smooth N₁)
    (ep_of_unramified :
      (∀ C : D.Comp, D.UnramifiedComp C) → HasEP genFib Healthy N₁)
    (hi : genFib.obj N₁ ≅ Sh₁) :
    Conditional.GoingUp genFib Healthy Smooth Sh₁ N₁ :=
  Conditional.tame_going_up_of_density_purity_and_descent genFib Healthy Smooth N₁ D
    hCL_generic smooth_of_unramified ep_of_unramified hi

/-- **Statement (Practical large-prime form; named, not proved) — §1.2 of the
source.**  This is a `def` of a `Prop`; no theorem in this repository proves it.

The source: for a fixed saturated symplectic embedding, "outside an effectively
computable finite set of primes, every prime `p ≥ 5` for which the schematic
closure `G_{ℤ_p} ⊆ GSp(L,ψ)` is reductive satisfies the hypotheses of Theorem
`thm:hodge-main`", with the semisimple tensors taken to be the projector, the
Killing form, and its inverse, plus finitely many toric projectors.

This is a packaging statement about the tensor construction: it asserts the
existence of a finite exceptional set `S` beyond which, for the reductive primes,
the explicit degree-four tensor family is admissible at `p` (Definition
`def:admissible-tensors`).  We name that statement here; it is the input the
paper establishes by the tensor construction of §3. -/
def PracticalLargePrimeStatement
    (GZpReductive : ℕ → Prop) (Admissible : ℕ → Prop) : Prop :=
  ∃ S : Finset ℕ, ∀ p : ℕ, 5 ≤ p → p ∉ S → GZpReductive p → Admissible p

end MainResults

/-! ## A representative orthogonal example — §9.2 -/

section OrthogonalExample

/-- **Spin symplectic dimension in the orthogonal example — §9.2 of the
source.**

The source: for `G^ad = SO(2, 2l-1)` with the spin representation of
`Spin(2, 2l-1)`, "the symplectic space has dimension `2^l` when
`l ≡ 1,2 (mod 4)` and `2^{l+1}` when `l ≡ 0,3 (mod 4)`."  This records that
dimension as a function of `l`. -/
def spinSymplecticDim (l : ℕ) : ℕ :=
  if l % 4 = 1 ∨ l % 4 = 2 then 2 ^ l else 2 ^ (l + 1)

/-- **Deformation dimension in the orthogonal example — §9.2 of the source.**

The source: for the `SO(2, 2l-1)` example the complete local rings of the
integral model are `W(k)[[x₁,…,x_{2l-1}]]`, so the relative dimension is
`2l-1`. -/
def orthogonalExampleDim (l : ℕ) : ℕ := 2 * l - 1

/-- **Arithmetic of the good-prime condition — §9.2 of the source.**

The source: "If `p ∤ 6(2l-1)`, the Killing and trace forms on the integral Lie
algebra are perfect, so `π_𝔤, B, B*` are integral."  In particular the
good-prime condition `p ∤ 6(2l-1)` implies `p ∤ (2l-1)`, which is what is used to
make the three degree-four tensors integral. -/
theorem orthogonalExample_good_prime {p l : ℕ} (h : ¬ p ∣ 6 * (2 * l - 1)) :
    ¬ p ∣ (2 * l - 1) := by
  intro hdvd
  exact h (Dvd.dvd.mul_left hdvd 6)

/-- **Arithmetic of the divisor-prime alternative — §9.2 of the source.**

The source: "If `p ≥ 5` divides `2l-1`, then it does not divide `2l+1`.  Replace
the initial spin embedding by the one through `GSpin(2, 2l+1)` …"  This is the
elementary fact that a prime `p ≥ 5` cannot divide both `2l-1` and `2l+1`, since
their difference is `2`. -/
theorem orthogonalExample_divisor_alternative {p l : ℕ} (hp : 5 ≤ p)
    (hdvd : p ∣ (2 * l - 1)) : ¬ p ∣ (2 * l + 1) := by
  intro hdvd'
  rcases Nat.eq_zero_or_pos l with hl | hl
  · subst hl
    have := Nat.le_of_dvd (by norm_num) hdvd'
    omega
  · have hd2 : p ∣ 2 := by
      have h1 : (2 * l + 1) - (2 * l - 1) = 2 := by omega
      have := Nat.dvd_sub hdvd' hdvd
      rwa [h1] at this
    have := Nat.le_of_dvd (by norm_num) hd2
    omega

end OrthogonalExample

end VasiuICM
