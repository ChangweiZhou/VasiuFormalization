import RequestProject.Crystalline.ModuleVectorGroupBaseChange
import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# `V(M)` is locally a vector group for a finite projective module `M`

Informal source references.

* B. Mazur and W. Messing, *Universal extensions and one dimensional crystalline
  cohomology*, LNM 370, I §1: the extensions considered are extensions by the
  vector group `V(M) = Spec Sym(M)` of a **finite locally free** `O_S`-module
  `M`; over an affine base `Spec R` a finite locally free module is a finitely
  generated projective `R`-module, not necessarily free.
* W. Messing, LNM 264, I §1: the functor of points of `V(M)`.

`RequestProject/Crystalline/ModuleVectorGroupFree.lean` proves that `V(M)` is an
actual vector group when `M` has a *global* finite basis.  That hypothesis is
not the source-faithful one.  This file removes it:

* §1 specializes the base-change theorem of
  `RequestProject/Crystalline/ModuleVectorGroupBaseChange.lean` to a
  localization `R → R_f`, `M → M_f`, giving an actual isomorphism of group
  schemes `V(M) ×_{Spec R} Spec R_f ≅ V(M_f)`;
* §2 covers `Spec R` by the basic opens `Spec R_{f_i}` on which the localized
  modules `M_{f_i}` of a finitely generated projective module `M` are finite
  free, and deduces `IsVectorGroupLocally (moduleVectorGroup R M)`;
* §3 packages this as an actual `LocallyFreeVectorGroup (Spec R)`.

## Main declarations

* `VasiuICM.ModuleVectorGroup.localizationIsoModule` — the actual group-scheme
  isomorphism `V(M)_{R_f} ≅ V(M_f)`.
* `VasiuICM.isVectorGroupLocally_moduleVectorGroup` — for `M` finite projective,
  `V(M)` is Zariski-locally a vector group.
* `VasiuICM.locallyFreeVectorGroupOfFiniteProjective` — the actual locally free
  vector group of a finite projective module.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace VasiuICM
namespace ModuleVectorGroup

/-! ## 1. The localization case of the base-change theorem -/

section Localization

variable {R : CommRingCat.{u}} {M : Type u} [AddCommGroup M] [Module R M]

variable (R) in
/-- The localization `R_f` of `R` away from `f`, as an object of
`CommRingCat`. -/
abbrev awayRing (f : R) : CommRingCat.{u} := CommRingCat.of (Localization.Away f)

variable (M) in
/-- The localization `M_f` of the module `M` away from `f`. -/
abbrev awayModule (f : R) : Type u := LocalizedModule (Submonoid.powers f) M

/-- The localization map `M → M_f`, an actual base change of `M` along
`R → R_f`. -/
theorem isBaseChange_awayModule (f : R) :
    IsBaseChange (awayRing R f) (LocalizedModule.mkLinearMap (Submonoid.powers f) M) :=
  IsLocalizedModule.isBaseChange (Submonoid.powers f) _ _

/-- **The base change of `V(M)` along a localization `R → R_f` is `V(M_f)`**
(Mazur–Messing I §1, in the localization case): an actual isomorphism of
commutative group schemes over `Spec R_f`. -/
def localizationIsoModule (f : R) :
    GroupSchemeIsoOver ((moduleVectorGroup R M).baseChange (specAlg R (awayRing R f)))
      (moduleVectorGroup (awayRing R f) (awayModule M f)) :=
  baseChangeIsoModule (LocalizedModule.mkLinearMap (Submonoid.powers f) M)
    (isBaseChange_awayModule f)

/-- **The base change of `V(M)` along `R → R_f` is a vector group as soon as
`M_f` is finite free.** -/
theorem isVectorGroup_baseChange_away (f : R)
    [Module.Free (awayRing R f) (awayModule M f)]
    [Module.Finite (awayRing R f) (awayModule M f)] :
    IsVectorGroup ((moduleVectorGroup R M).baseChange (specAlg R (awayRing R f))) :=
  isVectorGroup_baseChange_moduleVectorGroup (isBaseChange_awayModule f)
    (Module.Free.chooseBasis (awayRing R f) (awayModule M f))

end Localization

end ModuleVectorGroup

/-! ## 2. Local freeness of a finite projective module -/

open ModuleVectorGroup in
/-- **A basic-open cover trivializing a finite projective module.**

For a finitely generated projective `R`-module `M` there is a family `s` of
elements of `R` generating the unit ideal such that every localization `M_{s i}`
is a free `R_{s i}`-module.  This is the affine form of "finite projective =
finite locally free"; the free locus of a finitely presented module is open
(Mathlib's `Module.freeLocus`), and it is everything for a projective module. -/
theorem exists_spanning_family_free_localizations (R : CommRingCat.{u}) (M : Type u)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    ∃ (s : PrimeSpectrum R → R), Ideal.span (Set.range s) = ⊤ ∧
      ∀ p, Module.Free (Localization.Away (s p)) (LocalizedModule (Submonoid.powers (s p)) M) := by
  classical
  haveI : Module.FinitePresentation R M := Module.finitePresentation_of_projective _ _
  have key : ∀ p : PrimeSpectrum R, ∃ r : R, r ∉ p.asIdeal ∧
      Module.Free (Localization.Away r) (LocalizedModule (Submonoid.powers r) M) := by
    intro p
    have hmem : p ∈ Module.freeLocus R M := by
      rw [Module.freeLocus_eq_univ_iff.mpr inferInstance]; trivial
    haveI : Module.Free (Localization.AtPrime p.asIdeal)
        (LocalizedModule p.asIdeal.primeCompl M) := hmem
    obtain ⟨r, hr, hr', -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
      p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M)
      (Localization.AtPrime p.asIdeal)
    exact ⟨r, hr, hr'⟩
  choose s hs hfree using key
  refine ⟨s, ?_, hfree⟩
  by_contra h
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
  exact hs ⟨m, hm.isPrime⟩ (hle (Ideal.subset_span ⟨⟨m, hm.isPrime⟩, rfl⟩))

/-- **`V(M)` is Zariski-locally a vector group for every finite projective
module `M`** (Mazur–Messing I §1: the vector group of a finite locally free
module).

No global basis is assumed: the cover is the basic-open cover of `Spec R` on
which `M` becomes free, and on each member the base change of `V(M)` is
identified with the vector group of the localized module by the actual
base-change isomorphism. -/
theorem isVectorGroupLocally_moduleVectorGroup (R : CommRingCat.{u}) (M : Type u)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    IsVectorGroupLocally (moduleVectorGroup R M) := by
  classical
  obtain ⟨s, hspan, hfree⟩ := exists_spanning_family_free_localizations R M
  refine ⟨(Scheme.affineOpenCoverOfSpanRangeEqTop s hspan).openCover, fun i => ?_⟩
  have hf : (Scheme.affineOpenCoverOfSpanRangeEqTop s hspan).openCover.f i
      = ModuleVectorGroup.specAlg R (ModuleVectorGroup.awayRing R (s i)) := rfl
  rw [hf]
  haveI := hfree i
  exact ModuleVectorGroup.isVectorGroup_baseChange_away (M := M) (s i)

/-! ## 3. The actual locally free vector group of a finite projective module -/

/-- **The locally free vector group of a finite projective module** (round
M-CRYS 6G-R §5): the actual group scheme `V(M) = Spec Sym_R(M)`, together with
the proof that it is Zariski-locally a vector group.

This is the source-faithful module-to-vector-group constructor: it applies to
every finitely generated projective module, i.e. to every finite locally free
`O_{Spec R}`-module, and not only to a globally free one. -/
def locallyFreeVectorGroupOfFiniteProjective (R : CommRingCat.{u}) (M : Type u) [AddCommGroup M]
    [Module R M] [Module.Finite R M] [Module.Projective R M] :
    Va3.Dieudonne.Messing.LocallyFreeVectorGroup (Spec R) where
  toGroup := moduleVectorGroup R M
  isVectorGroupLocally := isVectorGroupLocally_moduleVectorGroup R M

@[simp] theorem locallyFreeVectorGroupOfFiniteProjective_toGroup (R : CommRingCat.{u}) (M : Type u)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    (locallyFreeVectorGroupOfFiniteProjective R M).toGroup = moduleVectorGroup R M := rfl

/-- The finite free constructor of `ModuleVectorGroupFree.lean` is the
specialization of the finite projective one. -/
theorem locallyFreeVectorGroupOfFinFree_eq (R : CommRingCat.{u}) (M : Type u) [AddCommGroup M]
    [Module R M] [Module.Free R M] [Module.Finite R M] :
    locallyFreeVectorGroupOfFinFree R M = locallyFreeVectorGroupOfFiniteProjective R M := rfl

/-- The basis-indexed constructor of `ModuleVectorGroupFree.lean` is the
specialization of the finite projective one. -/
theorem locallyFreeVectorGroupOfBasis_eq {R : CommRingCat.{u}} {M : Type u} [AddCommGroup M]
    [Module R M] {n : Type u} [Fintype n] (b : Module.Basis n R M) :
    letI : Module.Free R M := Module.Free.of_basis b
    letI : Module.Finite R M := Module.Finite.of_basis b
    locallyFreeVectorGroupOfBasis b = locallyFreeVectorGroupOfFiniteProjective R M := rfl

end VasiuICM

end
