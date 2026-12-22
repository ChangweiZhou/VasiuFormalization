import RequestProject.Crystalline.MessingDieudonneCrystal

/-!
# Source-fidelity guards for the Dieudonné layer (round M-CRYS 4A)

This module implements the guards required by the source-fidelity round.  It
adds no new mathematics to the program; what it does contain are the *hostile*
anti-vacuity theorems that justify verdict **C** of
`DIEUDONNE_SOURCE_FIDELITY_AUDIT.md`, together with build-failing type checks
keeping the two sides apart:

1. **The candidate machinery is a generic `F`-`V`-module machine.**
   `homWittCandidate_trivialCoefficients_subsingleton`: with the degenerate
   (non-Witt) coefficient object, *every* `p`-divisible group — of any height —
   receives the zero module.  So a construction of a "Dieudonné module" by this
   machinery certifies nothing about the source functor.
   `swapFV`: the coefficient axioms are invariant under exchanging Frobenius
   and Verschiebung (with `σ ↦ σ⁻¹`), and `swapFV_stageFrob` /`swapFV_stageVer`
   show that the resulting candidate has `F` and `V` interchanged.  Hence the
   axioms of `HomWittCoefficients` do not pin down which operator is the
   Frobenius: the direction of `F` is *algebraically proved on the candidate*,
   never *source-certified on the Messing realization*.

2. **The source-facing carrier really constrains its crystal.**
   `messing_lieDual_subsingleton_of_trivial_candidate_realization`: if the
   candidate built from the degenerate coefficient object were a Messing
   realization, then every dual Lie algebra of the universal vector extension
   would vanish.  Thus the trivial coefficient instance cannot discharge the
   source-facing boundary, and no source-facing statement may be established
   from it.

3. **Separation of the two objects.**  The type checks below record that the
   candidate module and `MessingDieudonneCrystalData` are different types, that
   the only bridge between them is the *unproved* statement
   `HomWittCandidateIsMessingRealization`, and that the existence of Messing
   data is a single boundary (`MessingDieudonneCrystalExistsStatement`) which
   is not implied by anything in the project.

The complementary textual guard (no declaration may call the candidate "the
Vasiu Dieudonné crystal", and no source-facing statement may mention the
trivial coefficient object) is `scripts/check_dieudonne_source_fidelity.sh`.
-/

universe u

open CategoryTheory AlgebraicGeometry
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne
namespace SourceFidelityAudit

open VasiuICM Messing Messing.Quarantine

/-! **Round M-CRYS 5C note.**  The Messing datum of round M-CRYS 4A
(`MessingDieudonneCrystalData`, `UniversalVectorExtensionTower`,
`LieAlgebraDatum`) has since been quarantined in
`Va3.Dieudonne.Messing.Quarantine`; the guards below still apply to it, and the
source-facing guards of the new carrier are in
`RequestProject/Audit/MessingCarrierSourceFidelityGuards.lean`. -/

section Candidate

variable {S : Scheme.{u}} {Λ : Type u} [CommRing Λ] {sigma : Λ ≃+* Λ} {p : ℕ}

/-! ## 1. Hostile test: the candidate accepts non-source coefficient data -/

/-- Every morphism of `S`-schemes into the trivial group scheme is determined by
its source: the trivial group scheme is terminal in `Over S`. -/
theorem trivial_hom_ext {X : Over S}
    (f g : X ⟶ (CommGroupSchemeOver.trivial S).overObj) : f = g := by
  apply Over.OverMorphism.ext
  have hf : f.left = X.hom := by simpa using! Over.w f
  have hg : g.left = X.hom := by simpa using! Over.w g
  rw [hf, hg]

/-- **Hostile anti-vacuity test (a).**  Instantiating the M-CRYS 4 machinery
with the degenerate, manifestly non-Witt coefficient object produces a perfectly
valid `F`-`V` module — the zero one — for *every* actual `p`-divisible group,
whatever its height.

Since the classical contravariant Dieudonné module of a `p`-divisible group of
height `h > 0` is free of rank `h`, this shows that the machinery is a generic
`F`-`V`-module machine: it cannot, by itself, certify that its output is the
source Dieudonné functor. -/
theorem homWittCandidate_trivialCoefficients_subsingleton (G : PDivisibleGroup S p) :
    Subsingleton
      (homWittCandidateModule G (HomWittCoefficients.trivial S Λ sigma p)).carrier := by
  constructor
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  apply Subtype.ext
  funext n
  apply HomModule.ext
  exact trivial_hom_ext _ _

/-- **Hostile anti-vacuity test (b), coefficient side.**  Exchanging the
Frobenius and the Verschiebung of a coefficient object, and replacing `σ` by
`σ⁻¹`, again satisfies every axiom of `HomWittCoefficients`.

Consequently those axioms do not distinguish the Frobenius from the
Verschiebung of the Witt group schemes: the "correct direction" of `F` is a
property of the intended interpretation, not a consequence of the formalized
data. -/
def swapFV (Co : HomWittCoefficients S Λ sigma p) :
    HomWittCoefficients S Λ sigma.symm p where
  W := Co.W
  act := Co.act
  Frob := Co.Ver
  frob_isMonHom := Co.ver_isMonHom
  Ver := Co.Frob
  ver_isMonHom := Co.frob_isMonHom
  frob_semilinear := Co.ver_semilinear'
  ver_semilinear n a := by
    have := Co.frob_semilinear n (sigma.symm a)
    rwa [sigma.apply_symm_apply] at this
  frob_ver := Co.ver_frob
  ver_frob := Co.frob_ver
  restr := Co.restr
  restr_isMonHom := Co.restr_isMonHom
  restr_act := Co.restr_act
  restr_frob := Co.restr_ver
  restr_ver := Co.restr_frob
  act_pPow := Co.act_pPow

/-- **Hostile anti-vacuity test (b), module side.**  The Frobenius of the
candidate built from the swapped coefficient object *is* the Verschiebung of the
candidate built from the original one. -/
theorem swapFV_stageFrob (G : PDivisibleGroup S p) (Co : HomWittCoefficients S Λ sigma p)
    (n : ℕ) (x : stageModule G Co n) :
    stageFrob G (swapFV Co) n x = stageVer G Co n x := rfl

/-- The mirror statement: the Verschiebung of the swapped candidate is the
Frobenius of the original one. -/
theorem swapFV_stageVer (G : PDivisibleGroup S p) (Co : HomWittCoefficients S Λ sigma p)
    (n : ℕ) (x : stageModule G Co n) :
    stageVer G (swapFV Co) n x = stageFrob G Co n x := rfl

end Candidate

/-! ## 2. The source-facing carrier is not dischargeable by the candidate -/

section Messing

variable {S : Scheme.{u}} {Λ : Type u} [CommRing Λ] {sigma : Λ ≃+* Λ} {p : ℕ}

/-- **Guard: the trivial coefficient object cannot certify the source object.**

If the candidate built from the degenerate coefficient object were a Messing
realization of some Messing datum `D`, then every `Λ`-dual of the Lie algebra of
the universal vector extension recorded in `D` would be zero.  In particular no
source-facing statement about a `p`-divisible group with a nonzero dual Lie
algebra can be obtained from the trivial coefficient instance. -/
theorem messing_lieDual_subsingleton_of_trivial_candidate_realization
    (G : PDivisibleGroup S p)
    (D : MessingDieudonneCrystalData Λ (sigma : Λ →+* Λ) p G)
    (h : HomWittCandidateIsMessingRealization
      (HomWittCoefficients.trivial S Λ sigma p) G D) (n : ℕ) :
    Subsingleton (Module.Dual Λ (D.lie n).carrier) := by
  obtain ⟨e, -, -⟩ := h
  haveI : Subsingleton
      (homWittCandidateModule G (HomWittCoefficients.trivial S Λ sigma p)).carrier :=
    homWittCandidate_trivialCoefficients_subsingleton G
  haveI : Subsingleton D.crystal.carrier :=
    Function.Injective.subsingleton (e.symm.injective)
  exact lieDual_subsingleton_of_crystal_subsingleton D this n

/-! ## 3. Type-level separation guards -/

/-- Guard: the source-facing carrier is indexed by the actual `p`-divisible
group and is a *different type* from the candidate module. -/
example (G : PDivisibleGroup S p) : Type (u + 1) :=
  MessingDieudonneCrystalData Λ (sigma : Λ →+* Λ) p G

/-- Guard: the existence of Messing data is one sharply typed boundary. -/
example (G : PDivisibleGroup S p) : Prop :=
  MessingDieudonneCrystalExistsStatement Λ (sigma : Λ →+* Λ) p G

/-- Guard: the only bridge from the candidate to the source object is the
comparison statement, which is a `Prop` and is not proved anywhere. -/
example (Co : HomWittCoefficients S Λ sigma p) (G : PDivisibleGroup S p) : Prop :=
  HomWittCandidateIsMessingRealizationStatement Co G

/-- Guard: the Messing datum carries Messing's universal vector extension of the
levels of the actual `p`-divisible group, in the source orientation (extension
*of* `G_n`, kernel vectorial). -/
example (G : PDivisibleGroup S p)
    (D : MessingDieudonneCrystalData Λ (sigma : Λ →+* Λ) p G) (n : ℕ) :
    IsUniversalVectorExtension (D.uve.level n) := D.uve.universal n

/-- Guard: in a Messing datum the crystal surjects onto the dual of the Lie
algebra of the universal vector extension — the `Lie`-then-`dual` order of
Va3 §5.2.2. -/
example (G : PDivisibleGroup S p)
    (D : MessingDieudonneCrystalData Λ (sigma : Λ →+* Λ) p G) (n : ℕ) :
    Function.Surjective (D.dualLevel n) := D.dualLevel_surjective n

/-- Guard: a vector extension now carries the actual exactness data (`proj` is
an epimorphism and `incl` is its kernel), not merely `incl ≫ proj = 1`. -/
example {Vec : CommGroupSchemeOver S → Prop} {A : CommGroupSchemeOver S}
    (X : VectorExtension Vec A) {Z : Over S} (h : Z ⟶ X.E.overObj)
    (hh : h ≫ X.proj = 1) : ∃! g : Z ⟶ X.ker.overObj, g ≫ X.incl = h :=
  X.incl_isKernel h hh

/-- Guard: Vasiu's filtration axiom on the source object is the divisibility of
`Φ_M` on `F¹(M)` (Va3 §5.2.2), **not** an identification with the image of a
Verschiebung. -/
example (G : PDivisibleGroup S p)
    (D : MessingDieudonneCrystalData Λ (sigma : Λ →+* Λ) p G)
    (m : D.crystal.carrier) (hm : m ∈ D.Fil) : ∃ m', D.crystal.F m = (p : Λ) • m' :=
  D.frob_Fil_divisible m hm

end Messing

end SourceFidelityAudit
end Dieudonne
end Va3
