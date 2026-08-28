import RequestProject.Crystalline.HomWittCoefficients
import RequestProject.Crystalline.FVModule

/-!
# The `Hom`-into-Witt **candidate** realization of an actual `p`-divisible group

**Quarantine notice (source-fidelity round M-CRYS 4A).**  The module built in
this file is a legitimate, fully verified `F`-`V` module attached to an actual
`p`-divisible group and actual Witt-type coefficient data, but it is **not**
certified to be the object Vasiu §5.2.2 consumes (verdict **C** of
`DIEUDONNE_SOURCE_FIDELITY_AUDIT.md`).  Two independent reasons:

* even for the genuine truncated Witt group schemes, `Hom(G_n, W_n)` computes
  only the unipotent part of the classical contravariant Dieudonné module
  (`Hom(μ_{p^n}, W_n) = 0`, whereas `D(μ_{p^n})` is free of rank one);
* Vasiu's object is the evaluation of the crystal
  *universal vector extension → Lie → dual*, over the ring `R_e` of §5.2.1, with
  filtration the inverse image of the Hodge filtration of `H¹_dR(A/V)` and with
  no Verschiebung at all.

The source-facing carrier is
`Va3.Dieudonne.Messing.MessingDieudonneCrystalData` in
`RequestProject/Crystalline/MessingDieudonneCrystal.lean`, and the (unproved,
unused) comparison is
`Va3.Dieudonne.Messing.HomWittCandidateIsMessingRealization`.

Informal source references (Vasiu, `Va3_src/Va3_2003.tex`).

* Va3 §5.2.2, §5.2.2.1: the object this candidate is *intended* to approximate.
* Va3 §5.2.3–§5.2.4, §5.4.1: the evaluation of the Frobenius crystal, in
  **contravariant** conventions.

## What is constructed here

Given

* an **actual** `VasiuICM.PDivisibleGroup S p` — actual finite locally free
  commutative group schemes `G_n`, actual closed immersions `G_n ↪ G_{n+1}`,
  actual torsion identifications;
* an **actual** coefficient object `HomWittCoefficients S Λ σ p` — the Witt
  group schemes `W_n` with their actual `Λ`-module-scheme structure, Frobenius,
  Verschiebung and truncation (see that file for why this is a structured
  input);

this file **constructs** the candidate

```text
D_cand(G) = lim_n Hom_{S-group schemes}(G_n, W_n)
```

as an actual `Λ`-module with an actual `σ`-semilinear `F`, an actual
`σ⁻¹`-semilinear `V`, and **proves** `F V = V F = p`.  Nothing about the module
is chosen by the caller: it is the actual inverse limit of the actual `Hom`
groups of the actual group schemes of the given `p`-divisible group.

The inverse limit is the contravariant one: the transition
`D_{n+1} → D_n` is `f ↦ R ∘ f ∘ ι`, where `ι : G_n ↪ G_{n+1}` is the actual
transition of the `p`-divisible group and `R : W_{n+1} ↠ W_n` is the actual
truncation.  This is *a* choice of inverse system; the classical inverse system
of Dieudonné theory is indexed differently (restriction along `ι` combined with
the Verschiebung inclusion `W_n ↪ W_{n+1}`), and the two have not been compared
here.  This is recorded as an open convention item in
`DIEUDONNE_SOURCE_FIDELITY_AUDIT.md`.

## Main declarations

* `Va3.Dieudonne.stageModule` — `D_n(G) = Hom(G_n, W_n)`, an actual `Λ`-module.
* `Va3.Dieudonne.stageTrans` — the actual transition `D_{n+1} → D_n`.
* `Va3.Dieudonne.compatibleFamilies` — the actual inverse limit, a submodule of
  the product.
* `Va3.Dieudonne.homWittCandidateModule` — the actual `FVModule` attached to an
  actual `p`-divisible group and actual Witt-type coefficient data (candidate,
  not source-certified).
* `Va3.Dieudonne.PDivisibleGroup.Hom` and `Va3.Dieudonne.homWittCandidateMap` — the
  contravariant functoriality (round instruction §9).
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne

open VasiuICM

variable {S : Scheme.{u}} {Λ : Type u} [CommRing Λ] {sigma : Λ ≃+* Λ} {p : ℕ}

/-! ### The finite levels `D_n(G) = Hom(G_n, W_n)` -/

/-- **The level-`n` Dieudonné module** `D_n(G) = Hom_{S-groups}(G_n, W_n)` of an
actual `p`-divisible group `G`.  It is the actual `Hom`-group of the actual
group schemes, with the `Λ`-module structure induced by the module-scheme
structure of `W_n`. -/
abbrev stageModule (G : PDivisibleGroup S p) (Co : HomWittCoefficients S Λ sigma p)
    (n : ℕ) : Type u :=
  HomModule (Co.act n) (G.stage n).overObj

/-- The transition `G_n ↪ G_{n+1}` of the `p`-divisible group, as a morphism of
the category of `S`-schemes. -/
def transOver (G : PDivisibleGroup S p) (n : ℕ) :
    (G.stage n).overObj ⟶ (G.stage (n + 1)).overObj :=
  Over.homMk (G.transition n) (G.transition_hom n)

/-- **The transition map of the inverse system** `D_{n+1}(G) → D_n(G)`,
`f ↦ R ∘ f ∘ ι`.  It is `Λ`-linear. -/
def stageTrans (G : PDivisibleGroup S p) (Co : HomWittCoefficients S Λ sigma p)
    (n : ℕ) : stageModule G Co (n + 1) →ₗ[Λ] stageModule G Co n :=
  (HomModule.postcomp (A := Co.act (n + 1)) (B := Co.act n) (Co.restr n)
      (Co.restr_act n)).comp
    (HomModule.precomp (Co.act (n + 1)) (transOver G n))

@[simp] theorem hom_stageTrans (G : PDivisibleGroup S p)
    (Co : HomWittCoefficients S Λ sigma p) (n : ℕ) (x : stageModule G Co (n + 1)) :
    HomModule.hom (stageTrans G Co n x)
      = transOver G n ≫ HomModule.hom x ≫ Co.restr n := by
  show (transOver G n ≫ HomModule.hom x) ≫ Co.restr n = _
  rw [Category.assoc]

/-- **The Frobenius on the level-`n` Dieudonné module**, `f ↦ F ∘ f`.  It is
`σ`-semilinear, because the Frobenius of `W_n` is. -/
def stageFrob (G : PDivisibleGroup S p) (Co : HomWittCoefficients S Λ sigma p)
    (n : ℕ) : stageModule G Co n →ₛₗ[(sigma : Λ →+* Λ)] stageModule G Co n :=
  HomModule.postcompSemilinear (A := Co.act n) (B := Co.act n) (sigma : Λ →+* Λ)
    (Co.Frob n) (Co.frob_semilinear n)

/-- **The Verschiebung on the level-`n` Dieudonné module**, `f ↦ V ∘ f`.  It is
`σ⁻¹`-semilinear. -/
def stageVer (G : PDivisibleGroup S p) (Co : HomWittCoefficients S Λ sigma p)
    (n : ℕ) : stageModule G Co n →ₛₗ[((sigma.symm : Λ ≃+* Λ) : Λ →+* Λ)]
      stageModule G Co n :=
  HomModule.postcompSemilinear (A := Co.act n) (B := Co.act n)
    ((sigma.symm : Λ ≃+* Λ) : Λ →+* Λ) (Co.Ver n) (Co.ver_semilinear' n)

@[simp] theorem hom_stageFrob (G : PDivisibleGroup S p)
    (Co : HomWittCoefficients S Λ sigma p) (n : ℕ) (x : stageModule G Co n) :
    HomModule.hom (stageFrob G Co n x) = HomModule.hom x ≫ Co.Frob n := rfl

@[simp] theorem hom_stageVer (G : PDivisibleGroup S p)
    (Co : HomWittCoefficients S Λ sigma p) (n : ℕ) (x : stageModule G Co n) :
    HomModule.hom (stageVer G Co n x) = HomModule.hom x ≫ Co.Ver n := rfl

/-- `F` commutes with the transitions of the inverse system. -/
theorem stageTrans_stageFrob (G : PDivisibleGroup S p)
    (Co : HomWittCoefficients S Λ sigma p) (n : ℕ) (x : stageModule G Co (n + 1)) :
    stageTrans G Co n (stageFrob G Co (n + 1) x)
      = stageFrob G Co n (stageTrans G Co n x) := by
  apply HomModule.ext
  rw [hom_stageTrans, hom_stageFrob, hom_stageFrob, hom_stageTrans,
    Category.assoc, Category.assoc, Category.assoc, ← Co.restr_frob n]

/-- `V` commutes with the transitions of the inverse system. -/
theorem stageTrans_stageVer (G : PDivisibleGroup S p)
    (Co : HomWittCoefficients S Λ sigma p) (n : ℕ) (x : stageModule G Co (n + 1)) :
    stageTrans G Co n (stageVer G Co (n + 1) x)
      = stageVer G Co n (stageTrans G Co n x) := by
  apply HomModule.ext
  rw [hom_stageTrans, hom_stageVer, hom_stageVer, hom_stageTrans,
    Category.assoc, Category.assoc, Category.assoc, ← Co.restr_ver n]

/-- `F V = p` at each finite level. -/
theorem stageFrob_stageVer (G : PDivisibleGroup S p)
    (Co : HomWittCoefficients S Λ sigma p) (n : ℕ) (x : stageModule G Co n) :
    stageFrob G Co n (stageVer G Co n x) = (p : Λ) • x := by
  apply HomModule.ext
  rw [hom_stageFrob, hom_stageVer, HomModule.hom_smul, Category.assoc, Co.ver_frob n]

/-- `V F = p` at each finite level. -/
theorem stageVer_stageFrob (G : PDivisibleGroup S p)
    (Co : HomWittCoefficients S Λ sigma p) (n : ℕ) (x : stageModule G Co n) :
    stageVer G Co n (stageFrob G Co n x) = (p : Λ) • x := by
  apply HomModule.ext
  rw [hom_stageVer, hom_stageFrob, HomModule.hom_smul, Category.assoc, Co.frob_ver n]

/-! ### The inverse limit -/

/-- **The inverse limit** `D(G) = lim_n D_n(G)`, as an actual submodule of the
product of the levels: the compatible families for the actual transition maps.

This is the contravariant Dieudonné module of the actual `p`-divisible group. -/
def compatibleFamilies (G : PDivisibleGroup S p)
    (Co : HomWittCoefficients S Λ sigma p) :
    Submodule Λ (∀ n, stageModule G Co n) where
  carrier := {x | ∀ n, stageTrans G Co n (x (n + 1)) = x n}
  zero_mem' n := by simp
  add_mem' {x y} hx hy n := by rw [Pi.add_apply, Pi.add_apply, map_add, hx n, hy n]
  smul_mem' a x hx n := by rw [Pi.smul_apply, Pi.smul_apply, map_smul, hx n]

/-- The Frobenius of the inverse limit, defined levelwise. -/
def limFrob (G : PDivisibleGroup S p) (Co : HomWittCoefficients S Λ sigma p) :
    (compatibleFamilies G Co) →+ (compatibleFamilies G Co) where
  toFun x := ⟨fun n => stageFrob G Co n (x.1 n), by
    intro n
    rw [stageTrans_stageFrob, x.2 n]⟩
  map_zero' := by
    apply Subtype.ext
    funext n
    exact map_zero _
  map_add' x y := by
    apply Subtype.ext
    funext n
    exact map_add _ _ _

/-- The Verschiebung of the inverse limit, defined levelwise. -/
def limVer (G : PDivisibleGroup S p) (Co : HomWittCoefficients S Λ sigma p) :
    (compatibleFamilies G Co) →+ (compatibleFamilies G Co) where
  toFun x := ⟨fun n => stageVer G Co n (x.1 n), by
    intro n
    rw [stageTrans_stageVer, x.2 n]⟩
  map_zero' := by
    apply Subtype.ext
    funext n
    exact map_zero _
  map_add' x y := by
    apply Subtype.ext
    funext n
    exact map_add _ _ _

/-- **The `Hom`-into-Witt candidate realization of an actual `p`-divisible
group.**

An actual `Λ`-module with an actual `σ`-semilinear Frobenius `F`, an actual
`σ⁻¹`-semilinear Verschiebung `V`, and `F V = V F = p` — all four *proved* from
the actual group schemes and the given coefficient data.

This is **not** certified to be the object of Va3 §5.2.2; see the module
docstring and `DIEUDONNE_SOURCE_FIDELITY_AUDIT.md`. -/
def homWittCandidateModule (G : PDivisibleGroup S p)
    (Co : HomWittCoefficients S Λ sigma p) : FVModule.{u, u} Λ sigma p where
  carrier := compatibleFamilies G Co
  F := limFrob G Co
  V := limVer G Co
  F_semilinear a x := by
    apply Subtype.ext
    funext n
    exact (stageFrob G Co n).map_smul' a (x.1 n)
  V_semilinear a x := by
    apply Subtype.ext
    funext n
    show stageVer G Co n (sigma a • x.1 n) = a • stageVer G Co n (x.1 n)
    rw [map_smulₛₗ]
    show (sigma.symm (sigma a)) • _ = _
    rw [sigma.symm_apply_apply]
  F_V x := by
    apply Subtype.ext
    funext n
    exact stageFrob_stageVer G Co n (x.1 n)
  V_F x := by
    apply Subtype.ext
    funext n
    exact stageVer_stageFrob G Co n (x.1 n)

/-! ### Contravariant functoriality (round instruction §9) -/

/-- **A morphism of `p`-divisible groups**: a compatible family of morphisms of
the actual group schemes.  (`Va3 §5.2` needs the Dieudonné realisation to be
functorial so that duals and tensor powers of Hodge tensors make sense.) -/
structure PDivisibleGroup.Hom (G H : PDivisibleGroup S p) where
  /-- The morphism at level `n`. -/
  app : ∀ n, (G.stage n).overObj ⟶ (H.stage n).overObj
  /-- Each level map is a homomorphism of group schemes. -/
  isMonHom : ∀ n, IsMonHom (app n)
  /-- Compatibility with the transitions of the two towers. -/
  naturality : ∀ n, app n ≫ transOver H n = transOver G n ≫ app (n + 1)

attribute [instance] PDivisibleGroup.Hom.isMonHom

/-- **Contravariant functoriality of the Dieudonné realisation**: a morphism
`u : G ⟶ H` of `p`-divisible groups induces an actual `Λ`-linear map
`D(H) → D(G)` commuting with `F` and `V`. -/
def homWittCandidateMap {G H : PDivisibleGroup S p} (Co : HomWittCoefficients S Λ sigma p)
    (u : PDivisibleGroup.Hom G H) :
    FVModule.Hom (homWittCandidateModule H Co) (homWittCandidateModule G Co) where
  toLinearMap :=
    { toFun := fun x => ⟨fun n => HomModule.precomp (Co.act n) (u.app n) (x.1 n), by
        intro n
        apply HomModule.ext
        rw [hom_stageTrans]
        show transOver G n ≫ (u.app (n + 1) ≫ HomModule.hom (x.1 (n + 1))) ≫ Co.restr n
          = u.app n ≫ HomModule.hom (x.1 n)
        rw [← x.2 n, hom_stageTrans]
        simp only [Category.assoc]
        rw [← Category.assoc (transOver G n) (u.app (n + 1)), ← u.naturality n,
          Category.assoc]⟩
      map_add' := fun x y => by
        apply Subtype.ext
        funext n
        exact map_add _ _ _
      map_smul' := fun a x => by
        apply Subtype.ext
        funext n
        exact (HomModule.precomp (Co.act n) (u.app n)).map_smul a (x.1 n) }
  map_F x := by
    apply Subtype.ext
    funext n
    apply HomModule.ext
    show u.app n ≫ HomModule.hom (x.1 n) ≫ Co.Frob n
      = (u.app n ≫ HomModule.hom (x.1 n)) ≫ Co.Frob n
    rw [Category.assoc]
  map_V x := by
    apply Subtype.ext
    funext n
    apply HomModule.ext
    show u.app n ≫ HomModule.hom (x.1 n) ≫ Co.Ver n
      = (u.app n ≫ HomModule.hom (x.1 n)) ≫ Co.Ver n
    rw [Category.assoc]

/-! ### Non-vacuity -/

/-- **The candidate module of the trivial `p`-divisible group with the trivial
coefficient object is the zero module.**  This is a genuine computation with the
constructed object, not a definition.  It is also the first hostile
anti-vacuity observation: the machinery accepts degenerate, non-Witt
coefficient data. -/
theorem homWittCandidateModule_trivial_subsingleton (S : Scheme.{u}) (Λ : Type u) [CommRing Λ]
    (sigma : Λ ≃+* Λ) (p : ℕ) :
    Subsingleton (homWittCandidateModule (PDivisibleGroup.trivial S p)
      (HomWittCoefficients.trivial S Λ sigma p)).carrier := by
  constructor
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  apply Subtype.ext
  funext n
  apply HomModule.ext
  exact HomWittCoefficients.trivial_endo_ext _ _

end Dieudonne
end Va3
