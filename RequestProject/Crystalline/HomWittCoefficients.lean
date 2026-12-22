import RequestProject.Crystalline.GroupObjectModule
import RequestProject.Crystalline.PDivisibleGroup

/-!
# Witt-type coefficient data for the `Hom`-into-Witt **candidate** construction

**Quarantine notice (source-fidelity round M-CRYS 4A).**  Nothing in this file
is a source-certified model of the Dieudonné crystal that Vasiu consumes.  See
`DIEUDONNE_SOURCE_FIDELITY_AUDIT.md` (verdict **C**).  The object Vasiu §5.2.2
uses is the evaluation of the Frobenius crystal obtained as

```text
universal vector extension  →  Lie  →  dual  →  crystal
```

and is carried in this project by
`RequestProject/Crystalline/MessingDieudonneCrystal.lean`
(`Va3.Dieudonne.Messing.MessingDieudonneCrystalData`).  The construction fed by
the present file is a *candidate realization* only.

## What the classical `Hom`-into-Witt formula does and does not say

For a finite commutative **unipotent** `p`-group scheme `G` killed by `p^n`
over a perfect field `k` one has the classical description

```text
D_u(G) = Hom_{k-groups}(G, W_n)      (equivalently Hom(G, CW) with covectors,
                                      for unipotent G killed by p^n)
```

This is **not** valid for arbitrary finite commutative `p`-group schemes, and
in particular not for the truncations of a general `p`-divisible group: for
`G = μ_{p^n}` (multiplicative type) every homomorphism to the unipotent group
scheme `W_n` is trivial, so `Hom(μ_{p^n}, W_n) = 0`, while the contravariant
Dieudonné module of `μ_{p^n}` is free of rank one over `W_n(k)`.  Hence the
`Hom`-into-Witt formula computes at best the unipotent part, and the earlier
claim in this project that it *is* the classical contravariant Dieudonné module
was incorrect.  The name `HomWittCoefficients` records that this file supplies
an **implementation parameter** for that candidate formula.

## What this file actually provides

An actual datum `HomWittCoefficients`: actual commutative group schemes `W_n`
over the base, an actual `Λ`-module-scheme structure, actual morphisms `F`, `V`
and truncation `R : W_{n+1} ⟶ W_n`, with the actual relations

```text
F (a x) = σ(a) F(x),   V (σ(a) x) = a V(x),   F V = V F = p,
R F = F R,   R V = V R,   p^n = 0 on W_n.
```

These axioms are satisfied by the truncated Witt group schemes, but they do
**not** characterise them: they are invariant under exchanging `F` and `V`
(with `σ ↦ σ⁻¹`), and they are satisfied by the zero group scheme.  Both facts
are proved as hostile anti-vacuity guards in
`RequestProject/Audit/DieudonneSourceFidelityGuards.lean`.

## Why this is a datum and not a construction

Constructing the truncated Witt group scheme `W_n` over `Spec k` as an actual
object of `VasiuICM.CommGroupSchemeOver` requires the passage
*(commutative Hopf algebra) → (affine group scheme)*, which the pinned Mathlib
does not provide (the project's Hopf-algebra carrier
`RequestProject/Concrete/AffineGroupHopf.lean` is not connected to
`AlgebraicGeometry.Scheme`-valued group objects).  Rather than fake it, the
coefficient object is a **structured implementation input**.  Everything
downstream — the module, `F`, `V`, `F V = V F = p`, semilinearity and
functoriality — is then *proved about the candidate*, but no source-level
identification is thereby obtained.

## Main declarations

* `Va3.Dieudonne.HomWittCoefficients` — the coefficient datum (implementation
  parameter, not a source object).
* `Va3.Dieudonne.HomWittCoefficients.trivial` — the (degenerate) coefficient
  object with `W_n = 0`, showing the datum is consistent, and showing that it
  cannot certify anything about the source object.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne

open VasiuICM

/-- **Witt-type coefficient data over `S` for the `Hom`-into-Witt candidate.**

This is an implementation parameter, *not* a source object: the axioms below
are satisfied by the truncated Witt group schemes but do not characterise them
(see the module docstring and the hostile guards).

`W n` is the actual commutative group scheme playing the role of the Witt
vectors of length `n`; `act n` is its actual `Λ`-module-scheme structure
(`Λ = W(k)`); `Frob n` and `Ver n` are the actual Frobenius and Verschiebung;
`restr n : W (n+1) ⟶ W n` is the actual truncation.  All the classical
relations are actual equalities of morphisms of group objects. -/
structure HomWittCoefficients (S : Scheme.{u}) (Λ : Type u) [CommRing Λ]
    (sigma : Λ ≃+* Λ) (p : ℕ) where
  /-- The Witt group schemes `W_n`. -/
  W : ℕ → CommGroupSchemeOver S
  /-- The `Λ`-module-scheme structure of `W_n`. -/
  act : ∀ n, ModuleObj Λ (W n).overObj
  /-- The Frobenius of `W_n`. -/
  Frob : ∀ n, (W n).overObj ⟶ (W n).overObj
  /-- The Frobenius is a homomorphism of group schemes. -/
  frob_isMonHom : ∀ n, IsMonHom (Frob n)
  /-- The Verschiebung of `W_n`. -/
  Ver : ∀ n, (W n).overObj ⟶ (W n).overObj
  /-- The Verschiebung is a homomorphism of group schemes. -/
  ver_isMonHom : ∀ n, IsMonHom (Ver n)
  /-- `F (a x) = σ(a) F(x)`. -/
  frob_semilinear : ∀ n a, (act n).act a ≫ Frob n = Frob n ≫ (act n).act (sigma a)
  /-- `V (σ(a) x) = a V(x)`. -/
  ver_semilinear : ∀ n a, (act n).act (sigma a) ≫ Ver n = Ver n ≫ (act n).act a
  /-- `V F = p` (composition written in diagrammatic order). -/
  frob_ver : ∀ n, Frob n ≫ Ver n = (act n).act (p : Λ)
  /-- `F V = p` (composition written in diagrammatic order). -/
  ver_frob : ∀ n, Ver n ≫ Frob n = (act n).act (p : Λ)
  /-- The truncation `W_{n+1} ↠ W_n`. -/
  restr : ∀ n, (W (n + 1)).overObj ⟶ (W n).overObj
  /-- Truncation is a homomorphism of group schemes. -/
  restr_isMonHom : ∀ n, IsMonHom (restr n)
  /-- Truncation is `Λ`-equivariant. -/
  restr_act : ∀ n a, (act (n + 1)).act a ≫ restr n = restr n ≫ (act n).act a
  /-- Truncation commutes with Frobenius. -/
  restr_frob : ∀ n, restr n ≫ Frob n = Frob (n + 1) ≫ restr n
  /-- Truncation commutes with Verschiebung. -/
  restr_ver : ∀ n, restr n ≫ Ver n = Ver (n + 1) ≫ restr n
  /-- `p^n` annihilates `W_n`. -/
  act_pPow : ∀ n, (act n).act ((p : Λ) ^ n) = 1

namespace HomWittCoefficients

attribute [instance] HomWittCoefficients.frob_isMonHom
  HomWittCoefficients.ver_isMonHom HomWittCoefficients.restr_isMonHom

variable {S : Scheme.{u}} {Λ : Type u} [CommRing Λ] {sigma : Λ ≃+* Λ} {p : ℕ}

/-- `F` is `σ⁻¹`-equivariant in the form needed for the Verschiebung of the
Dieudonné module: `act a ≫ V = V ≫ act (σ⁻¹ a)`. -/
theorem ver_semilinear' (Co : HomWittCoefficients S Λ sigma p) (n : ℕ) (a : Λ) :
    (Co.act n).act a ≫ Co.Ver n = Co.Ver n ≫ (Co.act n).act (sigma.symm a) := by
  have := Co.ver_semilinear n (sigma.symm a)
  rwa [sigma.apply_symm_apply] at this

/-! ### Non-vacuity -/

/-- Any two endomorphisms of the trivial group scheme, as an object over `S`,
are equal: the structure morphism is the identity. -/
theorem trivial_endo_ext {S : Scheme.{u}}
    (f g : (CommGroupSchemeOver.trivial S).overObj ⟶ (CommGroupSchemeOver.trivial S).overObj) :
    f = g := by
  apply Over.OverMorphism.ext
  have hf : f.left = 𝟙 S := by simpa using! Over.w f
  have hg : g.left = 𝟙 S := by simpa using! Over.w g
  rw [hf, hg]

/-- The `Λ`-module-scheme structure on the trivial group scheme: every scalar
acts by the identity, which is also the trivial morphism. -/
def trivialModuleObj (S : Scheme.{u}) (Λ : Type u) [CommRing Λ] :
    ModuleObj Λ (CommGroupSchemeOver.trivial S).overObj where
  act _ := 𝟙 _
  isMonHom _ := inferInstance
  act_one := rfl
  act_mul _ _ := (Category.comp_id _).symm
  act_zero := trivial_endo_ext _ _
  act_add _ _ := trivial_endo_ext _ _

/-- **The trivial (zero) coefficient object**, with `W_n = 0` for all `n`.
It witnesses that `HomWittCoefficients` is a consistent datum; it is of
course degenerate, and produces the zero Dieudonné module. -/
def trivial (S : Scheme.{u}) (Λ : Type u) [CommRing Λ] (sigma : Λ ≃+* Λ) (p : ℕ) :
    HomWittCoefficients S Λ sigma p where
  W _ := CommGroupSchemeOver.trivial S
  act _ := trivialModuleObj S Λ
  Frob _ := 𝟙 _
  frob_isMonHom _ := inferInstance
  Ver _ := 𝟙 _
  ver_isMonHom _ := inferInstance
  frob_semilinear _ _ := rfl
  ver_semilinear _ _ := rfl
  frob_ver _ := trivial_endo_ext _ _
  ver_frob _ := trivial_endo_ext _ _
  restr _ := 𝟙 _
  restr_isMonHom _ := inferInstance
  restr_act _ _ := rfl
  restr_frob _ := rfl
  restr_ver _ := rfl
  act_pPow _ := trivial_endo_ext _ _

end HomWittCoefficients

end Dieudonne
end Va3
