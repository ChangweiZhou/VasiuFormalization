import Mathlib.RingTheory.TensorProduct.Free
import RequestProject.Conditional.AE3PiLocalizationBase

/-!
# The source-exact module layer `M₀ → M` of Vasiu §4.3.6(3)

This module implements the **free-module layer** sitting on top of the base
spine built in `RequestProject/Conditional/AE3PiLocalizationBase.lean`, in the
shape prescribed by §9, item 2 ("Prompt 3 — `M₀ → M`") of
`ARCHITECTURE_INVERSION_AE3_O_PI_R0_R_SELECTION.md`.

## The source text

Vasiu, *Integral canonical models of Shimura varieties of preabelian type*,
§4.3.6 3), verbatim:

> Let `R` be a noetherian, reduced, faithfully flat, local `O`-algebra.  Let `M`
> be a free `R`-module of finite rank.  Let `H′` be a reductive subgroup of
> `GL(M)_{R[1/π]}`.  We assume there is a noetherian, integral, local
> `O`-subalgebra `R₀` of `R` such that `R` is the strict henselization of `R₀`,
> `M` is obtained by extension of scalars from a free `R₀`-module `M₀` and `H′`
> is the pull back of a reductive subgroup `H′₀` of `GL(M₀)_{R₀[1/π]}`.  We also
> assume the existence of a projector `Π` of `End(M)` having the properties:
> — its image `Lie` is such that `Lie[1/π] = Lie(H′)`;
> — as a projector of `End(M[1/π])` it is fixed by `H′`.
> So we have a direct sum decomposition `End(M) = Lie ⊕ Ker(Π)` preserved after
> inverting `π` by the action of `H′` on `End(M[1/π])`.

and, further down, the component modules `M ⊗_R R/I_i` (the source's ambient
`GL(M ⊗ R/I_i)`) and `M ⊗_R R₁₂` with `R₁₂ = R/(I₁+I₂)`.

## What this module does

* `M` is **not** a free-standing module carrying a decorative proposition
  "`M` is obtained by extension of scalars from `M₀`".  It is the actual
  construction `M := R ⊗[R₀] M₀` (`extendedModule`), whose freeness, finiteness
  and rank are *derived*.  For the situation in which a module `M` is given
  beforehand, `ScalarExtensionPresentation` carries an **actual**
  `≃ₗ[R]`-isomorphism `R ⊗[R₀] M₀ ≃ₗ[R] M` — data, not a Prop — and every
  consequence is derived through it.
* `M₀[1/π]`, `M[1/π]` are the `π`-localizations of the two modules, formed with
  the `π`-localized rings of the base spine, and the two source identifications
  are **constructed isomorphisms**, not hypotheses:
  `M[1/π] ≃ₗ R[1/π] ⊗[R₀] M₀ ≃ₗ R[1/π] ⊗[R₀[1/π]] M₀[1/π]`.
* the component modules `M ⊗_R R/I_i` and `M ⊗_R R/(I_i+I_j)` of the source,
  again with freeness and finiteness derived, together with the canonical
  comparison with the base change of `M₀`.
* the **projector transport audit**: the source's `Π` is an idempotent
  `R`-endomorphism of `End(M)`; the direct sum decomposition
  `End(M) = Lie ⊕ Ker(Π)` is *proved* (`endDecomposition`), and idempotence is
  proved to be preserved by every base change occurring in §4.3.6(3)
  (`isIdempotentElem_baseChange`), in particular by `π`-localization and by
  passage to a component or an overlap.

No affine group occurs in this module: `GL(M)`, `H′₀`, `H′` and the statement
`Lie[1/π] = Lie(H′)` need an affine-group constructor for `GL` of a free module,
which pinned Mathlib and this project both lack (a Target-O gap recorded in
`AE3_O_PI_LOCALIZATION_MATHLIB_AUDIT.md` §4).  What is formalized here is
exactly the module-theoretic part of the source hypotheses, and nothing is
asserted about groups.
-/

namespace VasiuICM

open TensorProduct
open PiLocalizationBase

universe u u₀ uR uM v

namespace ModuleBase

/-! ## 1. `M` is obtained from `M₀` by extension of scalars

Vasiu §4.3.6(3): "`M` is obtained by extension of scalars from a free
`R₀`-module `M₀`".  This is realized as a construction, so that no proposition
"there exists an extension of scalars" is ever carried as data.
-/

section ScalarExtension

variable (R₀ : Type u₀) [CommRing R₀] (R : Type uR) [CommRing R] [Algebra R₀ R]
variable (M₀ : Type uM) [AddCommGroup M₀] [Module R₀ M₀]

/-- **`M = M₀ ⊗_{R₀} R` of Vasiu §4.3.6(3)**: the `R`-module obtained from the
free `R₀`-module `M₀` by extension of scalars along `R₀ → R`.

The source's `M` is *defined* to be this, rather than being an arbitrary module
accompanied by a proposition asserting that such an `M₀` exists. -/
abbrev extendedModule : Type (max uR uM) := R ⊗[R₀] M₀

/-- **Freeness of `M` is derived**, not assumed: Vasiu's "`M` is a free
`R`-module" follows from "`M₀` is a free `R₀`-module" together with `M = R ⊗ M₀`. -/
theorem free_extendedModule [Module.Free R₀ M₀] :
    Module.Free R (extendedModule R₀ R M₀) := inferInstance

/-- **Finiteness of the rank of `M` is derived** from that of `M₀`
(Vasiu §4.3.6(3): "`M` a free `R`-module of finite rank"). -/
theorem finite_extendedModule [Module.Finite R₀ M₀] :
    Module.Finite R (extendedModule R₀ R M₀) := inferInstance

/-- **The rank is preserved by the extension of scalars** `M₀ ↦ M = R ⊗ M₀`;
this is the precise content of "of finite rank" being inherited in
Vasiu §4.3.6(3). -/
theorem finrank_extendedModule [Nontrivial R₀] [Nontrivial R] [Module.Free R₀ M₀] :
    Module.finrank R (extendedModule R₀ R M₀) = Module.finrank R₀ M₀ :=
  Module.finrank_baseChange

/-- The canonical `R₀`-linear map `M₀ → M = R ⊗[R₀] M₀`, `m ↦ 1 ⊗ m`. -/
def toExtendedModule : M₀ →ₗ[R₀] extendedModule R₀ R M₀ := TensorProduct.mk R₀ R M₀ 1

@[simp] theorem toExtendedModule_apply (m : M₀) :
    toExtendedModule R₀ R M₀ m = (1 : R) ⊗ₜ[R₀] m := rfl

/-- **`M₀ ⊆ M`.**  When `R` is a faithfully flat `R₀`-algebra — which is one of
the standard consequences of "`R` is the strict henselization of `R₀`" recorded
in `PiLocalizationBase.StrictHenselianSourceExtension` — the canonical map
`M₀ → M` is injective, so the source's phrase "`M` is obtained by extension of
scalars from `M₀`" really does present `M₀` inside `M`. -/
theorem toExtendedModule_injective [Module.FaithfullyFlat R₀ R] :
    Function.Injective (toExtendedModule R₀ R M₀) :=
  Module.FaithfullyFlat.tensorProduct_mk_injective M₀

/-- A basis of `M₀` gives a basis of `M = R ⊗[R₀] M₀` on the same index type;
this is the constructive form of `finrank_extendedModule`. -/
noncomputable def extendedBasis {ι : Type*} (b : Module.Basis ι R₀ M₀) :
    Module.Basis ι R (extendedModule R₀ R M₀) :=
  Algebra.TensorProduct.basis R b

@[simp] theorem extendedBasis_apply {ι : Type*} (b : Module.Basis ι R₀ M₀) (i : ι) :
    extendedBasis R₀ R M₀ b i = (1 : R) ⊗ₜ[R₀] b i :=
  Algebra.TensorProduct.basis_apply b i

/-- **The presentation of a given module as an extension of scalars.**

If a module `M` over `R` is given in advance (as it is in the source, where `M`
is introduced before `M₀`), the sentence "`M` is obtained by extension of
scalars from `M₀`" is recorded as an **actual isomorphism**
`R ⊗[R₀] M₀ ≃ₗ[R] M`, i.e. as data, never as a bare existence proposition: a
proposition of that shape would be decorative, since nothing downstream could
use it to transport a basis, a rank, or a projector. -/
structure ScalarExtensionPresentation (M : Type*) [AddCommGroup M] [Module R M] where
  /-- The comparison isomorphism realizing `M` as `R ⊗[R₀] M₀`. -/
  equiv : extendedModule R₀ R M₀ ≃ₗ[R] M

namespace ScalarExtensionPresentation

variable {R₀ R M₀} {M : Type*} [AddCommGroup M] [Module R M]

/-- Freeness transported through a presentation of `M` as `R ⊗[R₀] M₀`. -/
theorem free (p : ScalarExtensionPresentation R₀ R M₀ M) [Module.Free R₀ M₀] :
    Module.Free R M :=
  Module.Free.of_equiv p.equiv

/-- Finiteness transported through a presentation of `M` as `R ⊗[R₀] M₀`. -/
theorem finite (p : ScalarExtensionPresentation R₀ R M₀ M) [Module.Finite R₀ M₀] :
    Module.Finite R M :=
  Module.Finite.equiv p.equiv

/-- The rank of a presented module equals the rank of `M₀`. -/
theorem finrank (p : ScalarExtensionPresentation R₀ R M₀ M) [Nontrivial R₀] [Nontrivial R]
    [Module.Free R₀ M₀] : Module.finrank R M = Module.finrank R₀ M₀ := by
  rw [← finrank_extendedModule R₀ R M₀]
  exact (p.equiv.finrank_eq).symm

/-- A basis of `M₀` transported to a presented `M`. -/
noncomputable def basis (p : ScalarExtensionPresentation R₀ R M₀ M) {ι : Type*}
    (b : Module.Basis ι R₀ M₀) : Module.Basis ι R M :=
  (extendedBasis R₀ R M₀ b).map p.equiv

end ScalarExtensionPresentation

/-- The tautological presentation: `R ⊗[R₀] M₀` is presented as itself. -/
def scalarExtensionPresentationSelf :
    ScalarExtensionPresentation R₀ R M₀ (extendedModule R₀ R M₀) :=
  ⟨LinearEquiv.refl _ _⟩

end ScalarExtension

/-! ## 2. `π`-localized modules

Vasiu §4.3.6(3) uses `M[1/π]` (and, through `GL(M₀)_{R₀[1/π]}`, also
`M₀[1/π]`).  Both are formed over the `π`-localized rings of
`PiLocalizationBase`.
-/

section PiLocalizedModules

variable (O : Type u) [CommRing O] (π : O)
variable (B : Type*) [CommRing B] [Algebra O B]
variable (N : Type*) [AddCommGroup N] [Module B N]

/-- **`N[1/π]` for a module `N` over an `O`-algebra `B`** (Vasiu §4.3.6(3):
`M[1/π]`, `M₀[1/π]`): the base change of `N` along `B → B[1/π]`.  As with the
rings, this is inversion of the uniformizer, never a fraction field. -/
abbrev piLocalizedModule : Type _ := PiLocalization O π B ⊗[B] N

/-- Freeness of a `π`-localized module is derived from freeness downstairs. -/
theorem free_piLocalizedModule [Module.Free B N] :
    Module.Free (PiLocalization O π B) (piLocalizedModule O π B N) := inferInstance

/-- Finiteness of a `π`-localized module is derived from finiteness downstairs. -/
theorem finite_piLocalizedModule [Module.Finite B N] :
    Module.Finite (PiLocalization O π B) (piLocalizedModule O π B N) := inferInstance

/-- The rank is unchanged by `π`-localization, provided the localization is not
the zero ring. -/
theorem finrank_piLocalizedModule [Nontrivial B] [Nontrivial (PiLocalization O π B)]
    [Module.Free B N] :
    Module.finrank (PiLocalization O π B) (piLocalizedModule O π B N)
      = Module.finrank B N :=
  Module.finrank_baseChange

/-- The canonical `B`-linear map `N → N[1/π]`. -/
def toPiLocalizedModule : N →ₗ[B] piLocalizedModule O π B N :=
  TensorProduct.mk B (PiLocalization O π B) N 1

@[simp] theorem toPiLocalizedModule_apply (x : N) :
    toPiLocalizedModule O π B N x = (1 : PiLocalization O π B) ⊗ₜ[B] x := rfl

end PiLocalizedModules

/-! ## 3. The two source identifications, as constructed isomorphisms

`M[1/π]` is computed from `M₀` in two steps, and the source's implicit
identification `M[1/π] = R[1/π] ⊗_{R₀[1/π]} M₀[1/π]` — which is what makes
"`H′` is the pull back of `H′₀`" meaningful — is a theorem-level isomorphism
here, not a hypothesis.
-/

section Comparison

variable (O : Type u) [CommRing O] (π : O)
variable (R₀ : Type u₀) [CommRing R₀] [Algebra O R₀]
variable (R : Type uR) [CommRing R] [Algebra O R] [Algebra R₀ R] [IsScalarTower O R₀ R]
variable (M₀ : Type uM) [AddCommGroup M₀] [Module R₀ M₀]

/-- **`M[1/π] ≃ R[1/π] ⊗_{R₀} M₀`.**  The `π`-localization of
`M = R ⊗[R₀] M₀` is the base change of `M₀` along `R₀ → R[1/π]`; this is the
first half of the source's identification of `M[1/π]` with an object coming from
`M₀`. -/
noncomputable def piLocalizedExtendedModuleEquiv :
    piLocalizedModule O π R (extendedModule R₀ R M₀)
      ≃ₗ[RPiLocalization O π R] RPiLocalization O π R ⊗[R₀] M₀ :=
  AlgebraTensorModule.cancelBaseChange R₀ R _ _ M₀

omit [Algebra O R₀] [IsScalarTower O R₀ R] in
@[simp] theorem piLocalizedExtendedModuleEquiv_tmul (a : RPiLocalization O π R) (r : R)
    (m : M₀) :
    piLocalizedExtendedModuleEquiv O π R₀ R M₀ (a ⊗ₜ[R] (r ⊗ₜ[R₀] m))
      = (a * algebraMap R (RPiLocalization O π R) r) ⊗ₜ[R₀] m := by
  simp [piLocalizedExtendedModuleEquiv, Algebra.smul_def, mul_comm]

/-- **`R[1/π] ⊗_{R₀[1/π]} M₀[1/π] ≃ R[1/π] ⊗_{R₀} M₀`.**  The second half of the
identification: base changing the `π`-localized `M₀[1/π]` along the constructed
map `R₀[1/π] → R[1/π]` gives the same thing.  The `R₀[1/π]`-algebra structure on
`R[1/π]` used here is the *constructed* one of `PiLocalizationBase`, so nothing
is caller-supplied. -/
noncomputable def baseChangePiLocalizedModuleEquiv :
    RPiLocalization O π R ⊗[R0PiLocalization O π R₀] piLocalizedModule O π R₀ M₀
      ≃ₗ[RPiLocalization O π R] RPiLocalization O π R ⊗[R₀] M₀ :=
  AlgebraTensorModule.cancelBaseChange R₀ (R0PiLocalization O π R₀) _ _ M₀

/-- **The source identification `M[1/π] ≃ R[1/π] ⊗_{R₀[1/π]} M₀[1/π]`**, obtained
by composing the two constructed comparison isomorphisms.  This is the precise
module-theoretic content of Vasiu's "`H′` is the pull back of a reductive
subgroup `H′₀` of `GL(M₀)_{R₀[1/π]}`" at the level of the ambient module: the
ambient of `H′` is the base change of the ambient of `H′₀`. -/
noncomputable def piLocalizedModuleFromR0Equiv :
    piLocalizedModule O π R (extendedModule R₀ R M₀)
      ≃ₗ[RPiLocalization O π R]
        RPiLocalization O π R ⊗[R0PiLocalization O π R₀] piLocalizedModule O π R₀ M₀ :=
  (piLocalizedExtendedModuleEquiv O π R₀ R M₀).trans
    (baseChangePiLocalizedModuleEquiv O π R₀ R M₀).symm

end Comparison

/-! ## 4. Component and overlap modules

Vasiu §4.3.6(3) uses `M ⊗_R R/I_i` (the ambient of `H′_i` is `GL(M ⊗ R/I_i)`)
and `M ⊗_R R₁₂` with `R₁₂ = R/(I₁+I₂)`.  The quotient bases come from
`AE3QuotientBase.lean`.
-/

section Components

open QuotientBaseGeometry

variable {R : Type uR} [CommRing R]
variable {Index : Type v} (I : Index → Ideal R)
variable (M : Type uM) [AddCommGroup M] [Module R M]

/-- **`M ⊗_R R/I_i` of Vasiu §4.3.6(3)**: the component module over the
component base `R/I_i`. -/
abbrev componentModule (i : Index) : Type _ := componentBase I i ⊗[R] M

/-- **`M ⊗_R R/(I_i+I_j)` of Vasiu §4.3.6(3)** (for `i, j = 1, 2`, the module
`M ⊗_R R₁₂` over the overlap base `R₁₂ = R/(I₁+I₂)`). -/
abbrev overlapModule (i j : Index) : Type _ := overlapBase I i j ⊗[R] M

/-- Freeness of the component module is derived from freeness of `M`. -/
theorem free_componentModule [Module.Free R M] (i : Index) :
    Module.Free (componentBase I i) (componentModule I M i) := inferInstance

/-- Finiteness of the component module is derived from finiteness of `M`. -/
theorem finite_componentModule [Module.Finite R M] (i : Index) :
    Module.Finite (componentBase I i) (componentModule I M i) := inferInstance

/-- Freeness of the overlap module is derived from freeness of `M`. -/
theorem free_overlapModule [Module.Free R M] (i j : Index) :
    Module.Free (overlapBase I i j) (overlapModule I M i j) := inferInstance

/-- Finiteness of the overlap module is derived from finiteness of `M`. -/
theorem finite_overlapModule [Module.Finite R M] (i j : Index) :
    Module.Finite (overlapBase I i j) (overlapModule I M i j) := inferInstance

end Components

section ComponentComparison

open QuotientBaseGeometry

variable {R₀ : Type u₀} [CommRing R₀] {R : Type uR} [CommRing R] [Algebra R₀ R]
variable {Index : Type v} (I : Index → Ideal R)
variable (M₀ : Type uM) [AddCommGroup M₀] [Module R₀ M₀]

/-- **`(M₀ ⊗_{R₀} R) ⊗_R R/I_i ≃ M₀ ⊗_{R₀} R/I_i`**: the component module of the
source's `M` is again a base change of `M₀`, so the whole component tower of
§4.3.6(3) descends to `R₀`.  A constructed isomorphism, not a hypothesis. -/
noncomputable def componentModuleEquiv (i : Index) :
    componentModule I (extendedModule R₀ R M₀) i
      ≃ₗ[componentBase I i] componentBase I i ⊗[R₀] M₀ :=
  AlgebraTensorModule.cancelBaseChange R₀ R _ _ M₀

/-- The overlap analogue of `componentModuleEquiv`. -/
noncomputable def overlapModuleEquiv (i j : Index) :
    overlapModule I (extendedModule R₀ R M₀) i j
      ≃ₗ[overlapBase I i j] overlapBase I i j ⊗[R₀] M₀ :=
  AlgebraTensorModule.cancelBaseChange R₀ R _ _ M₀

end ComponentComparison

/-! ## 5. The projector `Π` and its transport

Vasiu §4.3.6(3): "we also assume the existence of a projector `Π` of `End(M)`
having the properties: — its image `Lie` is such that `Lie[1/π] = Lie(H′)`; — as
a projector of `End(M[1/π])` it is fixed by `H′`.  So we have a direct sum
decomposition `End(M) = Lie ⊕ Ker(Π)`".

The projector is an idempotent `R`-linear endomorphism of `End(M)`; its image is
the source's `Lie`.  The direct sum decomposition is **proved** here, and
idempotence is proved to be stable under every base change used in the source.
The two properties involving `H′` (`Lie[1/π] = Lie(H′)` and `H′`-invariance)
are group-theoretic and are *not* asserted anywhere in this module: they need a
`GL` affine-group constructor, which is an open Target-O gap.
-/

section Projector

variable {R : Type uR} [CommRing R] {M : Type uM} [AddCommGroup M] [Module R M]

/-- **The source's `Lie`**: the image of the projector `Π` of `End(M)`
(Vasiu §4.3.6(3)). -/
def projectorImage (Pi : Module.End R (Module.End R M)) : Submodule R (Module.End R M) :=
  LinearMap.range Pi

/-- **The direct sum decomposition `End(M) = Lie ⊕ Ker(Π)`** of Vasiu §4.3.6(3),
*proved* from idempotence of the projector rather than assumed. -/
theorem endDecomposition {Pi : Module.End R (Module.End R M)} (h : IsIdempotentElem Pi) :
    IsCompl (projectorImage Pi) (LinearMap.ker Pi) :=
  LinearMap.IsIdempotentElem.isCompl h

/-- A projector restricts to the identity on its image `Lie`: for `x ∈ Lie` we
have `Π x = x`. -/
theorem projector_apply_of_mem_image {Pi : Module.End R (Module.End R M)}
    (h : IsIdempotentElem Pi) {x : Module.End R M} (hx : x ∈ projectorImage Pi) :
    Pi x = x := by
  obtain ⟨y, rfl⟩ := hx
  exact congrArg (fun f : Module.End R (Module.End R M) => f y) h

end Projector

section ProjectorTransport

variable {R : Type uR} [CommRing R] (A : Type*) [CommRing A] [Algebra R A]
variable {N : Type*} [AddCommGroup N] [Module R N]

/-- **Projector transport.**  Idempotence of a projector is preserved by base
change along any `R`-algebra `A`.  Applied with `A = R[1/π]` this is the
source's passage from "`Π` is a projector of `End(M)`" to "`Π` viewed as a
projector of `End(M[1/π])`"; applied with `A = R/I_i` or `A = R/(I_i+I_j)` it is
the corresponding statement over a component or an overlap.  The transported
projector is a construction (`LinearMap.baseChange`), so no separate projector
datum is introduced at any stage. -/
theorem isIdempotentElem_baseChange {Pi : N →ₗ[R] N} (h : IsIdempotentElem Pi) :
    IsIdempotentElem (LinearMap.baseChange A Pi) := by
  have : LinearMap.baseChange A Pi ∘ₗ LinearMap.baseChange A Pi
      = LinearMap.baseChange A Pi := by
    rw [← LinearMap.baseChange_comp]
    exact congrArg (LinearMap.baseChange A) h
  exact this

/-- The direct sum decomposition survives every base change of the source: over
`A` (in particular over `R[1/π]`, over `R/I_i` and over `R/(I_i+I_j)`) the base
changed projector still splits `A ⊗ End(M)` into its image and its kernel. -/
theorem endDecomposition_baseChange {Pi : N →ₗ[R] N} (h : IsIdempotentElem Pi) :
    IsCompl (LinearMap.range (LinearMap.baseChange A Pi))
      (LinearMap.ker (LinearMap.baseChange A Pi)) :=
  LinearMap.IsIdempotentElem.isCompl (isIdempotentElem_baseChange A h)

/-- Base change of a projector is compatible with the canonical map `N → A ⊗ N`:
the transported projector really extends the original one. -/
theorem baseChange_apply_tmul (Pi : N →ₗ[R] N) (a : A) (x : N) :
    LinearMap.baseChange A Pi (a ⊗ₜ[R] x) = a ⊗ₜ[R] Pi x := by
  simp

end ProjectorTransport

end ModuleBase

end VasiuICM
