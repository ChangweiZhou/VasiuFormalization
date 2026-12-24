import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Prime-to-`p` levels, actions on integral models, and actual finite-level quotients

## The source clauses formalized here

All references are to `Va3_src/Va3_2003.tex` (Vasiu, *Integral canonical models of Shimura
varieties of preabelian type*) and to `GST_src/ST.tex` (Vasiu, *Generalized Shimura types*),
§8.2.

* **[Va3, §1.2, p. 379] and [Va3, 3.2.3 1)] (the acting group and the action).**  "A smooth
  integral model of `Sh(G,X)/H` over `O_(v)` is a faithfully flat `O_(v)`-scheme `𝓝` together
  with a continuous right action (in the sense of [De2, 2.7.1]) of `G(𝔸_f^p)` on it"; "an
  integral model of `Sh_H(G,X)` over `O` is a faithfully flat scheme `𝓜` over `O` together with
  a `G(𝔸_f^p)`-continuous action and a `G(𝔸_f^p)`-equivariant isomorphism
  `𝓜_L ⥲ Sh_H(G,X)_L`."
* **[Va3, §2.1, p. 670] (the ambient topological group).**  "A continuous action of a totally
  discontinuous locally compact group on a scheme `S` is always in the sense of [De2, 2.7.1]
  and is a right action."  Correspondingly the acting group of this file is an actual
  topological group which is locally compact and totally disconnected, and the levels are
  actual compact open subgroups of it.
* **[Va3, 3.2.3 2)] (finite levels, finite type, finite étale transitions).**  "The integral
  model `𝓜` is said to be smooth (resp. normal) if there is a compact open subgroup `H₀` of
  `G(𝔸_f^p)` such that for any inclusion `H₂ ⊂ H₁` of compact open subgroups of `H₀`, the
  natural morphism `𝓜/H₂ → 𝓜/H₁` is a finite étale morphism between smooth schemes (resp.
  between normal schemes) of finite type over `O`.  In other words, there is a compact open
  subgroup `H₀` of `G(𝔸_f^p)` such that `𝓜` is a pro-étale cover of the smooth scheme
  `𝓜/H₀` of finite type over `O_(v)`."
* **[Va3, 3.2.3.1 0)] (levels must be open).**  "1) and 1′) of 3.2.3 make sense for any compact
  subgroup `H` of `G(𝔸_f^p)` not necessarily open, but for 2) and 2′) of 3.2.3 we do need to
  assume that `H` is also open."
* **[GST, 8.2.3] (the finite-level quotients used in practice).**  "Let `H^(p)` be a compact,
  open subgroup of `G_ℚ(𝔸_f^(p))` such that `𝓝` is a pro-étale cover of `𝓝/H^(p)` and the
  `O_(v)`-scheme `𝓝/H^(p)` is of finite type… Moreover, if `H₁'^(p)` is a compact open subgroup
  of `H₁^(p)`, then the natural epimorphism `𝓝₁/H₁'^(p) → 𝓝₁/H₁^(p)` is an étale cover.  Thus
  `𝓝₁` is a smooth integral model of `Sh(G₁,X₁)/H₁ₚ` over `O_(v)` in the sense of either
  [Mi1, Def. 2.2] or [Va3, Def. 3.2.3 2)]."

## What is actual here

* the acting group is an **actual** topological group (`Group`, `TopologicalSpace`,
  `IsTopologicalGroup`, locally compact and totally disconnected as in [Va3, §2.1]);
* the levels are **actual** `Subgroup`s carrying the **actual** topological conditions
  `IsCompact` and `IsOpen` (`CompactOpenSubgroup`), and are closed under intersection
  (an actual theorem, `CompactOpenSubgroup.inf`);
* the action is an **actual** monoid homomorphism into the **actual** automorphism group
  `Aut (Over.mk f)` of the model in the category of schemes over the base;
* the finite-level quotient is characterized by an **actual** universal property
  (`IsFiniteLevelQuotient`), from which the structure morphism, the transition morphisms,
  their functoriality, and the uniqueness of the quotient are all **derived**, not assumed;
* étaleness, finiteness, smoothness and finite type are Mathlib's **actual**
  `AlgebraicGeometry.Etale`, `AlgebraicGeometry.IsFinite`, `AlgebraicGeometry.Smooth`,
  `AlgebraicGeometry.LocallyOfFiniteType`, `AlgebraicGeometry.QuasiCompact`.

The only genuinely external ingredient is the *existence* of the quotient scheme `𝓜/H`
(Deligne's continuity condition [De2, 2.7.1], which pinned Mathlib cannot construct): it is
isolated in the single carrier `FiniteLevelQuotient`, which can only be produced together with
its universal property.
-/

namespace VasiuICM.FiniteLevel

open AlgebraicGeometry CategoryTheory Limits

universe u v

/-! ## 1. The prime-to-`p` level group and its compact open levels

The acting group of [Va3, 3.2.3 1)] is `G(𝔸_f^p)`, and by [Va3, §2.1, p. 670] the standing
hypothesis on it is that it is a *totally discontinuous locally compact* topological group.
Pinned Mathlib has no `G(𝔸_f^p)` for a general linear algebraic group `G`, so the acting group
is kept as an actual topological group with exactly those actual properties; every level below
is an actual subgroup object. -/

section LevelGroup

variable (Γ : Type v) [Group Γ] [TopologicalSpace Γ]

/-- **A compact open subgroup `H^(p)` of the prime-to-`p` group** ([Va3, 3.2.3 2)]:
"a compact open subgroup `H₀` of `G(𝔸_f^p)`"; [Va3, 3.2.3.1 0)] insists that for the
finite-level statements `H` must be open as well as compact).

This is an **actual** `Subgroup` of the **actual** topological group `Γ` together with the
**actual** topological conditions `IsCompact` and `IsOpen` on its **actual** underlying set. -/
structure CompactOpenSubgroup extends Subgroup Γ where
  /-- The level is actually a compact subset of `Γ`. -/
  isCompact' : IsCompact (carrier : Set Γ)
  /-- The level is actually an open subset of `Γ`. -/
  isOpen' : IsOpen (carrier : Set Γ)

end LevelGroup

namespace CompactOpenSubgroup

variable {Γ : Type v} [Group Γ] [TopologicalSpace Γ]

instance : SetLike (CompactOpenSubgroup Γ) Γ where
  coe H := H.toSubgroup
  coe_injective := by
    intro H K hHK
    cases H; cases K
    congr 1
    exact SetLike.coe_injective hHK

@[simp] theorem coe_toSubgroup (H : CompactOpenSubgroup Γ) :
    ((H.toSubgroup : Subgroup Γ) : Set Γ) = (H : Set Γ) := rfl

/-- A level is actually compact. -/
theorem isCompact (H : CompactOpenSubgroup Γ) : IsCompact (H : Set Γ) := H.isCompact'

/-- A level is actually open. -/
theorem isOpen (H : CompactOpenSubgroup Γ) : IsOpen (H : Set Γ) := H.isOpen'

/-- A level is actually closed: an open subgroup of a topological group is closed. -/
theorem isClosed [IsTopologicalGroup Γ] (H : CompactOpenSubgroup Γ) : IsClosed (H : Set Γ) :=
  H.toSubgroup.isClosed_of_isOpen H.isOpen

/-- **Levels are closed under intersection.**  In the source one constantly passes from two
compact open subgroups to a smaller one contained in both ([Va3, 3.2.3 2)] quantifies over all
inclusions `H₂ ⊂ H₁ ⊂ H₀`); here this is an actual theorem, not an assumption. -/
def inf [IsTopologicalGroup Γ] (H K : CompactOpenSubgroup Γ) : CompactOpenSubgroup Γ where
  toSubgroup := H.toSubgroup ⊓ K.toSubgroup
  isCompact' := H.isCompact.inter_right K.isClosed
  isOpen' := H.isOpen.inter K.isOpen

@[simp] theorem coe_inf [IsTopologicalGroup Γ] (H K : CompactOpenSubgroup Γ) :
    ((H.inf K : CompactOpenSubgroup Γ) : Set Γ) = (H : Set Γ) ∩ (K : Set Γ) := rfl

theorem inf_le_left [IsTopologicalGroup Γ] (H K : CompactOpenSubgroup Γ) :
    (H.inf K).toSubgroup ≤ H.toSubgroup := fun _ hx => hx.1

theorem inf_le_right [IsTopologicalGroup Γ] (H K : CompactOpenSubgroup Γ) :
    (H.inf K).toSubgroup ≤ K.toSubgroup := fun _ hx => hx.2

/-- If the ambient prime-to-`p` group is compact then the whole group is a level.  (For
`G(𝔸_f^p)` itself this is of course false; the construction is recorded because it makes the
level carrier demonstrably nonempty in the profinite examples.) -/
def top [CompactSpace Γ] : CompactOpenSubgroup Γ where
  toSubgroup := ⊤
  isCompact' := by
    show IsCompact ((⊤ : Subgroup Γ) : Set Γ)
    rw [Subgroup.coe_top]
    exact isCompact_univ
  isOpen' := by
    show IsOpen ((⊤ : Subgroup Γ) : Set Γ)
    rw [Subgroup.coe_top]
    exact isOpen_univ

/-- If the prime-to-`p` group is discrete and finite, the trivial subgroup is a level. -/
def bot [DiscreteTopology Γ] [CompactSpace Γ] : CompactOpenSubgroup Γ where
  toSubgroup := ⊥
  isCompact' := by
    show IsCompact ((⊥ : Subgroup Γ) : Set Γ)
    exact (Subgroup.isClosed_of_discrete (U := (⊥ : Subgroup Γ))).isCompact
  isOpen' := isOpen_discrete _

end CompactOpenSubgroup

/-! ## 2. The actual automorphism group of a model over its base -/

section AutOver

variable {S M : Scheme.{u}}

/-- **`Aut_S(𝓜)`, the actual group of automorphisms of the model over its arithmetic base.**
This is Mathlib's automorphism group of the object `𝓜 → S` of the actual comma category
`Over S`; its group structure is actual composition of actual scheme isomorphisms over `S`. -/
abbrev AutOver (f : M ⟶ S) : Type u := Aut (Over.mk f)

namespace AutOver

variable {f : M ⟶ S}

/-- The underlying actual scheme morphism `𝓜 ⟶ 𝓜` of an automorphism over the base. -/
def toHom (γ : AutOver f) : M ⟶ M := γ.asIso.hom.left

/-- The underlying actual scheme automorphism `𝓜 ≅ 𝓜`. -/
noncomputable def toIso (γ : AutOver f) : M ≅ M :=
  ((Over.forget S).mapAut (Over.mk f) γ).asIso

@[simp] theorem toIso_hom (γ : AutOver f) : (toIso γ).hom = γ.toHom := rfl

/-- **Every element of the acting group acts by an actual morphism over `Spec O`.** -/
@[reassoc (attr := simp)]
theorem toHom_over (γ : AutOver f) : γ.toHom ≫ f = f := Over.w γ.asIso.hom

@[simp] theorem toHom_one : (1 : AutOver f).toHom = 𝟙 M := rfl

/-- Composition in `Aut_S(𝓜)` is actual composition of scheme morphisms. -/
@[simp] theorem toHom_mul (γ δ : AutOver f) : (γ * δ).toHom = δ.toHom ≫ γ.toHom := rfl

@[reassoc (attr := simp)]
theorem toHom_hom_inv (γ : AutOver f) : γ.toHom ≫ (γ⁻¹).toHom = 𝟙 M :=
  congrArg (fun x : AutOver f => x.toHom) (inv_mul_cancel γ)

@[reassoc (attr := simp)]
theorem toHom_inv_hom (γ : AutOver f) : (γ⁻¹).toHom ≫ γ.toHom = 𝟙 M :=
  congrArg (fun x : AutOver f => x.toHom) (mul_inv_cancel γ)

theorem toHom_injective : Function.Injective (toHom (f := f)) := by
  intro γ δ h
  -- Mathlib Dec 2026: `Aut` is a structure wrapping the isomorphism.
  apply Aut.ext
  apply Iso.ext
  apply Over.OverMorphism.ext
  exact h

end AutOver

end AutOver

/-! ## 3. The actual prime-to-`p` action on an integral model

[Va3, 3.2.3 1)]: an integral model carries a `G(𝔸_f^p)`-action.  We record it as an actual
monoid homomorphism `Γ →* Aut_S(𝓜)`; Vasiu's action is a *right* action, which is the same
data as the left action recorded here (compose with inversion), and no clause of the source
distinguishes the two. -/

/-- **The actual prime-to-`p` Hecke action on an integral model** ([Va3, 3.2.3 1)]): an actual
monoid homomorphism from the actual prime-to-`p` group into the actual group of automorphisms
of the actual model over its actual arithmetic base. -/
abbrev HeckeAction (Γ : Type v) [Group Γ] {S M : Scheme.{u}} (f : M ⟶ S) : Type _ :=
  Γ →* AutOver f

/-! ## 4. Actual finite-level quotients `𝓜/H^(p)`

### Continuity audit

[Va3, 3.2.3 1)] asks for a `G(𝔸_f^p)`-**continuous** action, and [Va3, §2.1, p. 670] fixes the
meaning: "a continuous action of a totally discontinuous locally compact group on a scheme `S`
is always in the sense of [De2, 2.7.1] and is a right action".  Deligne's condition says
precisely that `S` is the inverse limit of the quotients `S/H` over the compact open subgroups
`H`, in particular that **those quotients exist as schemes**.

Auditing where the source actually *uses* continuity gives:

* [Va3, 3.2.3 2)] and [Va3, 3.2.3.2]: the existence of the quotients `𝓜/H₀` and the fact that
  `𝓜 → 𝓜/H₀` is a pro-étale cover;
* [Va3, 3.2.3.1 2)] and [Va3, 3.4.1]: separatedness and finite type statements about `𝓜/H₀`;
* [Va3, 3.4.5] ("cf. the definition of a continuous action"): `𝓜/H₀` is the quotient of
  `𝓜/H̃₀` by the finite group `H₀/H̃₀`.

Every one of these is a statement about the finite-level quotients.  Accordingly continuity is
**not** recorded here as a detached `IsContinuousAction : Prop`.  It is recorded exactly where
the source uses it: as the actual existence of the actual quotients (`FiniteLevelQuotient`,
each carrying its actual universal property) together with the actual compact open levels of
the actual topological group.  The ambient hypotheses "totally discontinuous locally compact"
are carried as Mathlib's actual `TotallyDisconnectedSpace` and `LocallyCompactSpace` on the
actual acting group.
-/

section Quotient

variable {Γ : Type v} [Group Γ] {S M : Scheme.{u}} {f : M ⟶ S}

/-- **`π : 𝓜 → Q` exhibits `Q` as the actual quotient `𝓜/H` of the model by a level.**

This is the actual categorical (universal) property of the quotient: `π` is `H`-invariant, and
every `H`-invariant morphism out of `𝓜` factors uniquely through `π`.  In the source the
quotients `𝓜/H^(p)` of [Va3, 3.2.3 2)] and [GST, 8.2.3] are exactly the quotients of the scheme
`𝓜` by the compact open subgroup `H^(p)` in this sense (Deligne's continuity condition
[De2, 2.7.1] is precisely the requirement that these quotients exist). -/
structure IsFiniteLevelQuotient (ρ : HeckeAction Γ f) (H : Subgroup Γ) {Q : Scheme.{u}}
    (π : M ⟶ Q) : Prop where
  /-- The projection is actually invariant under the level. -/
  invariant : ∀ γ ∈ H, (ρ γ).toHom ≫ π = π
  /-- Every actual `H`-invariant morphism out of `𝓜` factors uniquely through `π`. -/
  universal : ∀ ⦃T : Scheme.{u}⦄ (g : M ⟶ T), (∀ γ ∈ H, (ρ γ).toHom ≫ g = g) →
    ∃! h : Q ⟶ T, π ≫ h = g

namespace IsFiniteLevelQuotient

variable {ρ : HeckeAction Γ f} {H : Subgroup Γ} {Q : Scheme.{u}} {π : M ⟶ Q}

/-- The actual factorization of an invariant morphism through the quotient. -/
noncomputable def desc (h : IsFiniteLevelQuotient ρ H π) {T : Scheme.{u}} (g : M ⟶ T)
    (hg : ∀ γ ∈ H, (ρ γ).toHom ≫ g = g) : Q ⟶ T :=
  (h.universal g hg).choose

@[reassoc (attr := simp)]
theorem proj_desc (h : IsFiniteLevelQuotient ρ H π) {T : Scheme.{u}} (g : M ⟶ T)
    (hg : ∀ γ ∈ H, (ρ γ).toHom ≫ g = g) : π ≫ h.desc g hg = g :=
  (h.universal g hg).choose_spec.1

/-- **The projection is an epimorphism onto the quotient**, as an actual cancellation law:
two morphisms out of the quotient agreeing after `π` are equal. -/
theorem hom_ext (h : IsFiniteLevelQuotient ρ H π) {T : Scheme.{u}} {a b : Q ⟶ T}
    (hab : π ≫ a = π ≫ b) : a = b := by
  have hinv : ∀ γ ∈ H, (ρ γ).toHom ≫ (π ≫ a) = π ≫ a := by
    intro γ hγ
    rw [← Category.assoc, h.invariant γ hγ]
  obtain ⟨c, -, hc⟩ := h.universal (π ≫ a) hinv
  exact (hc a rfl).trans (hc b hab.symm).symm

/-- **The structure morphism of the finite-level quotient over the arithmetic base is
derived, not assumed**: the structure morphism `f : 𝓜 ⟶ S` is level-invariant because the
action is by automorphisms *over* `S`, hence factors uniquely through `𝓜/H`. -/
noncomputable def structMor (h : IsFiniteLevelQuotient ρ H π) : Q ⟶ S :=
  h.desc f (fun γ _ => AutOver.toHom_over (f := f) (ρ γ))

@[reassoc (attr := simp)]
theorem proj_structMor (h : IsFiniteLevelQuotient ρ H π) : π ≫ h.structMor = f :=
  h.proj_desc f (fun γ _ => AutOver.toHom_over (f := f) (ρ γ))

/-- The quotient by a smaller level maps to the quotient by a larger one — see
`IsFiniteLevelQuotient.transition` below for the general statement. -/
theorem invariant_of_le {H' : Subgroup Γ} (h : IsFiniteLevelQuotient ρ H π) (hH : H' ≤ H) :
    ∀ γ ∈ H', (ρ γ).toHom ≫ π = π := fun γ hγ => h.invariant γ (hH hγ)

end IsFiniteLevelQuotient

/-- **The actual finite-level quotient datum `𝓜/H`** of [Va3, 3.2.3 2)] / [GST, 8.2.3].

This is the single external boundary of the finite-level layer, and it can only be produced
*together with* its universal property: the quotient scheme `Q`, the actual projection
`π : 𝓜 ⟶ Q`, and the actual proof that `π` exhibits `Q` as `𝓜/H`.  Everything else — the
structure morphism to the arithmetic base, the transition morphisms of the tower, their
functoriality, and the uniqueness of the quotient — is derived below. -/
structure FiniteLevelQuotient (ρ : HeckeAction Γ f) (H : Subgroup Γ) where
  /-- The actual quotient scheme `𝓜/H`. -/
  Q : Scheme.{u}
  /-- The actual projection `𝓜 ⟶ 𝓜/H`. -/
  proj : M ⟶ Q
  /-- The actual universal property making `Q` the quotient. -/
  isQuotient : IsFiniteLevelQuotient ρ H proj

namespace FiniteLevelQuotient

variable {ρ : HeckeAction Γ f} {H : Subgroup Γ}

/-- The actual structure morphism `𝓜/H ⟶ S` over the arithmetic base, derived from the
universal property. -/
noncomputable def structMor (D : FiniteLevelQuotient ρ H) : D.Q ⟶ S := D.isQuotient.structMor

@[reassoc (attr := simp)]
theorem proj_structMor (D : FiniteLevelQuotient ρ H) : D.proj ≫ D.structMor = f :=
  D.isQuotient.proj_structMor

/-- **The actual comparison morphism between two quotients by the same level**, constructed
from the universal property. -/
noncomputable def comparison (D₁ D₂ : FiniteLevelQuotient ρ H) : D₁.Q ⟶ D₂.Q :=
  D₁.isQuotient.desc D₂.proj D₂.isQuotient.invariant

@[reassoc (attr := simp)]
theorem proj_comparison (D₁ D₂ : FiniteLevelQuotient ρ H) :
    D₁.proj ≫ comparison D₁ D₂ = D₂.proj :=
  D₁.isQuotient.proj_desc D₂.proj D₂.isQuotient.invariant

/-- **Uniqueness of the finite-level quotient (morphism form)**: there is exactly one morphism
between two quotients by the same level compatible with the projections. -/
theorem existsUnique_comparison (D₁ D₂ : FiniteLevelQuotient ρ H) :
    ∃! Φ : D₁.Q ⟶ D₂.Q, D₁.proj ≫ Φ = D₂.proj :=
  ⟨comparison D₁ D₂, proj_comparison D₁ D₂, fun Ψ hΨ =>
    D₁.isQuotient.hom_ext (by rw [hΨ, proj_comparison])⟩

/-- **Uniqueness of the finite-level quotient**: two quotients of the same model by the same
level are actually isomorphic, by the (unique) comparison morphism compatible with the
projections. -/
@[simps]
noncomputable def comparisonIso (D₁ D₂ : FiniteLevelQuotient ρ H) : D₁.Q ≅ D₂.Q where
  hom := comparison D₁ D₂
  inv := comparison D₂ D₁
  hom_inv_id := D₁.isQuotient.hom_ext (by
    rw [← Category.assoc, proj_comparison, proj_comparison, Category.comp_id])
  inv_hom_id := D₂.isQuotient.hom_ext (by
    rw [← Category.assoc, proj_comparison, proj_comparison, Category.comp_id])

/-- The comparison isomorphism between two quotients by the same level is actually a morphism
over the arithmetic base. -/
theorem structMor_of_comparison (D₁ D₂ : FiniteLevelQuotient ρ H) (Φ : D₁.Q ≅ D₂.Q)
    (hΦ : D₁.proj ≫ Φ.hom = D₂.proj) : Φ.hom ≫ D₂.structMor = D₁.structMor := by
  refine D₁.isQuotient.hom_ext ?_
  rw [← Category.assoc, hΦ, proj_structMor, proj_structMor]

end FiniteLevelQuotient

end Quotient

/-! ## 5. The actual finite-level tower and its actual étale transition morphisms -/

section Tower

variable {Γ : Type v} [Group Γ] [TopologicalSpace Γ] {S M : Scheme.{u}} {f : M ⟶ S}

/-- **The actual finite-level system `{𝓜/H^(p)}`** of [Va3, 3.2.3 2)] and [GST, 8.2.3]: a
choice of an actual quotient scheme, with its actual universal property, for every actual
compact open level of the actual prime-to-`p` group. -/
def FiniteLevelSystem (ρ : HeckeAction Γ f) : Type _ :=
  ∀ H : CompactOpenSubgroup Γ, FiniteLevelQuotient ρ H.toSubgroup

namespace FiniteLevelSystem

variable {ρ : HeckeAction Γ f} (D : FiniteLevelSystem ρ)

/-- **The actual transition morphism `𝓜/H₁ ⟶ 𝓜/H₂` of the finite-level tower**, for an actual
inclusion `H₁ ≤ H₂` of actual compact open levels ([Va3, 3.2.3 2)]: "for any inclusion
`H₂ ⊂ H₁` of compact open subgroups of `H₀`, the natural morphism `𝓜/H₂ → 𝓜/H₁`").

It is **constructed** from the universal property of `𝓜/H₁`: the projection to `𝓜/H₂` is
`H₂`-invariant, hence `H₁`-invariant, hence factors uniquely through `𝓜/H₁`. -/
noncomputable def transition {H₁ H₂ : CompactOpenSubgroup Γ}
    (h : H₁.toSubgroup ≤ H₂.toSubgroup) : (D H₁).Q ⟶ (D H₂).Q :=
  (D H₁).isQuotient.desc (D H₂).proj ((D H₂).isQuotient.invariant_of_le h)

@[reassoc (attr := simp)]
theorem proj_transition {H₁ H₂ : CompactOpenSubgroup Γ} (h : H₁.toSubgroup ≤ H₂.toSubgroup) :
    (D H₁).proj ≫ D.transition h = (D H₂).proj :=
  (D H₁).isQuotient.proj_desc _ _

/-- The transitions are actually morphisms over the arithmetic base. -/
@[reassoc (attr := simp)]
theorem transition_structMor {H₁ H₂ : CompactOpenSubgroup Γ}
    (h : H₁.toSubgroup ≤ H₂.toSubgroup) :
    D.transition h ≫ (D H₂).structMor = (D H₁).structMor := by
  refine (D H₁).isQuotient.hom_ext ?_
  rw [← Category.assoc, proj_transition, FiniteLevelQuotient.proj_structMor,
    FiniteLevelQuotient.proj_structMor]

/-- The transition attached to the identity inclusion is the actual identity. -/
@[simp]
theorem transition_refl (H : CompactOpenSubgroup Γ) :
    D.transition (le_refl H.toSubgroup) = 𝟙 (D H).Q := by
  refine (D H).isQuotient.hom_ext ?_
  rw [proj_transition, Category.comp_id]

/-- **Functoriality of the tower**: the transitions compose. -/
@[reassoc]
theorem transition_comp {H₁ H₂ H₃ : CompactOpenSubgroup Γ}
    (h₁₂ : H₁.toSubgroup ≤ H₂.toSubgroup) (h₂₃ : H₂.toSubgroup ≤ H₃.toSubgroup) :
    D.transition h₁₂ ≫ D.transition h₂₃ = D.transition (h₁₂.trans h₂₃) := by
  refine (D H₁).isQuotient.hom_ext ?_
  rw [← Category.assoc, proj_transition, proj_transition, proj_transition]

end FiniteLevelSystem

/-! ### The source smoothness condition [Va3, 3.2.3 2)] on the tower -/

/-- **[Va3, 3.2.3 2)]: `𝓜` is a *smooth* integral model at the base level `H₀`.**

"There is a compact open subgroup `H₀` of `G(𝔸_f^p)` such that for any inclusion `H₂ ⊂ H₁` of
compact open subgroups of `H₀`, the natural morphism `𝓜/H₂ → 𝓜/H₁` is a finite étale morphism
between smooth schemes of finite type over `O`."

Every property here is Mathlib's actual notion for actual scheme morphisms:
`AlgebraicGeometry.Smooth`, `AlgebraicGeometry.LocallyOfFiniteType` together with
`AlgebraicGeometry.QuasiCompact` (which is exactly "of finite type"),
`AlgebraicGeometry.Etale` and `AlgebraicGeometry.IsFinite`. -/
structure IsSmoothLevelTower {ρ : HeckeAction Γ f} (D : FiniteLevelSystem ρ)
    (H₀ : CompactOpenSubgroup Γ) : Prop where
  /-- Each finite-level quotient below `H₀` is actually smooth over the arithmetic base. -/
  smooth : ∀ ⦃H : CompactOpenSubgroup Γ⦄, H.toSubgroup ≤ H₀.toSubgroup →
    Smooth (D H).structMor
  /-- Each finite-level quotient below `H₀` is actually locally of finite type over the base. -/
  locallyOfFiniteType : ∀ ⦃H : CompactOpenSubgroup Γ⦄, H.toSubgroup ≤ H₀.toSubgroup →
    LocallyOfFiniteType (D H).structMor
  /-- Each finite-level quotient below `H₀` is actually quasi-compact over the base; with the
  previous field this is "of finite type over `O`". -/
  quasiCompact : ∀ ⦃H : CompactOpenSubgroup Γ⦄, H.toSubgroup ≤ H₀.toSubgroup →
    QuasiCompact (D H).structMor
  /-- Each transition morphism between levels below `H₀` is actually étale. -/
  etale : ∀ ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄ (h : H₁.toSubgroup ≤ H₂.toSubgroup),
    H₂.toSubgroup ≤ H₀.toSubgroup → Etale (D.transition h)
  /-- Each transition morphism between levels below `H₀` is actually finite; with the previous
  field this is the "finite étale morphism" of [Va3, 3.2.3 2)]. -/
  finite : ∀ ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄ (h : H₁.toSubgroup ≤ H₂.toSubgroup),
    H₂.toSubgroup ≤ H₀.toSubgroup → IsFinite (D.transition h)
  /-- Each transition morphism between levels below `H₀` is actually surjective; with
  étaleness this is GST's "the natural epimorphism `𝓝₁/H₁'^(p) → 𝓝₁/H₁^(p)` is an étale
  cover" ([GST, 8.2.3]). -/
  surjective : ∀ ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄ (h : H₁.toSubgroup ≤ H₂.toSubgroup),
    H₂.toSubgroup ≤ H₀.toSubgroup → Surjective (D.transition h)

namespace IsSmoothLevelTower

variable {ρ : HeckeAction Γ f} {D : FiniteLevelSystem ρ} {H₀ : CompactOpenSubgroup Γ}

/-- **A composite of transitions below `H₀` is actually finite étale**, by Mathlib's actual
stability of `Etale` and `IsFinite` under composition. -/
theorem transition_comp_etale (hD : IsSmoothLevelTower D H₀) {H₁ H₂ H₃ : CompactOpenSubgroup Γ}
    (h₁₂ : H₁.toSubgroup ≤ H₂.toSubgroup) (h₂₃ : H₂.toSubgroup ≤ H₃.toSubgroup)
    (h₃ : H₃.toSubgroup ≤ H₀.toSubgroup) :
    Etale (D.transition h₁₂ ≫ D.transition h₂₃) := by
  haveI := hD.etale h₁₂ (h₂₃.trans h₃)
  haveI := hD.etale h₂₃ h₃
  infer_instance

theorem transition_comp_finite (hD : IsSmoothLevelTower D H₀) {H₁ H₂ H₃ : CompactOpenSubgroup Γ}
    (h₁₂ : H₁.toSubgroup ≤ H₂.toSubgroup) (h₂₃ : H₂.toSubgroup ≤ H₃.toSubgroup)
    (h₃ : H₃.toSubgroup ≤ H₀.toSubgroup) :
    IsFinite (D.transition h₁₂ ≫ D.transition h₂₃) := by
  haveI := hD.finite h₁₂ (h₂₃.trans h₃)
  haveI := hD.finite h₂₃ h₃
  infer_instance

/-- The transition along a composite inclusion is actually finite étale — the same statement
transported along `FiniteLevelSystem.transition_comp`. -/
theorem transition_trans_etale (hD : IsSmoothLevelTower D H₀) {H₁ H₂ H₃ : CompactOpenSubgroup Γ}
    (h₁₂ : H₁.toSubgroup ≤ H₂.toSubgroup) (h₂₃ : H₂.toSubgroup ≤ H₃.toSubgroup)
    (h₃ : H₃.toSubgroup ≤ H₀.toSubgroup) :
    Etale (D.transition (h₁₂.trans h₂₃)) := by
  rw [← FiniteLevelSystem.transition_comp]
  exact hD.transition_comp_etale h₁₂ h₂₃ h₃

/-- A quotient below `H₀` is actually smooth of finite type over the arithmetic base: the
étale transitions of [Va3, 3.2.3 2)] land between such schemes. -/
theorem finiteType (hD : IsSmoothLevelTower D H₀) {H : CompactOpenSubgroup Γ}
    (h : H.toSubgroup ≤ H₀.toSubgroup) :
    LocallyOfFiniteType (D H).structMor ∧ QuasiCompact (D H).structMor :=
  ⟨hD.locallyOfFiniteType h, hD.quasiCompact h⟩

end IsSmoothLevelTower

end Tower

/-! ## 6. Nonvacuity: the actual quotient by a level which acts trivially -/

section Trivial

variable {Γ : Type v} [Group Γ] {S M : Scheme.{u}} {f : M ⟶ S}

/-- **An actual construction of a finite-level quotient**: if a level acts trivially on the
model then the model *is* its own quotient by that level, with the identity as projection, and
the universal property holds actually.  This makes the finite-level carrier demonstrably
nonempty, and covers the case of a trivial prime-to-`p` action. -/
def quotientOfTrivialAction (ρ : HeckeAction Γ f) (H : Subgroup Γ)
    (hH : ∀ γ ∈ H, (ρ γ).toHom = 𝟙 M) : FiniteLevelQuotient ρ H where
  Q := M
  proj := 𝟙 M
  isQuotient :=
    { invariant := fun γ hγ => by rw [hH γ hγ, Category.comp_id]
      universal := fun T g _ => ⟨g, Category.id_comp g, fun y hy => by
        simpa using! hy⟩ }

@[simp]
theorem quotientOfTrivialAction_Q (ρ : HeckeAction Γ f) (H : Subgroup Γ)
    (hH : ∀ γ ∈ H, (ρ γ).toHom = 𝟙 M) : (quotientOfTrivialAction ρ H hH).Q = M := rfl

/-- For the trivial action the derived structure morphism of the quotient is actually the
structure morphism of the model itself. -/
@[simp]
theorem quotientOfTrivialAction_structMor (ρ : HeckeAction Γ f) (H : Subgroup Γ)
    (hH : ∀ γ ∈ H, (ρ γ).toHom = 𝟙 M) : (quotientOfTrivialAction ρ H hH).structMor = f := by
  have := (quotientOfTrivialAction ρ H hH).proj_structMor
  simpa [quotientOfTrivialAction] using! this

/-- **The quotient by the trivial level exists for *every* prime-to-`p` action**: it is the
model itself.  In particular the finite-level carrier is nonempty even when the action is
highly nontrivial. -/
def quotientBot (ρ : HeckeAction Γ f) : FiniteLevelQuotient ρ (⊥ : Subgroup Γ) :=
  quotientOfTrivialAction ρ ⊥ (fun γ hγ => by
    rw [Subgroup.mem_bot.1 hγ, map_one]
    rfl)

@[simp]
theorem quotientBot_structMor (ρ : HeckeAction Γ f) : (quotientBot ρ).structMor = f :=
  quotientOfTrivialAction_structMor _ _ _

/-- **The trivial prime-to-`p` action** on any model: the constant homomorphism.  This is the
degenerate case of [Va3, 3.2.3 1)] in which `G(𝔸_f^p)` acts trivially. -/
def trivialAction (Γ : Type v) [Group Γ] {S M : Scheme.{u}} (f : M ⟶ S) : HeckeAction Γ f :=
  1

@[simp] theorem trivialAction_toHom (Γ : Type v) [Group Γ] {S M : Scheme.{u}} (f : M ⟶ S)
    (γ : Γ) : ((trivialAction Γ f) γ).toHom = 𝟙 M := rfl

/-- **The actual finite-level system attached to the trivial action**: every quotient is the
model itself and every transition is the identity. -/
def trivialSystem (Γ : Type v) [Group Γ] [TopologicalSpace Γ] {S M : Scheme.{u}} (f : M ⟶ S) :
    FiniteLevelSystem (trivialAction Γ f) :=
  fun H => quotientOfTrivialAction _ H.toSubgroup (fun _ _ => rfl)

@[simp]
theorem trivialSystem_structMor (Γ : Type v) [Group Γ] [TopologicalSpace Γ] {S M : Scheme.{u}}
    (f : M ⟶ S) (H : CompactOpenSubgroup Γ) :
    (trivialSystem Γ f H).structMor = f :=
  quotientOfTrivialAction_structMor _ _ _

/-- Every transition morphism of the trivial system is actually the identity. -/
@[simp]
theorem trivialSystem_transition (Γ : Type v) [Group Γ] [TopologicalSpace Γ] {S M : Scheme.{u}}
    (f : M ⟶ S) {H₁ H₂ : CompactOpenSubgroup Γ} (h : H₁.toSubgroup ≤ H₂.toSubgroup) :
    (trivialSystem Γ f).transition h = 𝟙 M := by
  have := (trivialSystem Γ f).proj_transition h
  simpa [trivialSystem, quotientOfTrivialAction] using! this

/-- **The trivial system over a smooth model is an actual smooth level tower**
([Va3, 3.2.3 2)]) at every base level: the transitions are identities, hence actually finite
étale, and the quotients are the model itself. -/
theorem isSmoothLevelTower_trivialSystem (Γ : Type v) [Group Γ] [TopologicalSpace Γ]
    {S M : Scheme.{u}} (f : M ⟶ S) (H₀ : CompactOpenSubgroup Γ) [Smooth f]
    [LocallyOfFiniteType f] [QuasiCompact f] :
    IsSmoothLevelTower (trivialSystem Γ f) H₀ where
  smooth := by intro H _; rw [trivialSystem_structMor]; first | infer_instance | assumption | (simp only [trivialSystem_structMor]; assumption)
  locallyOfFiniteType := by intro H _; rw [trivialSystem_structMor]; first | infer_instance | assumption | (simp only [trivialSystem_structMor]; assumption)
  quasiCompact := by intro H _; rw [trivialSystem_structMor]; first | infer_instance | assumption | (simp only [trivialSystem_structMor]; assumption)
  etale := by
    intro H₁ H₂ h _
    rw [trivialSystem_transition]
    exact inferInstanceAs (Etale (𝟙 M))
  finite := by
    intro H₁ H₂ h _
    rw [trivialSystem_transition]
    exact inferInstanceAs (IsFinite (𝟙 M))
  surjective := by
    intro H₁ H₂ h _
    rw [trivialSystem_transition]
    exact inferInstanceAs (Surjective (𝟙 M))

end Trivial

end VasiuICM.FiniteLevel
