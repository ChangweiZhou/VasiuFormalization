import RequestProject.Crystalline.LinearVectorExtensionClassification
import RequestProject.Crystalline.AbelianVectorExtensionRepresentability

/-!
# The remaining classical theorem in the source-correct linear category (§§12–13)

Informal source references.

* B. Mazur and W. Messing, *Universal extensions and one dimensional
  crystalline cohomology*, LNM 370, Ch. I §1: the classifying functor
  `W ↦ Ext(A, W)` on the category of vector groups and **`O_S`-linear** maps,
  and the universal extension as the object representing it.
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264,
  Ch. I §1 and Ch. IV: the universal extension `0 → V(K) → E(A) → A → 0`.
* Vasiu, `Va3_src/Va3_2003.tex`, §5.2.2: the crystal is the dual of the Lie
  algebra of the universal vector extension of the abelian scheme `A`.

## What this file adds (round M-CRYS 6D, §§12–13)

`RequestProject/Crystalline/LinearVectorExtensionClassification.lean` (§11)
redid the Mazur–Messing categorical reduction in the source-correct category —
objects with an actual `O_S`-module kernel, morphisms whose induced map of
kernels is actually linear — and proved both implications relating
representability of the classifying functor to
`Va3.Dieudonne.Messing.IsUniversalLinearMessingVectorExtension`.

This file closes that round:

1. **§12, hostile tests, linear versions.**  `linear_representing_kernels_iso`
   (a representing kernel is determined up to linear isomorphism),
   `linear_isIso_of_pushout_represents` (pushing a representing extension
   forward along a non-invertible linear map destroys representability — so
   equality of ranks is not enough) and
   `linearExtVecClass_subsingleton_of_empty_representing_kernel`
   (representability by the trivial vector group would collapse every class),
   with the auxiliary `subsingleton_linearVectorGroupHom_of_isEmpty`.
2. **§13, the remaining classical theorem, isolated.**
   `MazurMessingLinearRepresentabilityTheorem` is the exact statement that
   remains to be proved in the source-correct category, and
   `linearMessingUniversalVectorExtensionExists_of_representability` derives
   from it the existence boundary
   `LinearMessingUniversalVectorExtensionExistsStatement`.
3. **The comparison with the group-only boundary.**  The source-facing
   existence statements of rounds M-CRYS 6A/6B are phrased with the group-only
   universal property `IsUniversalMessingVectorExtension`, which quantifies
   over *all* Messing extensions and over *all* homomorphisms of total spaces,
   including those whose induced map of kernels is not `O_S`-linear
   (`RequestProject/Crystalline/VectorGroupFrobeniusTest.lean` shows the
   difference is real).  Linear universality therefore does **not** imply the
   group-only one for free.  The exact extra content is isolated in two
   statements, `MessingVectorExtensionsAreLinear` and
   `KernelMapsOfLinearExtensionsAreLinear`, and
   `isUniversalMessingVectorExtension_of_linear` proves the implication from
   them; nothing in this file assumes either statement.

No dual abelian scheme, no `Pic⁰`, no coherent cohomology and no
`Hom`-into-Witt candidate occurs here.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry VasiuICM
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne
namespace Messing

variable {S : Scheme.{u}} {A : CommGroupSchemeOver S}

/-! ## 12. Hostile tests in the source-correct category -/

/-- **Hostile test (the representing vector group is determined up to linear
isomorphism).**  The linear analogue of
`Va3.Dieudonne.Messing.representing_kernels_iso` (Mazur–Messing I §1): if two
extensions `U` (with kernel `V(O_S^k)`) and `U'` (with kernel `V(O_S^{k'})`)
both represent the classifying functor of the source-correct category, then the
two kernels are isomorphic **as `O_S`-modules**, by mutually inverse linear
maps.

A kernel whose vector group is not *linearly* isomorphic to the right one
therefore cannot represent — a strictly sharper conclusion than the group-only
one, where only an isomorphism of group schemes was obtained. -/
theorem linear_representing_kernels_iso (H : LinearVectorExtensionPushoutRepresentability A)
    {k k' : Type u} [Finite k] [Finite k'] {U : LinearVectorExtensionBy A k}
    {U' : LinearVectorExtensionBy A k'} (hrep : LinearExtVecRepresentation H U)
    (hrep' : LinearExtVecRepresentation H U') :
    ∃ (φ : LinearVectorGroupHom k k' S) (χ : LinearVectorGroupHom k' k S),
      φ.comp χ = LinearVectorGroupHomOver.id _ ∧
        χ.comp φ = LinearVectorGroupHomOver.id _ := by
  obtain ⟨φ, hφ⟩ := (hrep k').2 (linExtClass U')
  obtain ⟨χ, hχ⟩ := (hrep' k).2 (linExtClass U)
  dsimp only at hφ hχ
  refine ⟨φ, χ, ?_, ?_⟩
  · refine (hrep k).1 ?_
    dsimp only
    rw [← linExtVecMap_comp, hφ, hχ, linExtVecMap_id]
  · refine (hrep' k').1 ?_
    dsimp only
    rw [← linExtVecMap_comp, hχ, hφ, linExtVecMap_id]

/-- **Hostile test (an arbitrary extension with the right kernel does not
represent).**  The linear analogue of
`Va3.Dieudonne.Messing.isIso_of_pushout_represents`: if `U` represents the
classifying functor and its pushout along the linear map `ψ` also represents
it, then `ψ` is invertible in the category of vector groups.

In particular, pushing a representing extension forward along a non-invertible
linear endomorphism of its kernel produces an extension with a kernel of the
*same* rank which does **not** represent: the rank of the kernel is not a
sufficient condition. -/
theorem linear_isIso_of_pushout_represents (H : LinearVectorExtensionPushoutRepresentability A)
    {k k' : Type u} [Finite k] [Finite k'] {U : LinearVectorExtensionBy A k}
    (hrep : LinearExtVecRepresentation H U) (ψ : LinearVectorGroupHom k k' S)
    (hrep' : LinearExtVecRepresentation H (H.pushoutObj ψ U)) :
    ∃ χ : LinearVectorGroupHom k' k S,
      ψ.comp χ = LinearVectorGroupHomOver.id _ ∧
        χ.comp ψ = LinearVectorGroupHomOver.id _ := by
  have key : ∀ (m : Type u) [Finite m] (φ : LinearVectorGroupHom k' m S),
      linExtVecMap H φ (linExtClass (H.pushoutObj ψ U))
        = linExtVecMap H (ψ.comp φ) (linExtClass U) := by
    intro m _ φ
    rw [← linExtVecMap_comp]
    rfl
  obtain ⟨χ, hχ⟩ := (hrep' k).2
    (linExtVecMap H (LinearVectorGroupHomOver.id (linVectorGroupOn k S)) (linExtClass U))
  dsimp only at hχ
  rw [key k χ] at hχ
  have hright : ψ.comp χ = LinearVectorGroupHomOver.id _ := (hrep k).1 hχ
  refine ⟨χ, hright, ?_⟩
  refine (hrep' k').1 ?_
  dsimp only
  rw [key k' (χ.comp ψ), key k' (LinearVectorGroupHomOver.id _),
    ← LinearVectorGroupHomOver.comp_assoc, hright, LinearVectorGroupHomOver.id_comp,
    LinearVectorGroupHomOver.comp_id]

/-- A **linear** map out of the trivial vector group `V(O_S^∅)` is unique
(proved): its underlying homomorphism of group schemes is unique
(`Va3.Dieudonne.Messing.subsingleton_vectorGroupHom_of_isEmpty`), and a linear
map is determined by it. -/
theorem subsingleton_linearVectorGroupHom_of_isEmpty {k m : Type u} [IsEmpty k] :
    Subsingleton (LinearVectorGroupHom k m S) := by
  haveI : Subsingleton (VectorGroupHom k m S) := subsingleton_vectorGroupHom_of_isEmpty
  refine ⟨fun f g => LinearVectorGroupHomOver.ext_toHom ?_⟩
  exact congrArg (fun h : VectorGroupHom k m S => h.toHom)
    (Subsingleton.elim (α := VectorGroupHom k m S) f.toGroupSchemeHom g.toGroupSchemeHom)

/-- **Hostile test (representability is not vacuous), linear version.**  If the
representing vector group were the trivial one `V(O_S^∅)`, then all vector
extensions of `A` by all finite free vector groups would fall into a single
isomorphism class.  So representability by a too small kernel is a strong and
generally false statement: the definition of `LinearExtVecRepresentation` has
real content. -/
theorem linearExtVecClass_subsingleton_of_empty_representing_kernel
    (H : LinearVectorExtensionPushoutRepresentability A) {k : Type u} [Finite k] [IsEmpty k]
    {U : LinearVectorExtensionBy A k} (hrep : LinearExtVecRepresentation H U)
    (m : Type u) [Finite m] : Subsingleton (LinearExtVecClass A m) := by
  haveI : Subsingleton (LinearVectorGroupHom k m S) :=
    subsingleton_linearVectorGroupHom_of_isEmpty
  refine ⟨fun c c' => ?_⟩
  obtain ⟨φ, hφ⟩ := (hrep m).2 c
  obtain ⟨ψ, hψ⟩ := (hrep m).2 c'
  dsimp only at hφ hψ
  rw [← hφ, ← hψ, Subsingleton.elim φ ψ]

/-! ## 13. The remaining classical theorem, in the source-correct category -/

/-- **The exact classical theorem of Mazur–Messing that remains to be proved,
in the source-correct category** (round M-CRYS 6D, §13).

It is the linear counterpart of
`Va3.Dieudonne.Messing.MazurMessingRepresentabilityTheorem`: pushouts of vector
extensions along **linear** maps of vector groups exist, and some finite free
vector group `V(O_S^k)` carries an extension `U`, with an actual `O_S`-module
kernel, which represents the classifying functor and is rigid.

Everything else on the route to the universal extension in this category is
proved in `RequestProject/Crystalline/LinearVectorExtensionClassification.lean`
and in this file. -/
def MazurMessingLinearRepresentabilityTheorem (A : CommGroupSchemeOver S) : Prop :=
  ∃ (H : LinearVectorExtensionPushoutRepresentability A) (k : Type u) (_ : Finite k)
    (U : LinearVectorExtensionBy A k),
    LinearExtVecRepresentation H U ∧
      VectorExtensionHomRigidity U.toLinearMessingVectorExtension.toMessingVectorExtension

/-- **The payoff in the source-correct category** (proved): the linear
Mazur–Messing representability theorem, together with the explicitly carried
statement that locally free vector groups over `S` are linearly free, gives the
existence of a universal **linear** Messing vector extension of `A`. -/
theorem linearMessingUniversalVectorExtensionExists_of_representability
    (hfree : LocallyFreeLinearVectorGroupsAreFree S)
    (h : MazurMessingLinearRepresentabilityTheorem A) :
    LinearMessingUniversalVectorExtensionExistsStatement A := by
  obtain ⟨H, k, hk, U, hrep, hR⟩ := h
  haveI := hk
  exact ⟨U.toLinearMessingVectorExtension,
    isUniversalLinear_of_linExtVecRepresentation H hfree hrep hR⟩

/-- **Conversely** (proved): a universal linear Messing vector extension whose
kernel is linearly identified with a finite free vector group, together with
pushouts and the linear short five lemma, yields the representability half of
the linear classical theorem. -/
theorem linearVectorExtensionFunctorRepresentedBy_of_universal
    (H : LinearVectorExtensionPushoutRepresentability A)
    (hfive : LinearExtensionShortFiveLemma A) {k : Type u} [Finite k]
    (U : LinearVectorExtensionBy A k)
    (hU : IsUniversalLinearMessingVectorExtension U.toLinearMessingVectorExtension) :
    LinearVectorExtensionFunctorRepresentedBy H k :=
  linExtVecRepresentation_of_universal_extension H hfive U hU

/-! ## 14. Comparison with the group-only existence boundary

The source-facing existence statements of rounds M-CRYS 6A/6B are phrased with
`Va3.Dieudonne.Messing.IsUniversalMessingVectorExtension`, whose universal
property quantifies over **all** Messing vector extensions of `A` and over all
homomorphisms of total spaces over `A`, with no linearity requirement on the
induced map of kernels.  By the Frobenius test that category is strictly larger
than the Mazur–Messing one, so the linear universal property does not formally
imply the group-only one.  The exact difference is isolated in the two
statements below; neither is assumed anywhere. -/

/-- **Boundary (every Messing vector extension is linearisable).**  Every
Messing vector extension of `A` — whose kernel is only known to be a group
scheme locally isomorphic to `V(O_S^n)` — underlies an extension with an actual
`O_S`-module kernel.  Nothing here assumes it. -/
def MessingVectorExtensionsAreLinear (A : CommGroupSchemeOver S) : Prop :=
  ∀ Y : MessingVectorExtension A,
    ∃ Y' : LinearMessingVectorExtension A, Y'.toMessingVectorExtension = Y

/-- **Boundary (induced maps of kernels are automatically linear).**  For
extensions of `A` with an actual `O_S`-module kernel, the map of kernels
induced by a homomorphism of the total spaces over `A` is `O_S`-linear.  This
is exactly what the Frobenius test shows to fail for arbitrary homomorphisms of
vector groups, so it is a genuine restriction on `A`; nothing here assumes
it. -/
def KernelMapsOfLinearExtensionsAreLinear (A : CommGroupSchemeOver S) : Prop :=
  ∀ (X Y : LinearMessingVectorExtension A) (f : X.E.overObj ⟶ Y.E.overObj),
    IsMonHom f → f ≫ Y.proj = X.proj →
      ∃ L : LinearVectorGroupHomOver X.ker Y.ker,
        L.toGroupSchemeHom.overHom ≫ Y.incl = X.incl ≫ f

/-- **The comparison theorem** (proved): a universal extension in the
source-correct linear category is universal in the group-only sense as soon as
the two boundaries above hold — every Messing extension is linearisable, and
induced maps of kernels are automatically linear.

Existence of the morphism comes from linear universality applied to the
linearisation of the target; uniqueness comes from the observation that any
group-only morphism satisfies the stronger linear condition under the second
boundary. -/
theorem isUniversalMessingVectorExtension_of_linear
    {X : LinearMessingVectorExtension A}
    (hlin : MessingVectorExtensionsAreLinear A)
    (hker : KernelMapsOfLinearExtensionsAreLinear A)
    (hX : IsUniversalLinearMessingVectorExtension X) :
    IsUniversalMessingVectorExtension X.toMessingVectorExtension := by
  intro Y
  obtain ⟨Y', rfl⟩ := hlin Y
  obtain ⟨f, ⟨hfmon, hfA, -⟩, huniq⟩ := hX Y'
  refine ⟨f, ⟨hfmon, hfA⟩, ?_⟩
  rintro g ⟨hgmon, hgA⟩
  exact huniq g ⟨hgmon, hgA, hker X Y' g hgmon hgA⟩

/-- **The source-facing payoff** (proved): the linear Mazur–Messing
representability theorem implies the group-only existence boundary
`Va3.Dieudonne.Messing.MessingUniversalVectorExtensionExistsStatement` of round
M-CRYS 6B, given the two explicitly carried comparison boundaries and freeness
of locally free vector groups. -/
theorem messingUniversalVectorExtensionExists_of_linearRepresentability
    (hlin : MessingVectorExtensionsAreLinear A)
    (hker : KernelMapsOfLinearExtensionsAreLinear A)
    (hfree : LocallyFreeLinearVectorGroupsAreFree S)
    (h : MazurMessingLinearRepresentabilityTheorem A) :
    MessingUniversalVectorExtensionExistsStatement A := by
  obtain ⟨X, hXuniv⟩ := linearMessingUniversalVectorExtensionExists_of_representability hfree h
  exact ⟨X.toMessingVectorExtension,
    isUniversalMessingVectorExtension_of_linear hlin hker hXuniv⟩

/-- **The abelian-scheme form** (proved): for an actual abelian scheme `A` over
`Spec R`, the linear Mazur–Messing representability theorem together with the
three explicitly carried boundaries implies the round-6B source-facing
existence statement `AbelianSchemeUniversalVectorExtensionExists A`. -/
theorem abelianSchemeUniversalVectorExtensionExists_of_linearRepresentability
    {R : CommRingCat.{u}} (A : AbelianSchemeCore (Spec R))
    (hlin : MessingVectorExtensionsAreLinear A.toCommGroupSchemeOver)
    (hker : KernelMapsOfLinearExtensionsAreLinear A.toCommGroupSchemeOver)
    (hfree : LocallyFreeLinearVectorGroupsAreFree (Spec R))
    (h : MazurMessingLinearRepresentabilityTheorem A.toCommGroupSchemeOver) :
    AbelianSchemeUniversalVectorExtensionExists A :=
  messingUniversalVectorExtensionExists_of_linearRepresentability hlin hker hfree h

/-! ## 15. Pushouts along an isomorphism exist, unconditionally

The existence of pushouts is the scheme-theoretic boundary of the round
(`LinearVectorExtensionPushoutRepresentability`), because in general the
pushout `φ_*X` has to be built as a quotient `(X.E ×_A V(O^m))/V(O^n)`.  For an
**isomorphism** of vector groups no quotient is needed: the same total space,
with its kernel identification composed with the isomorphism, already has the
universal property.  The results below prove this, so the boundary is known to
hold on the whole subgroupoid of isomorphisms, and the classifying functor is
defined on isomorphisms with no hypothesis at all. -/

section Transport

variable {n m : Type u} [Finite n] [Finite m]

/-- **Transport of an extension along a linear isomorphism of vector groups**:
the same extension of `A`, with its kernel identification composed with `e`. -/
def linTransport (X : LinearVectorExtensionBy A n)
    (e : LinearVectorGroupIsoOver (linVectorGroupOn n S) (linVectorGroupOn m S)) :
    LinearVectorExtensionBy A m :=
  ⟨X.toLinearMessingVectorExtension, X.kerIso.trans e⟩

/-- The identity of the total space is a morphism of extensions from `X` to its
transport, lying over `e`. -/
theorem isLinearMorphismOver_id_linTransport (X : LinearVectorExtensionBy A n)
    (e : LinearVectorGroupIsoOver (linVectorGroupOn n S) (linVectorGroupOn m S)) :
    IsLinearMorphismOver e.toLinearVectorGroupHomOver X (linTransport X e) (𝟙 _) := by
  refine ⟨(isMorphismOver_id X.toVectorExtensionBy).isMonHom, Category.id_comp _, ?_⟩
  have hk : (X.toVectorExtensionBy.toMessingVectorExtension).kerMap
      (linTransport X e).toVectorExtensionBy.toMessingVectorExtension (𝟙 X.E.overObj)
      (Category.id_comp _) = 𝟙 _ :=
    MessingVectorExtension.kerMap_eq _ _ (𝟙 _) (by simp)
  rw [hk, Category.id_comp]
  show (X.kerIso.trans e).toGroupSchemeIsoOver.overHom
      = X.kerIso.toGroupSchemeIsoOver.overHom ≫ e.toGroupSchemeHom.overHom
  rfl

/-- **The pushout along a linear isomorphism exists** (proved, with no
hypothesis): the transport of `X` along `e`, with the identity of the total
space as structural morphism, satisfies the universal property of the pushout.
This is an unconditional instance of
`LinearVectorExtensionPushoutRepresentability`. -/
theorem isLinearExtensionPushout_linTransport (X : LinearVectorExtensionBy A n)
    (e : LinearVectorGroupIsoOver (linVectorGroupOn n S) (linVectorGroupOn m S)) :
    IsLinearExtensionPushout e.toLinearVectorGroupHomOver X (linTransport X e) (𝟙 _) := by
  refine ⟨isLinearMorphismOver_id_linTransport X e, ?_⟩
  intro l _ χ Z w hw
  refine ⟨w, ⟨?_, Category.id_comp _⟩, ?_⟩
  · refine ⟨hw.isMonHom, IsMorphismOver.over_A hw, ?_⟩
    have hk := IsMorphismOver.ker_compat hw
    show _ ≫ Z.kerIso.toGroupSchemeIsoOver.overHom
        = (X.kerIso.trans e).toGroupSchemeIsoOver.overHom ≫ χ.overHom
    rw [show ((X.kerIso.trans e).toGroupSchemeIsoOver.overHom ≫ χ.overHom)
        = X.kerIso.toGroupSchemeIsoOver.overHom ≫
          (e.toLinearVectorGroupHomOver.comp χ).overHom by
      rw [LinearVectorGroupHomOver.overHom_comp, ← Category.assoc]
      rfl]
    exact hk
  · rintro v ⟨-, hv⟩
    rw [← hv, Category.id_comp]

/-- Transporting along `e` and then along a linear inverse `f` returns the same
extension, up to isomorphism of extensions. -/
theorem linearIsoBy_linTransport_linTransport (X : LinearVectorExtensionBy A n)
    (e : LinearVectorGroupIsoOver (linVectorGroupOn n S) (linVectorGroupOn m S))
    (f : LinearVectorGroupIsoOver (linVectorGroupOn m S) (linVectorGroupOn n S))
    (h : e.toLinearVectorGroupHomOver.overHom ≫ f.toLinearVectorGroupHomOver.overHom = 𝟙 _) :
    LinearIsoBy (linTransport (linTransport X e) f) X := by
  refine ⟨𝟙 _, ⟨(isMorphismOver_id X.toVectorExtensionBy).isMonHom, Category.id_comp _, ?_⟩,
    inferInstance⟩
  have hk : ((linTransport (linTransport X e) f).toVectorExtensionBy.toMessingVectorExtension).kerMap
      X.toVectorExtensionBy.toMessingVectorExtension
      (𝟙 (linTransport (linTransport X e) f).E.overObj) (Category.id_comp _) = 𝟙 _ :=
    MessingVectorExtension.kerMap_eq _ _ (𝟙 _) (Category.comp_id _).symm
  rw [hk, Category.id_comp]
  show X.kerIso.toGroupSchemeIsoOver.overHom
      = ((X.kerIso.trans e).trans f).toGroupSchemeIsoOver.overHom ≫
          (LinearVectorGroupHomOver.id (linVectorGroupOn n S)).overHom
  rw [LinearVectorGroupHomOver.overHom_id, Category.comp_id]
  show X.kerIso.toGroupSchemeIsoOver.overHom
      = X.kerIso.toGroupSchemeIsoOver.overHom ≫ e.toLinearVectorGroupHomOver.overHom ≫
        f.toLinearVectorGroupHomOver.overHom
  rw [h, Category.comp_id]

omit [Finite n] [Finite m] in
/-- A linear isomorphism composed with its inverse is the identity, on the
underlying morphisms of `Over S`. -/
theorem overHom_comp_symm_lin
    (e : LinearVectorGroupIsoOver (linVectorGroupOn n S) (linVectorGroupOn m S)) :
    e.toLinearVectorGroupHomOver.overHom ≫ e.symm.toLinearVectorGroupHomOver.overHom = 𝟙 _ := by
  rw [LinearVectorGroupIsoOver.symm_overHom,
    show e.toLinearVectorGroupHomOver.overHom = e.toGroupSchemeIsoOver.overHom from rfl,
    GroupSchemeIsoOver.overHom_comp_symm]

omit [Finite n] [Finite m] in
/-- The inverse of a linear isomorphism composed with it is the identity, on the
underlying morphisms of `Over S`. -/
theorem overHom_symm_comp_lin
    (e : LinearVectorGroupIsoOver (linVectorGroupOn n S) (linVectorGroupOn m S)) :
    e.symm.toLinearVectorGroupHomOver.overHom ≫ e.toLinearVectorGroupHomOver.overHom = 𝟙 _ := by
  rw [LinearVectorGroupIsoOver.symm_overHom,
    show e.toLinearVectorGroupHomOver.overHom = e.toGroupSchemeIsoOver.overHom from rfl,
    GroupSchemeIsoOver.symm_overHom_comp]

/-- **The classifying functor on isomorphisms, with no boundary assumed**: a
linear isomorphism of vector groups acts on isomorphism classes of extensions by
transport, which by the previous theorem *is* the pushout along it. -/
def linExtClassTransport
    (e : LinearVectorGroupIsoOver (linVectorGroupOn n S) (linVectorGroupOn m S)) :
    LinearExtVecClass A n → LinearExtVecClass A m :=
  Quotient.map (fun X => linTransport X e) fun _ _ h =>
    IsLinearExtensionPushout.congr_source h (isLinearExtensionPushout_linTransport _ e)
      (isLinearExtensionPushout_linTransport _ e)

/-- **Linearly isomorphic vector groups classify the same extensions** (proved,
with no boundary): transport along a linear isomorphism is a bijection of
classes, with transport along the inverse isomorphism as two-sided inverse. -/
theorem linExtClassTransport_bijective
    (e : LinearVectorGroupIsoOver (linVectorGroupOn n S) (linVectorGroupOn m S)) :
    Function.Bijective (linExtClassTransport (A := A) e) := by
  refine Function.bijective_iff_has_inverse.2 ⟨linExtClassTransport e.symm, ?_, ?_⟩
  · refine fun c => Quotient.inductionOn c fun X => ?_
    exact linExtClass_eq_iff.2
      (linearIsoBy_linTransport_linTransport X e e.symm (overHom_comp_symm_lin e))
  · refine fun c => Quotient.inductionOn c fun X => ?_
    exact linExtClass_eq_iff.2
      (linearIsoBy_linTransport_linTransport X e.symm e (overHom_symm_comp_lin e))

omit [Finite n] [Finite m] in
/-- Precomposition with a linear isomorphism is a bijection on linear maps of
vector groups. -/
theorem linComp_bijective {l : Type u}
    (e : LinearVectorGroupIsoOver (linVectorGroupOn n S) (linVectorGroupOn m S)) :
    Function.Bijective (fun φ : LinearVectorGroupHom m l S =>
      e.toLinearVectorGroupHomOver.comp φ) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨fun ψ => e.symm.toLinearVectorGroupHomOver.comp ψ, ?_, ?_⟩
  · intro φ
    dsimp only
    rw [← LinearVectorGroupHomOver.comp_assoc,
      show e.symm.toLinearVectorGroupHomOver.comp e.toLinearVectorGroupHomOver
        = LinearVectorGroupHomOver.id _ from LinearVectorGroupHomOver.ext_toHom (by simp)]
    exact LinearVectorGroupHomOver.id_comp φ
  · intro ψ
    dsimp only
    rw [← LinearVectorGroupHomOver.comp_assoc,
      show e.toLinearVectorGroupHomOver.comp e.symm.toLinearVectorGroupHomOver
        = LinearVectorGroupHomOver.id _ from LinearVectorGroupHomOver.ext_toHom (by simp)]
    exact LinearVectorGroupHomOver.id_comp ψ

/-- **Representability is invariant under a linear isomorphism of the
representing vector group** (proved): if `U` represents the classifying functor,
so does its transport along any linear isomorphism `e` of the kernel.  Together
with `linear_representing_kernels_iso` this says that the representing object is
exactly determined up to linear isomorphism of vector groups. -/
theorem linExtVecRepresentation_linTransport (H : LinearVectorExtensionPushoutRepresentability A)
    {U : LinearVectorExtensionBy A n} (hrep : LinearExtVecRepresentation H U)
    (e : LinearVectorGroupIsoOver (linVectorGroupOn n S) (linVectorGroupOn m S)) :
    LinearExtVecRepresentation H (linTransport U e) := by
  intro l _
  have hclass : linExtClass (linTransport U e)
      = linExtClass (H.pushoutObj e.toLinearVectorGroupHomOver U) :=
    linExtClass_eq_iff.2 ((isLinearExtensionPushout_linTransport U e).unique
      (H.isLinearExtensionPushout_pushoutHom _ U))
  have key :
      (fun φ : LinearVectorGroupHom m l S =>
          linExtVecMap H φ (linExtClass (linTransport U e)))
        = (fun ψ : LinearVectorGroupHom n l S => linExtVecMap H ψ (linExtClass U)) ∘
          (fun φ : LinearVectorGroupHom m l S => e.toLinearVectorGroupHomOver.comp φ) := by
    funext φ
    rw [hclass]
    show linExtVecMap H φ (linExtVecMap H e.toLinearVectorGroupHomOver (linExtClass U)) = _
    rw [linExtVecMap_comp]
    rfl
  rw [key]
  exact Function.Bijective.comp (hrep l) (linComp_bijective e)

end Transport

end Messing
end Dieudonne
end Va3
