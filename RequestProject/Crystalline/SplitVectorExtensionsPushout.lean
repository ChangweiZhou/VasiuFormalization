import RequestProject.Crystalline.ContractedProductSplit

/-!
# Pushouts of vector extensions on the split locus (round M-CRYS 6H-2)

Informal source references.

* B. Mazur and W. Messing, *Universal extensions and one dimensional crystalline
  cohomology*, LNM 370, Ch. I: the pushout `φ_*X` of an extension
  `0 → K → E → A → 0` of commutative group schemes along a homomorphism
  `φ : K → V` of vector groups exists, and is the contracted product
  `E ×^K V = (E ×_S V)/K`.
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264, Ch. I:
  `E → A` is an fppf `K`-torsor; when that torsor is *trivial* the contracted
  product is the trivial `V`-torsor `A ×_S V`.

## What this file contains

Round 6E reduced the whole pushout construction to the single geometric input
`Va3.Dieudonne.Messing.ContractedProductQuotients A`, and round 6H
(`RequestProject/Crystalline/ContractedProductSplit.lean`) *constructed* the
contracted-product quotient of every extension whose projection admits a
section.  This file joins the two: it names the hypothesis "every vector
extension of `A` splits", and derives from it — modulo only the two general
fppf-local-on-source facts of Stacks 02VL/02VM, which are the same hypotheses
that round 6E already carried — the round-6E input, the round-6D pushout
boundary `VectorExtensionPushoutRepresentabilityLocallyFree A`, and the round-6C
finite-free boundary `VectorExtensionPushoutRepresentability A`.

It also records that the hypothesis is *satisfiable in the only way it can be
tested unconditionally*: the trivial extension splits, and its contracted
product exists with no hypothesis at all.

## Main declarations

* `Va3.Dieudonne.Messing.SplitVectorExtensions` — the hypothesis that every
  vector extension of `A` by a finite locally free vector group admits a
  scheme-theoretic section of its projection.
* `Va3.Dieudonne.Messing.contractedProductQuotients_of_split` — on that locus
  the round-6E geometric input holds.
* `Va3.Dieudonne.Messing.vectorExtensionPushoutRepresentabilityLocallyFree_of_split`
  — hence the round-6D pushout boundary holds there.
* `Va3.Dieudonne.Messing.vectorExtensionPushoutRepresentability_of_split` — hence
  the round-6C finite-free pushout boundary holds there.
* `Va3.Dieudonne.Messing.VectorExtensionByGroup.trivialExtension_isSplit` — the
  trivial extension is split, so the hypothesis is not vacuous on any single
  extension.
* `Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.extensionSplitting` —
  the contracted product of a split extension is again split, so the split locus
  is stable under pushout.
* `Va3.Dieudonne.Messing.VectorExtensionByGroup.HomSplitting` — a splitting whose
  section is a homomorphism of group schemes, with the comparison isomorphism
  `HomSplitting.toIso : A ×_S K ≅ E`.
* `Va3.Dieudonne.Messing.VectorExtensionByGroup.extClassLF_eq_trivial_iff_nonempty_homSplitting`
  — an extension has the zero class in `Ext(A, K)` if and only if it admits a
  homomorphic splitting.
* `Va3.Dieudonne.Messing.splitVectorExtensions_of_extClassLF_trivial` — if every
  extension of `A` by a locally free vector group is trivial then the split-locus
  hypothesis holds.

No `sorry`, no new axiom.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry VasiuICM MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne
namespace Messing

variable {S : Scheme.{u}}

/-- **The split-locus hypothesis.**

Every vector extension `0 → K → E → A → 0` of the commutative group scheme `A`
by a finite locally free vector group `K` admits a *scheme-theoretic* section of
its projection `E → A`; equivalently, the fppf `K`-torsor `E → A` of Messing
LNM 264, Ch. I is trivial.

No group-theoretic condition is imposed on the section: this is strictly weaker
than asking the extension to be trivial in `Ext(A, K)`. -/
def SplitVectorExtensions (A : CommGroupSchemeOver S) : Prop :=
  ∀ (K : LocallyFreeVectorGroup S) (X : VectorExtensionByGroup A K), Nonempty X.Splitting

namespace VectorExtensionByGroup

variable (A : CommGroupSchemeOver S) (K : LocallyFreeVectorGroup S)

/-- **The trivial extension `A ×_S K` is split** (Mazur–Messing I: the zero class
of `Ext(A, K)` is represented by the product, whose projection has the obvious
section `a ↦ (a, 0)`).  This is the non-vacuity witness for
`Va3.Dieudonne.Messing.SplitVectorExtensions`. -/
theorem trivialExtension_isSplit : Nonempty (trivialExtension A K).Splitting :=
  ⟨trivialExtension.splitting A K⟩

end VectorExtensionByGroup

variable {A : CommGroupSchemeOver S}

/-- **On the split locus the round-6E geometric input holds.**

For every extension `X` of `A` by a locally free vector group `K` and every
homomorphism `φ : K → V`, the quotient of the prequotient `E ×_S V` by the
antidiagonal `K`-action exists — it is the actual scheme `A ×_S V` of round 6H —
together with the auxiliary fppf data.  Splitness is the *only* hypothesis: the
two general fppf-local-on-source facts (Stacks 02VL for flatness, 02VM for local
finite presentation) that rounds 6E–6K carried here are not needed, because on
the split locus the descended projection is the actual first projection of
`A ×_S V` (`VectorExtensionByGroup.Splitting.projQ_eq`) and therefore a base
change of `V → S`. -/
theorem contractedProductQuotients_of_split (hsplit : SplitVectorExtensions A) :
    ContractedProductQuotients A := by
  intro K V φ X
  obtain ⟨σ⟩ := hsplit K X
  exact ⟨σ.contractedProductQuotient φ, σ.inputs φ⟩

/-- **The round-6D pushout boundary, discharged on the split locus.**

Every extension of `A` by a locally free vector group has a pushout along every
homomorphism of locally free vector groups: the contracted product of round 6H,
with its descended group law, its projection to `A`, its kernel identified with
`V` and its universal property. -/
theorem vectorExtensionPushoutRepresentabilityLocallyFree_of_split
    (hsplit : SplitVectorExtensions A) :
    VectorExtensionPushoutRepresentabilityLocallyFree A :=
  vectorExtensionPushoutRepresentabilityLocallyFree
    (contractedProductQuotients_of_split hsplit)

/-- **The round-6C finite-free pushout boundary, discharged on the split
locus**, obtained from the locally free statement through the round-6D adapter
rather than from a second construction. -/
theorem vectorExtensionPushoutRepresentability_of_split
    (hsplit : SplitVectorExtensions A) :
    VectorExtensionPushoutRepresentability A :=
  vectorExtensionPushoutRepresentability_of_contractedProduct
    (contractedProductQuotients_of_split hsplit)

/-! ## The split locus is stable under pushout -/

namespace VectorExtensionByGroup.Splitting

variable {K V : LocallyFreeVectorGroup S} {X : VectorExtensionByGroup A K}
  (sigma : X.Splitting) (phi : LocallyFreeVectorGroupHom K V)

/-- **The contracted product of a split extension is again split**
(Mazur–Messing I: the pushout of a trivialised torsor is the trivial torsor), by
the actual zero section `a ↦ (a, 0)` of `A ×_S V`. -/
def extensionSplitting (I : (sigma.contractedProductQuotient phi).Inputs) :
    ((sigma.contractedProductQuotient phi).extension I).Splitting where
  sec := lift (𝟙 A.overObj) 1
  sec_comp_proj := by
    show lift (𝟙 A.overObj) 1 ≫ (sigma.contractedProductQuotient phi).projQ = 𝟙 _
    rw [sigma.projQ_eq phi]
    exact lift_fst _ _

end VectorExtensionByGroup.Splitting

/-! ## Homomorphic splittings and triviality of the extension class -/

namespace VectorExtensionByGroup

variable {K : LocallyFreeVectorGroup S}

/-- The kernel inclusion of the trivial extension, computed: it is the actual
second coprojection `k ↦ (0, k)` of the product `A ×_S K`. -/
theorem trivialExtension_kerIso_symm_overHom (A : CommGroupSchemeOver S)
    (K : LocallyFreeVectorGroup S) :
    (trivialExtension A K).kerIso.symm.overHom = 𝟙 K.toGroup.overObj := by
  have h : (trivialExtension A K).kerIso.symm.overHom
      ≫ (trivialExtension A K).kerIso.overHom = 𝟙 _ := by
    apply Over.OverMorphism.ext
    show inv (trivialExtension A K).kerIso.toHom ≫ (trivialExtension A K).kerIso.toHom = 𝟙 _
    simp
  have h2 : (trivialExtension A K).kerIso.overHom = 𝟙 K.toGroup.overObj :=
    GroupSchemeHomOver.overHom_id _
  rw [h2] at h
  simpa using! h

/-- The kernel inclusion of the trivial extension, computed. -/
theorem trivialExtension_inclK (A : CommGroupSchemeOver S) (K : LocallyFreeVectorGroup S) :
    (trivialExtension A K).inclK
      = lift (1 : K.toGroup.overObj ⟶ A.overObj) (𝟙 K.toGroup.overObj) := by
  rw [VectorExtensionByGroup.inclK, trivialExtension_kerIso_symm_overHom, Category.id_comp]
  rfl

/-- **A homomorphic splitting** of a vector extension `0 → K → E → A → 0`: a
section of the projection which is itself a homomorphism of group schemes.

This is the notion that corresponds to triviality in `Ext(A, K)` (Mazur–Messing
I); the bare `Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting` of round 6H
is strictly weaker, being only a trivialisation of the underlying `K`-torsor. -/
structure HomSplitting (X : VectorExtensionByGroup A K) extends X.Splitting where
  /-- The section is a homomorphism of group schemes. -/
  sec_isMonHom : IsMonHom sec

attribute [instance] HomSplitting.sec_isMonHom

namespace HomSplitting

variable {X : VectorExtensionByGroup A K} (tau : X.HomSplitting)

/-- **The comparison morphism from the trivial extension**, `(a, k) ↦ s(a) + i(k)`. -/
def toIso : (trivialExtension A K).E.overObj ⟶ X.E.overObj :=
  (fst _ _ ≫ tau.sec) * (snd _ _ ≫ X.inclK)

instance isMonHom_toIso : IsMonHom tau.toIso :=
  isMonHom_mul _ _

/-- The comparison morphism lies over `A`. -/
theorem toIso_comp_proj : tau.toIso ≫ X.proj = (trivialExtension A K).proj := by
  rw [toIso, MonObj.mul_comp, Category.assoc, Category.assoc, tau.toSplitting.sec_comp_proj,
    inclK_comp_proj, Category.comp_id, MonObj.comp_one, mul_one]
  rfl

/-- The inverse comparison morphism, `e ↦ (proj e, e - s(proj e))`. -/
def invHom : X.E.overObj ⟶ (trivialExtension A K).E.overObj :=
  lift X.proj (tau.toSplitting.retract (𝟙 _))

theorem invHom_comp_toIso : tau.invHom ≫ tau.toIso = 𝟙 _ := by
  rw [invHom, toIso, MonObj.comp_mul, ← Category.assoc, ← Category.assoc, lift_fst, lift_snd]
  have h := tau.toSplitting.sec_mul_retract (𝟙 X.E.overObj)
  rwa [Category.id_comp] at h

theorem toIso_comp_invHom : tau.toIso ≫ tau.invHom = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, invHom, lift_fst, tau.toIso_comp_proj, Category.id_comp]
    rfl
  · rw [Category.assoc, invHom, lift_snd, tau.toSplitting.retract_naturality,
      Category.comp_id, Category.id_comp]
    refine (tau.toSplitting.retract_unique _ _ ?_).symm
    rw [← Category.assoc, tau.toIso_comp_proj]
    rfl

instance isIso_toIso : IsIso tau.toIso :=
  ⟨tau.invHom, tau.toIso_comp_invHom, tau.invHom_comp_toIso⟩

/-- The comparison morphism is a morphism of extensions over the identity of `K`. -/
theorem isMorphismOverLF_toIso :
    IsMorphismOverLF K.idHom (trivialExtension A K) X tau.toIso := by
  refine isMorphismOverLF_of_inclK tau.toIso_comp_proj ?_
  rw [trivialExtension_inclK, GroupSchemeHomOver.overHom_id, Category.id_comp, toIso,
    MonObj.comp_mul, ← Category.assoc, ← Category.assoc, lift_fst, lift_snd,
    MonObj.one_comp, one_mul, Category.id_comp]

/-- **An extension with a homomorphic splitting is the trivial extension.** -/
theorem isoByLF_trivialExtension (tau : X.HomSplitting) : IsoByLF (trivialExtension A K) X :=
  ⟨tau.toIso, tau.isMorphismOverLF_toIso, inferInstance⟩

/-- **A homomorphically split extension has the zero class in `Ext(A, K)`**
(Mazur–Messing I). -/
theorem extClassLF_eq (tau : X.HomSplitting) :
    extClassLF X = extClassLF (trivialExtension A K) :=
  extClassLF_eq_iff.2 (tau.isoByLF_trivialExtension).symm

end HomSplitting

/-- The zero section `a ↦ (a, 0)` of the trivial extension is a homomorphism. -/
instance isMonHom_liftId_one (A : CommGroupSchemeOver S) (K : LocallyFreeVectorGroup S) :
    IsMonHom (lift (𝟙 A.overObj) (1 : A.overObj ⟶ K.toGroup.overObj)) := by
  refine isMonHom_of_pointwise _ ?_ ?_
  · intro T
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp only [Category.assoc, lift_fst, lift_snd, Category.comp_id, MonObj.one_comp,
        MonObj.comp_one]
  · intro T a b
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp only [Category.assoc, lift_fst, lift_snd, Category.comp_id, MonObj.mul_comp,
        MonObj.comp_one, mul_one]

/-- **The trivial extension has a homomorphic splitting.** -/
def trivialExtension.homSplitting (A : CommGroupSchemeOver S)
    (K : LocallyFreeVectorGroup S) : (trivialExtension A K).HomSplitting where
  toSplitting := trivialExtension.splitting A K
  sec_isMonHom := isMonHom_liftId_one A K

/-- **Conversely, an extension isomorphic to the trivial one is homomorphically
split**: transport the zero section along the isomorphism. -/
theorem nonempty_homSplitting_of_isoByLF {X : VectorExtensionByGroup A K}
    (h : IsoByLF (trivialExtension A K) X) : Nonempty X.HomSplitting := by
  obtain ⟨f, hf, hiso⟩ := h
  haveI := hf.isMonHom
  refine ⟨{ sec := lift (𝟙 A.overObj) 1 ≫ f, sec_comp_proj := ?_, sec_isMonHom := ?_ }⟩
  · rw [Category.assoc, hf.over_A]
    exact lift_fst _ _
  · infer_instance

/-- **Triviality of the class is equivalent to the existence of a homomorphic
splitting** (Mazur–Messing I: the zero element of `Ext(A, K)` is the class of the
split extensions). -/
theorem extClassLF_eq_trivial_iff_nonempty_homSplitting
    {X : VectorExtensionByGroup A K} :
    extClassLF X = extClassLF (trivialExtension A K) ↔ Nonempty X.HomSplitting :=
  ⟨fun h => nonempty_homSplitting_of_isoByLF (extClassLF_eq_iff.1 h).symm,
    fun ⟨tau⟩ => HomSplitting.extClassLF_eq tau⟩

end VectorExtensionByGroup

/-- **If every vector extension of `A` is trivial, the split-locus hypothesis
holds**, and therefore so do the pushout boundaries above (modulo the two
fppf-local-on-source facts).  This is the exact sense in which the split locus is
larger than the locus of trivial extensions: a `Splitting` is only a section of
schemes. -/
theorem splitVectorExtensions_of_extClassLF_trivial
    (h : ∀ (K : LocallyFreeVectorGroup S) (X : VectorExtensionByGroup A K),
      extClassLF X = extClassLF (VectorExtensionByGroup.trivialExtension A K)) :
    SplitVectorExtensions A := by
  intro K X
  obtain ⟨tau⟩ :=
    VectorExtensionByGroup.extClassLF_eq_trivial_iff_nonempty_homSplitting.1 (h K X)
  exact ⟨tau.toSplitting⟩

end Messing
end Dieudonne
end Va3

end
