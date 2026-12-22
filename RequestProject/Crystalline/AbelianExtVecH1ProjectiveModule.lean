import RequestProject.Crystalline.AbelianExtVecH1FreeModule
import RequestProject.Crystalline.ModuleVectorGroupProjective

/-!
# The representing vector group of an abelian scheme, built from a finite projective module

Informal source references.

* B. Mazur and W. Messing, *Universal extensions and one dimensional
  crystalline cohomology*, LNM 370, Ch. I §§1–2: for an abelian scheme
  `f : A → S` the functor `V ↦ Ext(A, V)` on locally free vector groups is
  represented by the vector group `V(M^∨)` of the dual of the **finite locally
  free** module `M = R¹f_*O_A`, and the universal extension is the extension
  classified by the identity of the representing object.
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264,
  Ch. IV §1.

## What this file corrects (round M-CRYS 6G-R §6)

`RequestProject/Crystalline/AbelianExtVecH1FreeModule.lean` introduced the
source-facing datum `RelativeH1FreeModuleDatum`, whose representing module was
required to carry a **global finite basis**.  That is not the Mazur–Messing
hypothesis: over an affine base `Spec R` a finite locally free module is a
finitely generated **projective** `R`-module, and need not be free.

`RequestProject/Crystalline/ModuleVectorGroupProjective.lean` now builds the
actual locally free vector group `V(N) = Spec Sym_R(N)` of an arbitrary finite
projective module `N`.  This file replays the classification datum and all its
formal consequences with that constructor, so that the source-facing path no
longer requires a global basis.  The old free-module datum survives as a
definitional specialization (`RelativeH1FreeModuleDatum.toProjectiveDatum`).

```text
finite projective module N       (classically (R¹f_*O_A)^∨)
   ↓  V(−) = Spec Sym(−)         (actual relative spectrum of the symmetric algebra)
   ↓  base change + local freeness of N
K = V(N) : LocallyFreeVectorGroup (Spec R)
   ↓  natural classification Hom(K, −) ≃ Ext(A, −)
actual representing extension U : VectorExtensionByGroup A K
   ↓  rounds 6E + 6F
actual universal Messing vector extension.
```
-/

universe u

open CategoryTheory Limits AlgebraicGeometry VasiuICM
open scoped MonObj TensorProduct

noncomputable section

namespace Va3
namespace Dieudonne
namespace Messing

variable {R : CommRingCat.{u}}

/-! ## 1. The classification datum with a finite projective representing module -/

/-- **The relative-`H¹` classification datum with an actual finite projective
module** (round M-CRYS 6G-R §6).

The datum consists of

* the pushout structure of round 6E,
* an actual finitely generated projective `R`-module `N` — classically
  `N = (R¹f_*O_A)^∨`, the dual of the finite locally free coherent module
  `R¹f_*O_A` —, and
* the natural classification `Hom(V(N), V) ≃ Ext(A, V)` of vector extensions,
  stated for the *constructed* vector group `V(N) = Spec Sym_R(N)`.

Unlike `RelativeH1FreeModuleDatum`, no global basis of `N` is required; unlike
`RelativeH1ExtVecDatum`, the representing object is not an abstract input. -/
structure RelativeH1ProjectiveModuleDatum (A : CommGroupSchemeOver (Spec R)) where
  /-- Pushouts of vector extensions along linear maps exist (round 6E). -/
  pushouts : VectorExtensionPushoutRepresentabilityLocallyFree A
  /-- The representing module, classically `(R¹f_*O_A)^∨`. -/
  N : Type u
  /-- Its additive structure. -/
  [addCommGroup : AddCommGroup N]
  /-- Its `R`-module structure. -/
  [module : Module R N]
  /-- `N` is finitely generated. -/
  [finite : Module.Finite R N]
  /-- `N` is projective: this is finite local freeness, in the affine form. -/
  [projective : Module.Projective R N]
  /-- The natural classification of vector extensions by the constructed vector
  group `V(N)`. -/
  representation : ExtVecNaturalRepresentationLF A pushouts
    (VasiuICM.locallyFreeVectorGroupOfFiniteProjective R N)

namespace RelativeH1ProjectiveModuleDatum

variable {A : CommGroupSchemeOver (Spec R)}

attribute [instance] RelativeH1ProjectiveModuleDatum.addCommGroup
  RelativeH1ProjectiveModuleDatum.module RelativeH1ProjectiveModuleDatum.finite
  RelativeH1ProjectiveModuleDatum.projective

/-- **The representing vector group of the datum**: the actual vector group
`V(N) = Spec Sym_R(N)` of the actual finite projective module `N`. -/
def K (D : RelativeH1ProjectiveModuleDatum A) : LocallyFreeVectorGroup (Spec R) :=
  VasiuICM.locallyFreeVectorGroupOfFiniteProjective R D.N

@[simp] theorem K_toGroup (D : RelativeH1ProjectiveModuleDatum A) :
    D.K.toGroup = VasiuICM.moduleVectorGroup R D.N := rfl

/-- The carrier of the representing vector group is the actual relative spectrum
of the actual symmetric algebra of `N`. -/
@[simp] theorem K_carrier (D : RelativeH1ProjectiveModuleDatum A) :
    D.K.toGroup.carrier = Spec (VasiuICM.ModuleVectorGroup.symRing R D.N) := rfl

/-- The datum, read as an abstract relative-`H¹` classification datum. -/
def toRelativeH1ExtVecDatum (D : RelativeH1ProjectiveModuleDatum A) : RelativeH1ExtVecDatum A :=
  ⟨D.pushouts, D.K, D.representation⟩

/-- **The actual universal extension attached to the datum**: an actual
extension of `A` by the actual vector group `V(N)`. -/
def universalExtension (D : RelativeH1ProjectiveModuleDatum A) : VectorExtensionByGroup A D.K :=
  D.representation.universalExtension

/-- The constructed extension represents the classifying functor (proved). -/
theorem extVecRepresentationLocallyFree (D : RelativeH1ProjectiveModuleDatum A) :
    ExtVecRepresentationLocallyFree D.pushouts D.universalExtension :=
  D.representation.extVecRepresentationLocallyFree_universalExtension

/-- **The round-6F boundary is discharged by the datum** (proved). -/
theorem mazurMessingRepresentabilityTheoremLocallyFree' (D : RelativeH1ProjectiveModuleDatum A) :
    MazurMessingRepresentabilityTheoremLocallyFree' A :=
  D.toRelativeH1ExtVecDatum.mazurMessingRepresentabilityTheoremLocallyFree'

/-- **Universality of the constructed extension** (proved): with the round-6F
input `Hom(A, V) = 0`, the actual extension of `A` by the actual vector group
`V(N)` is a universal Messing vector extension. -/
theorem isUniversal_universalExtension (D : RelativeH1ProjectiveModuleDatum A)
    (hAV : AbelianToLocallyFreeVectorGroupHomZero A) :
    IsUniversalMessingVectorExtension D.universalExtension.toMessingVectorExtension :=
  D.toRelativeH1ExtVecDatum.isUniversal_universalExtension hAV

/-! ## Scalar extension of the actual finite-projective kernel -/

variable {R' : CommRingCat.{u}} [Algebra R R']

/-- The scalar extension of the finite-projective representing vector group:
`V(R' ⊗_R N)` over `Spec R'`. -/
noncomputable def baseChangedK (D : RelativeH1ProjectiveModuleDatum A) :
    LocallyFreeVectorGroup (Spec R') :=
  VasiuICM.locallyFreeVectorGroupOfFiniteProjective R' (R' ⊗[R] D.N)

/-- The canonical symmetric-algebra comparison between the scalar extension
of `V(N)` and `V(R' ⊗_R N)`. -/
noncomputable def representingGroupBaseChangeIso
    (D : RelativeH1ProjectiveModuleDatum A) :
    GroupSchemeIsoOver
      (D.K.toGroup.baseChange (ModuleVectorGroup.specAlg R R'))
      (D.baseChangedK (R' := R')).toGroup :=
  ModuleVectorGroup.baseChangeIsoModule
    (TensorProduct.mk R R' D.N 1) (TensorProduct.isBaseChange R D.N R')

/-- The kernel comparison after scalar extension for an arbitrary extension
whose fixed kernel is the concrete representing vector group `V(N)`. -/
noncomputable def extensionKernelBaseChangeIso
    (D : RelativeH1ProjectiveModuleDatum A)
    (X : VectorExtensionByGroup A D.K) :
    GroupSchemeIsoOver
      (X.ker.baseChange (ModuleVectorGroup.specAlg R R'))
      (D.baseChangedK (R' := R')).toGroup :=
  (X.kerIso.baseChangeIso (ModuleVectorGroup.specAlg R R')).trans
    (D.representingGroupBaseChangeIso (R' := R'))

/-- Scalar extension of an arbitrary actual extension by `V(N)`, with the
target kernel identified with `V(R' ⊗_R N)`. -/
noncomputable def extensionBaseChange
    (D : RelativeH1ProjectiveModuleDatum A)
    (X : VectorExtensionByGroup A D.K) :
    VectorExtensionByGroup
      (A.baseChange (ModuleVectorGroup.specAlg R R'))
      (D.baseChangedK (R' := R')) := by
  let e := D.extensionKernelBaseChangeIso (R' := R') X
  exact ⟨X.toMessingVectorExtension.baseChange
      (ModuleVectorGroup.specAlg R R')
      (IsVectorGroupLocally.of_iso e
        (D.baseChangedK (R' := R')).isVectorGroupLocally), e⟩

@[simp] theorem extensionBaseChange_E
    (D : RelativeH1ProjectiveModuleDatum A)
    (X : VectorExtensionByGroup A D.K) :
    (D.extensionBaseChange (R' := R') X).E =
      X.E.baseChange (ModuleVectorGroup.specAlg R R') := rfl

@[simp] theorem extensionBaseChange_ker
    (D : RelativeH1ProjectiveModuleDatum A)
    (X : VectorExtensionByGroup A D.K) :
    (D.extensionBaseChange (R' := R') X).ker =
      X.ker.baseChange (ModuleVectorGroup.specAlg R R') := rfl

private theorem baseChangeHom_comp
    {G H L : CommGroupSchemeOver (Spec R)}
    (f : GroupSchemeHomOver G H) (q : GroupSchemeHomOver H L) :
    (f.comp q).baseChangeHom (ModuleVectorGroup.specAlg R R') =
      (f.baseChangeHom (ModuleVectorGroup.specAlg R R')).comp
        (q.baseChangeHom (ModuleVectorGroup.specAlg R R')) := by
  apply GroupSchemeHomOver.ext_toHom
  apply pullback.hom_ext <;>
    simp [GroupSchemeHomOver.baseChangeHom, GroupSchemeHomOver.comp]

private theorem baseChangeHom_id (G : CommGroupSchemeOver (Spec R)) :
    (GroupSchemeHomOver.id G).baseChangeHom
        (ModuleVectorGroup.specAlg R R') =
      GroupSchemeHomOver.id
        (G.baseChange (ModuleVectorGroup.specAlg R R')) := by
  apply GroupSchemeHomOver.ext_toHom
  apply pullback.hom_ext <;>
    simp [GroupSchemeHomOver.baseChangeHom, GroupSchemeHomOver.id]

/-- Scalar extension of a homomorphism between total spaces of extensions by
`V(N)`. -/
noncomputable def extensionHomBaseChange
    (D : RelativeH1ProjectiveModuleDatum A)
    {X Y : VectorExtensionByGroup A D.K}
    (f : X.E.overObj ⟶ Y.E.overObj) [hfmon : IsMonHom f] :
    (D.extensionBaseChange (R' := R') X).E.overObj ⟶
      (D.extensionBaseChange (R' := R') Y).E.overObj :=
  ((GroupSchemeHomOver.ofOverHom f).baseChangeHom
    (ModuleVectorGroup.specAlg R R')).overHom

theorem extensionHomBaseChange_over_A
    (D : RelativeH1ProjectiveModuleDatum A)
    {X Y : VectorExtensionByGroup A D.K}
    (f : X.E.overObj ⟶ Y.E.overObj) [IsMonHom f]
    (hfA : f ≫ Y.proj = X.proj) :
    D.extensionHomBaseChange (R' := R') f ≫
        (D.extensionBaseChange (R' := R') Y).proj =
      (D.extensionBaseChange (R' := R') X).proj := by
  have h0 : (GroupSchemeHomOver.ofOverHom f).comp
      (GroupSchemeHomOver.ofOverHom Y.proj) =
      GroupSchemeHomOver.ofOverHom X.proj :=
    GroupSchemeHomOver.ext_toHom (congrArg Over.Hom.left hfA)
  have h1 :
      ((GroupSchemeHomOver.ofOverHom f).baseChangeHom
          (ModuleVectorGroup.specAlg R R')).comp
        ((GroupSchemeHomOver.ofOverHom Y.proj).baseChangeHom
          (ModuleVectorGroup.specAlg R R')) =
        (GroupSchemeHomOver.ofOverHom X.proj).baseChangeHom
          (ModuleVectorGroup.specAlg R R') := by
    rw [← baseChangeHom_comp, h0]
  change ((GroupSchemeHomOver.ofOverHom f).baseChangeHom
      (ModuleVectorGroup.specAlg R R')).overHom ≫
      ((GroupSchemeHomOver.ofOverHom Y.proj).baseChangeHom
        (ModuleVectorGroup.specAlg R R')).overHom =
      ((GroupSchemeHomOver.ofOverHom X.proj).baseChangeHom
        (ModuleVectorGroup.specAlg R R')).overHom
  rw [← GroupSchemeHomOver.overHom_comp, h1]

/-- Scalar extension of the map of kernels induced by a morphism of
extensions. -/
noncomputable def extensionKerMapBaseChange
    (D : RelativeH1ProjectiveModuleDatum A)
    {X Y : VectorExtensionByGroup A D.K}
    (f : X.E.overObj ⟶ Y.E.overObj) [hfmon : IsMonHom f]
    (hfA : f ≫ Y.proj = X.proj) :
    (D.extensionBaseChange (R' := R') X).ker.overObj ⟶
      (D.extensionBaseChange (R' := R') Y).ker.overObj :=
  ((GroupSchemeHomOver.ofOverHom
      (X.toMessingVectorExtension.kerMap Y.toMessingVectorExtension f hfA)).baseChangeHom
    (ModuleVectorGroup.specAlg R R')).overHom

theorem extensionKerMapBaseChange_comp_incl
    (D : RelativeH1ProjectiveModuleDatum A)
    {X Y : VectorExtensionByGroup A D.K}
    (f : X.E.overObj ⟶ Y.E.overObj) [IsMonHom f]
    (hfA : f ≫ Y.proj = X.proj) :
    D.extensionKerMapBaseChange (R' := R') f hfA ≫
        (D.extensionBaseChange (R' := R') Y).incl =
      (D.extensionBaseChange (R' := R') X).incl ≫
        D.extensionHomBaseChange (R' := R') f := by
  have h0 :
      (GroupSchemeHomOver.ofOverHom
          (X.toMessingVectorExtension.kerMap
            Y.toMessingVectorExtension f hfA)).comp
        (GroupSchemeHomOver.ofOverHom Y.incl) =
      (GroupSchemeHomOver.ofOverHom X.incl).comp
        (GroupSchemeHomOver.ofOverHom f) :=
    GroupSchemeHomOver.ext_toHom (congrArg Over.Hom.left
      (X.toMessingVectorExtension.kerMap_comp_incl
        Y.toMessingVectorExtension f hfA))
  have h1 :
      ((GroupSchemeHomOver.ofOverHom
          (X.toMessingVectorExtension.kerMap
            Y.toMessingVectorExtension f hfA)).baseChangeHom
          (ModuleVectorGroup.specAlg R R')).comp
        ((GroupSchemeHomOver.ofOverHom Y.incl).baseChangeHom
          (ModuleVectorGroup.specAlg R R')) =
      ((GroupSchemeHomOver.ofOverHom X.incl).baseChangeHom
          (ModuleVectorGroup.specAlg R R')).comp
        ((GroupSchemeHomOver.ofOverHom f).baseChangeHom
          (ModuleVectorGroup.specAlg R R')) := by
    rw [← baseChangeHom_comp, ← baseChangeHom_comp, h0]
  change ((GroupSchemeHomOver.ofOverHom
      (X.toMessingVectorExtension.kerMap
        Y.toMessingVectorExtension f hfA)).baseChangeHom
      (ModuleVectorGroup.specAlg R R')).overHom ≫
      ((GroupSchemeHomOver.ofOverHom Y.incl).baseChangeHom
        (ModuleVectorGroup.specAlg R R')).overHom =
    ((GroupSchemeHomOver.ofOverHom X.incl).baseChangeHom
      (ModuleVectorGroup.specAlg R R')).overHom ≫
      ((GroupSchemeHomOver.ofOverHom f).baseChangeHom
        (ModuleVectorGroup.specAlg R R')).overHom
  simpa only [← GroupSchemeHomOver.overHom_comp] using!
    congrArg GroupSchemeHomOver.overHom h1

theorem kerMap_extensionHomBaseChange
    (D : RelativeH1ProjectiveModuleDatum A)
    {X Y : VectorExtensionByGroup A D.K}
    (f : X.E.overObj ⟶ Y.E.overObj) [IsMonHom f]
    (hfA : f ≫ Y.proj = X.proj) :
    (D.extensionBaseChange (R' := R') X).toMessingVectorExtension.kerMap
        (D.extensionBaseChange (R' := R') Y).toMessingVectorExtension
        (D.extensionHomBaseChange (R' := R') f)
        (D.extensionHomBaseChange_over_A (R' := R') f hfA) =
      D.extensionKerMapBaseChange (R' := R') f hfA :=
  MessingVectorExtension.kerMap_eq _ _ _
    (D.extensionKerMapBaseChange_comp_incl (R' := R') f hfA)

/-- A morphism of extensions by `V(N)` scalar-extends to a morphism of
extensions by `V(R' ⊗_R N)`. -/
theorem IsMorphismOverLF.baseChangeByProjectiveModule
    (D : RelativeH1ProjectiveModuleDatum A)
    {X Y : VectorExtensionByGroup A D.K}
    {f : X.E.overObj ⟶ Y.E.overObj}
    (hf : IsMorphismOverLF D.K.idHom X Y f) :
    IsMorphismOverLF (D.baseChangedK (R' := R')).idHom
      (D.extensionBaseChange (R' := R') X)
      (D.extensionBaseChange (R' := R') Y)
      (D.extensionHomBaseChange (R' := R')
        (hfmon := hf.isMonHom) f) := by
  letI : IsMonHom f := hf.isMonHom
  have hk := hf.ker_compat
  simp only [LocallyFreeVectorGroup.idHom, GroupSchemeHomOver.overHom_id,
    Category.comp_id] at hk
  have hk0 :
      (GroupSchemeHomOver.ofOverHom
          (X.toMessingVectorExtension.kerMap
            Y.toMessingVectorExtension f hf.over_A)).comp
        Y.kerIso.toGroupSchemeHomOver =
      X.kerIso.toGroupSchemeHomOver :=
    GroupSchemeHomOver.ext_toHom (congrArg Over.Hom.left hk)
  have hk1 :
      ((GroupSchemeHomOver.ofOverHom
          (X.toMessingVectorExtension.kerMap
            Y.toMessingVectorExtension f hf.over_A)).baseChangeHom
          (ModuleVectorGroup.specAlg R R')).comp
        (Y.kerIso.toGroupSchemeHomOver.baseChangeHom
          (ModuleVectorGroup.specAlg R R')) =
      X.kerIso.toGroupSchemeHomOver.baseChangeHom
        (ModuleVectorGroup.specAlg R R') := by
    rw [← baseChangeHom_comp, hk0]
  have hkbc :
      D.extensionKerMapBaseChange (R' := R') f hf.over_A ≫
        (Y.kerIso.baseChangeIso
          (ModuleVectorGroup.specAlg R R')).overHom =
      (X.kerIso.baseChangeIso
        (ModuleVectorGroup.specAlg R R')).overHom := by
    have hSimpa := congrArg GroupSchemeHomOver.overHom hk1
    simp only [extensionKerMapBaseChange,
      ← GroupSchemeHomOver.overHom_comp] at hSimpa ⊢
    exact hSimpa
  have hfbcmon : IsMonHom
      (D.extensionHomBaseChange (R' := R') f) := by
    dsimp [extensionHomBaseChange]
    infer_instance
  letI := hfbcmon
  refine ⟨inferInstance,
    D.extensionHomBaseChange_over_A (R' := R') f hf.over_A, ?_⟩
  rw [D.kerMap_extensionHomBaseChange (R' := R') f hf.over_A]
  simp only [LocallyFreeVectorGroup.idHom, GroupSchemeHomOver.overHom_id,
    Category.comp_id]
  change D.extensionKerMapBaseChange (R' := R') f hf.over_A ≫
      ((Y.kerIso.baseChangeIso (ModuleVectorGroup.specAlg R R')).trans
        (ModuleVectorGroup.baseChangeIsoModule
          (TensorProduct.mk R R' D.N 1)
          (TensorProduct.isBaseChange R D.N R'))).overHom =
    ((X.kerIso.baseChangeIso (ModuleVectorGroup.specAlg R R')).trans
      (ModuleVectorGroup.baseChangeIsoModule
        (TensorProduct.mk R R' D.N 1)
        (TensorProduct.isBaseChange R D.N R'))).overHom
  simp only [GroupSchemeIsoOver.trans, GroupSchemeHomOver.overHom_comp]
  rw [← Category.assoc, hkbc]

/-- Isomorphic extensions by `V(N)` remain isomorphic after scalar extension
as extensions by `V(R' ⊗_R N)`. -/
theorem IsoByLF.baseChangeByProjectiveModule
    (D : RelativeH1ProjectiveModuleDatum A)
    {X Y : VectorExtensionByGroup A D.K} (h : IsoByLF X Y) :
    IsoByLF (D.extensionBaseChange (R' := R') X)
      (D.extensionBaseChange (R' := R') Y) := by
  obtain ⟨f, hf, hfi⟩ := h
  letI : IsMonHom f := hf.isMonHom
  letI : IsIso f := hfi
  let e : GroupSchemeIsoOver X.E Y.E :=
    { toGroupSchemeHomOver := GroupSchemeHomOver.ofOverHom f
      isIso_toHom := by dsimp; infer_instance }
  refine ⟨D.extensionHomBaseChange (R' := R') f,
    IsMorphismOverLF.baseChangeByProjectiveModule (R' := R') D hf, ?_⟩
  change IsIso
    ((e.baseChangeIso (ModuleVectorGroup.specAlg R R')).overHom)
  infer_instance

/-- **Scalar extension on the actual quotient of vector extensions.**

This is the map on `Ext¹` classes represented in the project: it sends an
extension of `A` by `V(N)` to its fppf-exact scalar extension by
`V(R' ⊗_R N)`.  Well-definedness is the preceding isomorphism theorem, not a
choice of representatives. -/
noncomputable def extClassBaseChange
    (D : RelativeH1ProjectiveModuleDatum A) :
    ExtVecClassLF A D.K →
      ExtVecClassLF
        (A.baseChange (ModuleVectorGroup.specAlg R R'))
        (D.baseChangedK (R' := R')) :=
  Quotient.map (D.extensionBaseChange (R' := R')) fun _ _ h =>
    IsoByLF.baseChangeByProjectiveModule (R' := R') D h

@[simp] theorem extClassBaseChange_mk
    (D : RelativeH1ProjectiveModuleDatum A)
    (X : VectorExtensionByGroup A D.K) :
    D.extClassBaseChange (R' := R') (extClassLF X) =
      extClassLF (D.extensionBaseChange (R' := R') X) := rfl

/-- Scalar extension of an endomorphism of the representing vector group,
transported through `V(N)_{R'} ≅ V(R' ⊗_R N)`. -/
noncomputable def endomorphismBaseChange
    (D : RelativeH1ProjectiveModuleDatum A)
    (φ : LocallyFreeVectorGroupHom D.K D.K) :
    LocallyFreeVectorGroupHom
      (D.baseChangedK (R' := R')) (D.baseChangedK (R' := R')) :=
  (D.representingGroupBaseChangeIso (R' := R')).symm.toGroupSchemeHomOver.comp
    ((φ.baseChangeHom (ModuleVectorGroup.specAlg R R')).comp
      (D.representingGroupBaseChangeIso (R' := R')).toGroupSchemeHomOver)

@[simp] theorem endomorphismBaseChange_id
    (D : RelativeH1ProjectiveModuleDatum A) :
    D.endomorphismBaseChange (R' := R') D.K.idHom =
      (D.baseChangedK (R' := R')).idHom := by
  rw [endomorphismBaseChange, baseChangeHom_id,
    GroupSchemeHomOver.id_comp]
  apply GroupSchemeHomOver.ext_toHom
  simp [GroupSchemeHomOver.comp, GroupSchemeHomOver.id,
    GroupSchemeIsoOver.symm]

/-- The scalar-extension map sends the source identity/universal class to the
class of the actual scalar-extended universal extension. -/
theorem extClassBaseChange_universalClass
    (D : RelativeH1ProjectiveModuleDatum A) :
    D.extClassBaseChange (R' := R') D.representation.universalClass =
      extClassLF (D.extensionBaseChange (R' := R') D.universalExtension) := by
  rw [← D.representation.extClassLF_universalExtension]
  exact D.extClassBaseChange_mk (R' := R') D.universalExtension

/-- **The coherent `Ext¹` base-change square at the representing object.**

This is the source-shaped Mazur--Messing compatibility: classification and
scalar extension commute for every endomorphism of the representing vector
group.  The universal-class equation is its identity specialization, rather
than an independent comparison premise. -/
def ExtClassCoherentBaseChange
    (D : RelativeH1ProjectiveModuleDatum A)
    (H' : VectorExtensionPushoutRepresentabilityLocallyFree
      (A.baseChange (ModuleVectorGroup.specAlg R R')))
    (Θ' : ExtVecNaturalRepresentationLF
      (A.baseChange (ModuleVectorGroup.specAlg R R')) H'
      (D.baseChangedK (R' := R'))) : Prop :=
  ∀ φ : LocallyFreeVectorGroupHom D.K D.K,
    D.extClassBaseChange (R' := R') (D.representation.classify D.K φ) =
      Θ'.classify (D.baseChangedK (R' := R'))
        (D.endomorphismBaseChange (R' := R') φ)

/-- Coherent base change carries the identity class to the identity class. -/
theorem extClassBaseChange_universalClass_eq
    (D : RelativeH1ProjectiveModuleDatum A)
    (H' : VectorExtensionPushoutRepresentabilityLocallyFree
      (A.baseChange (ModuleVectorGroup.specAlg R R')))
    (Θ' : ExtVecNaturalRepresentationLF
      (A.baseChange (ModuleVectorGroup.specAlg R R')) H'
      (D.baseChangedK (R' := R')))
    (hcoh : D.ExtClassCoherentBaseChange (R' := R') H' Θ') :
    D.extClassBaseChange (R' := R') D.representation.universalClass =
      Θ'.universalClass := by
  simpa [ExtVecNaturalRepresentationLF.universalClass] using! hcoh D.K.idHom

/-- **The actual kernel comparison after scalar extension.**

The kernel of the universal extension is identified with `V(N)` by the
classification datum.  Base-changing that identification and composing with
the symmetric-algebra comparison `V(N)_{R'} ≅ V(R' ⊗_R N)` gives an
actual isomorphism to the vector group of the base-changed finite projective
module. -/
noncomputable def universalExtensionKernelBaseChangeIso
    (D : RelativeH1ProjectiveModuleDatum A) :
    GroupSchemeIsoOver
      (D.universalExtension.ker.baseChange (ModuleVectorGroup.specAlg R R'))
      (D.baseChangedK (R' := R')).toGroup :=
  D.extensionKernelBaseChangeIso (R' := R') D.universalExtension

/-- **The base-changed universal kernel is a finite locally free vector
group.**

This discharges the auxiliary kernel hypothesis in scalar base change of the
actual universal extension produced by a finite-projective relative-`H¹`
classification.  No iterated group-scheme pullback associator is needed: the
specific kernel is compared directly with `V(R' ⊗_R N)`. -/
theorem universalExtension_kernel_baseChange_isVectorGroupLocally
    (D : RelativeH1ProjectiveModuleDatum A) :
    IsVectorGroupLocally
      (D.universalExtension.ker.baseChange (ModuleVectorGroup.specAlg R R')) :=
  IsVectorGroupLocally.of_iso
    (D.universalExtensionKernelBaseChangeIso (R' := R'))
    (D.baseChangedK (R' := R')).isVectorGroupLocally

/-- **The universal extension supplied by the finite-projective `H¹` datum,
as an actual Messing extension after scalar extension.**

All fppf exactness and kernel clauses are inherited by
`MessingVectorExtension.baseChange`; the preceding theorem supplies its only
kernel-side input.  Preservation of universality is the remaining
Mazur--Messing coherent-base-change theorem. -/
noncomputable def universalExtensionBaseChange
    (D : RelativeH1ProjectiveModuleDatum A) :
    MessingVectorExtension (A.baseChange (ModuleVectorGroup.specAlg R R')) :=
  (D.extensionBaseChange (R' := R') D.universalExtension).toMessingVectorExtension

/-- The scalar-extended universal extension, with its kernel identified with
the concrete vector group `V(R' ⊗_R N)`. -/
noncomputable def universalExtensionByBaseChangedK
    (D : RelativeH1ProjectiveModuleDatum A) :
    VectorExtensionByGroup
      (A.baseChange (ModuleVectorGroup.specAlg R R'))
      (D.baseChangedK (R' := R')) :=
  D.extensionBaseChange (R' := R') D.universalExtension

/-- Equality of the actual scalar-extended identity class with a target
universal class transports the whole target representability theorem to the
scalar-extended source extension.

This uses the defining classifier itself: for every target vector group the
two classifying functions are literally equal after rewriting their fixed
extension class.  No choice of an isomorphism of total spaces and no
universality argument is needed. -/
theorem extVecRepresentationLocallyFree_universalExtensionBaseChange_of_extClass_eq
    (D : RelativeH1ProjectiveModuleDatum A)
    (H' : VectorExtensionPushoutRepresentabilityLocallyFree
      (A.baseChange (ModuleVectorGroup.specAlg R R')))
    (Θ' : ExtVecNaturalRepresentationLF
      (A.baseChange (ModuleVectorGroup.specAlg R R')) H'
      (D.baseChangedK (R' := R')))
    (hclass : extClassLF
        (D.universalExtensionByBaseChangedK (R' := R')) = Θ'.universalClass) :
    ExtVecRepresentationLocallyFree H'
      (D.universalExtensionByBaseChangedK (R' := R')) := by
  have hclass' : extClassLF
      (D.universalExtensionByBaseChangedK (R' := R')) =
      extClassLF Θ'.universalExtension :=
    hclass.trans Θ'.extClassLF_universalExtension.symm
  intro V
  simpa only [hclass'] using!
    Θ'.extVecRepresentationLocallyFree_universalExtension V

/-- **Coherent base change reduced to its Ext-class equation.**

Suppose coherent cohomology over `R'` supplies a natural representation of
the target extension functor by `V(R' ⊗_R N)`.  If scalar extension carries
the source universal class to the target identity class, then the actual
scalar-extended extension is universal.  This is the precise remaining
Mazur--Messing equation; fppf exactness, the kernel comparison, and the passage
from equality of classes to universality are all proved here. -/
theorem isUniversal_universalExtensionBaseChange_of_extClass_eq
    (D : RelativeH1ProjectiveModuleDatum A)
    (H' : VectorExtensionPushoutRepresentabilityLocallyFree
      (A.baseChange (ModuleVectorGroup.specAlg R R')))
    (Θ' : ExtVecNaturalRepresentationLF
      (A.baseChange (ModuleVectorGroup.specAlg R R')) H'
      (D.baseChangedK (R' := R')))
    (hAV' : AbelianToLocallyFreeVectorGroupHomZero
      (A.baseChange (ModuleVectorGroup.specAlg R R')))
    (hclass : extClassLF
        (D.universalExtensionByBaseChangedK (R' := R')) = Θ'.universalClass) :
    IsUniversalMessingVectorExtension
      (D.universalExtensionBaseChange (R' := R')) := by
  exact isUniversal_of_extVecRepresentationLocallyFree' H'
    (D.extVecRepresentationLocallyFree_universalExtensionBaseChange_of_extClass_eq
      H' Θ' hclass) hAV'

/-- **Coherent naturality implies preservation of universality.**

The source input is the naturality square for classification and scalar
extension.  Its identity specialization supplies the class equation consumed
by the preceding theorem. -/
theorem isUniversal_universalExtensionBaseChange_of_coherent
    (D : RelativeH1ProjectiveModuleDatum A)
    (H' : VectorExtensionPushoutRepresentabilityLocallyFree
      (A.baseChange (ModuleVectorGroup.specAlg R R')))
    (Θ' : ExtVecNaturalRepresentationLF
      (A.baseChange (ModuleVectorGroup.specAlg R R')) H'
      (D.baseChangedK (R' := R')))
    (hAV' : AbelianToLocallyFreeVectorGroupHomZero
      (A.baseChange (ModuleVectorGroup.specAlg R R')))
    (hcoh : D.ExtClassCoherentBaseChange (R' := R') H' Θ') :
    IsUniversalMessingVectorExtension
      (D.universalExtensionBaseChange (R' := R')) := by
  apply D.isUniversal_universalExtensionBaseChange_of_extClass_eq H' Θ' hAV'
  calc
    extClassLF (D.universalExtensionByBaseChangedK (R' := R')) =
        D.extClassBaseChange (R' := R') D.representation.universalClass :=
      (D.extClassBaseChange_universalClass (R' := R')).symm
    _ = Θ'.universalClass :=
      D.extClassBaseChange_universalClass_eq H' Θ' hcoh

end RelativeH1ProjectiveModuleDatum

/-! ## 2. The finite free datum is a specialization -/

namespace RelativeH1FreeModuleDatum

variable {A : CommGroupSchemeOver (Spec R)}

/-- **The finite free classification datum is a special case of the finite
projective one**: a module with a finite basis is finite and projective, and the
two constructed representing vector groups are the same object. -/
def toProjectiveDatum (D : RelativeH1FreeModuleDatum A) :
    RelativeH1ProjectiveModuleDatum A :=
  letI : Module.Free R D.N := Module.Free.of_basis D.basis
  letI : Module.Finite R D.N := Module.Finite.of_basis D.basis
  { pushouts := D.pushouts
    N := D.N
    representation := D.representation }

@[simp] theorem toProjectiveDatum_N (D : RelativeH1FreeModuleDatum A) :
    D.toProjectiveDatum.N = D.N := rfl

theorem toProjectiveDatum_K (D : RelativeH1FreeModuleDatum A) :
    D.toProjectiveDatum.K = D.K := rfl

end RelativeH1FreeModuleDatum

/-! ## 3. The abelian bridge -/

/-- **The explicit abelian-scheme UVE existence witness supplied by a
finite-projective relative-`H¹` classification.**

Naming the witness, rather than only a theorem returning the existential
proposition, keeps its chosen extension definitionally equal to
`D.universalExtension`. -/
def abelianSchemeUniversalVectorExtensionExistsFromH1ProjectiveModule
    (A : AbelianSchemeCore (Spec R))
    (D : RelativeH1ProjectiveModuleDatum A.toCommGroupSchemeOver)
    (hAV : AbelianToLocallyFreeVectorGroupHomZero
      A.toCommGroupSchemeOver) :
    AbelianSchemeUniversalVectorExtensionExists A :=
  ⟨D.universalExtension.toMessingVectorExtension,
    D.isUniversal_universalExtension hAV⟩

/-- **The abelian-scheme existence boundary, from a relative-`H¹` classification
whose representing object is the actual vector group of an actual finite
projective module** (proved, round M-CRYS 6G-R §6).

For an actual abelian scheme `A` over `Spec R`:

```text
finite projective module N with Hom(V(N), −) ≃ Ext(A, −)
+ Hom(A, V) = 0 for locally free vector groups V
⟹ AbelianSchemeUniversalVectorExtensionExists A.
```

The universal extension produced is the actual extension of `A` by the actual
vector group `V(N) = Spec Sym_R(N)` representing the universal class.  No global
basis of `N` occurs: `N` is an arbitrary finitely generated projective module,
which over an affine base is exactly a finite locally free `O_S`-module. -/
theorem abelianSchemeUniversalVectorExtensionExists_of_h1ProjectiveModule
    (A : AbelianSchemeCore (Spec R))
    (D : RelativeH1ProjectiveModuleDatum A.toCommGroupSchemeOver)
    (hAV : AbelianToLocallyFreeVectorGroupHomZero A.toCommGroupSchemeOver) :
    AbelianSchemeUniversalVectorExtensionExists A :=
  abelianSchemeUniversalVectorExtensionExistsFromH1ProjectiveModule A D hAV

/-- **Recover the finite-projective Ext¹ classification from an already
constructed universal vector extension.**

Suppose the actual kernel of a chosen abelian universal vector extension is
identified with the module vector group `V(N)` for a finite projective module
`N`, and contracted-product pushouts exist.  Then the universal property and
the proved short five lemma make pushing out that extension a bijection

`Hom(V(N), V) ≃ Ext(A,V)`

for every finite locally free vector group `V`.  The naturality of these
bijections is formal from composition of pushouts.  Thus a source
finite-projective relative-`H¹` representation is not an additional input once
the universal extension, its module-valued kernel, and pushouts are known. -/
noncomputable def relativeH1ProjectiveModuleDatumOfUniversalExtension
    (A : AbelianSchemeCore (Spec R))
    (h : AbelianSchemeUniversalVectorExtensionExists A)
    (pushouts : VectorExtensionPushoutRepresentabilityLocallyFree
      A.toCommGroupSchemeOver)
    (N : Type u) [AddCommGroup N] [Module R N]
    [Module.Finite R N] [Module.Projective R N]
    (kerIso : GroupSchemeIsoOver
      (universalVectorKernel A h) (VasiuICM.moduleVectorGroup R N)) :
    RelativeH1ProjectiveModuleDatum A.toCommGroupSchemeOver := by
  let K := VasiuICM.locallyFreeVectorGroupOfFiniteProjective R N
  let U : VectorExtensionByGroup A.toCommGroupSchemeOver K :=
    ⟨universalVectorExtension A h, kerIso⟩
  let hrep : ExtVecRepresentationLocallyFree pushouts U :=
    extVecRepresentationLocallyFree_of_isUniversal' pushouts
      (isUniversal_universalVectorExtension A h)
  exact
    { pushouts := pushouts
      N := N
      representation := ExtVecNaturalRepresentationLF.ofRepresentation pushouts hrep }

/-- **Recover the source finite-projective Ext¹ classification over a local
base from the universal extension and pushouts alone.**

The universal kernel is carried as a finite locally free vector group.  Over
`Spec R` for local `R`, the closed-point argument
`IsVectorGroupLocally.isVectorGroup_of_isLocalRing` makes it globally
isomorphic to some `𝔸(n; Spec R)`.  Taking the finite free module `R^n` and the
standard isomorphism `𝔸(n) ≅ V(R^n)` supplies the projective kernel
identification required by
`relativeH1ProjectiveModuleDatumOfUniversalExtension`.

Consequently neither a representing module nor an identification of the
universal kernel with its vector group is an independent input over the actual
Target-M local base. -/
noncomputable def relativeH1ProjectiveModuleDatumOfUniversalExtensionLocal
    [IsLocalRing R]
    (A : AbelianSchemeCore (Spec R))
    (h : AbelianSchemeUniversalVectorExtensionExists A)
    (pushouts : VectorExtensionPushoutRepresentabilityLocallyFree
      A.toCommGroupSchemeOver) :
    RelativeH1ProjectiveModuleDatum A.toCommGroupSchemeOver := by
  let hG :=
    (isVectorGroupLocally_universalVectorKernel A h).isVectorGroup_of_isLocalRing
  let n : Type u := Classical.choose hG
  let hn : Finite n := (Classical.choose_spec hG).1
  letI := hn
  let e : GroupSchemeIsoOver (universalVectorKernel A h)
      (VectorGroup.affineSpaceGroup n (Spec R)) :=
    Classical.choice (Classical.choose_spec hG).2
  letI : Fintype n := Fintype.ofFinite n
  let N := n → R
  let b : Module.Basis n R N := Pi.basisFun R n
  let kerIso : GroupSchemeIsoOver (universalVectorKernel A h)
      (VasiuICM.moduleVectorGroup R N) :=
    e.trans (VasiuICM.ModuleVectorGroup.affineSpaceGroupIso R N b)
  exact relativeH1ProjectiveModuleDatumOfUniversalExtension
    A h pushouts N kerIso

/-! ## 4. Comparison with the abelian-facing chosen extension -/

namespace RelativeH1ProjectiveModuleDatum

variable {A : AbelianSchemeCore (Spec R)}

variable {R' : CommRingCat.{u}} [Algebra R R']

/-- The target-base UVE existence witness furnished by the coherent
classification represented by the scalar-extended module vector group. -/
def abelianSchemeUniversalVectorExtensionExistsFromBaseChangedRepresentation
    (D : RelativeH1ProjectiveModuleDatum A.toCommGroupSchemeOver)
    (H' : VectorExtensionPushoutRepresentabilityLocallyFree
      (A.toCommGroupSchemeOver.baseChange
        (ModuleVectorGroup.specAlg R R')))
    (Θ' : ExtVecNaturalRepresentationLF
      (A.toCommGroupSchemeOver.baseChange
        (ModuleVectorGroup.specAlg R R')) H'
      (D.baseChangedK (R' := R')))
    (hAV' : AbelianToLocallyFreeVectorGroupHomZero
      (A.toCommGroupSchemeOver.baseChange
        (ModuleVectorGroup.specAlg R R'))) :
    AbelianSchemeUniversalVectorExtensionExists
      (A.baseChange (ModuleVectorGroup.specAlg R R')) :=
  ⟨Θ'.universalExtension.toMessingVectorExtension,
    isUniversal_of_extVecRepresentationLocallyFree' H'
      Θ'.extVecRepresentationLocallyFree_universalExtension hAV'⟩

/-- **The target UVE carried by the actual scalar-extended source
extension.**

This is the source-shaped coherent-base-change formulation: rather than
choosing an unrelated target classification and then identifying its identity
class, assert directly that the scalar extension of the source universal
extension represents target `Ext¹`.  The equivalence between representability
and Messing universality then supplies the target UVE witness. -/
def abelianSchemeUniversalVectorExtensionExistsFromBaseChangedExtRepresentation
    (D : RelativeH1ProjectiveModuleDatum A.toCommGroupSchemeOver)
    (H' : VectorExtensionPushoutRepresentabilityLocallyFree
      (A.toCommGroupSchemeOver.baseChange
        (ModuleVectorGroup.specAlg R R')))
    (hrep : ExtVecRepresentationLocallyFree H'
      (D.universalExtensionByBaseChangedK (R' := R')))
    (hAV' : AbelianToLocallyFreeVectorGroupHomZero
      (A.toCommGroupSchemeOver.baseChange
        (ModuleVectorGroup.specAlg R R'))) :
    AbelianSchemeUniversalVectorExtensionExists
      (A.baseChange (ModuleVectorGroup.specAlg R R')) :=
  ⟨D.universalExtensionBaseChange (R' := R'),
    isUniversal_of_extVecRepresentationLocallyFree' H' hrep hAV'⟩

/-- **The target UVE from representability by pushouts of the one
base-changed source extension.**

Unlike `abelianSchemeUniversalVectorExtensionExistsFromBaseChangedExtRepresentation`,
this theorem assumes no pushout operation for arbitrary target extensions.
The coherent theorem need only construct the pushouts of the scalar-extended
source identity extension and prove that their classes biject with kernel
maps. -/
def abelianSchemeUniversalVectorExtensionExistsFromFixedExtRepresentation
    (D : RelativeH1ProjectiveModuleDatum A.toCommGroupSchemeOver)
    (hrep : ExtVecRepresentationFromExtension
      (D.universalExtensionByBaseChangedK (R' := R')))
    (hAV' : AbelianToLocallyFreeVectorGroupHomZero
      (A.toCommGroupSchemeOver.baseChange
        (ModuleVectorGroup.specAlg R R'))) :
    AbelianSchemeUniversalVectorExtensionExists
      (A.baseChange (ModuleVectorGroup.specAlg R R')) :=
  ⟨D.universalExtensionBaseChange (R' := R'),
    isUniversal_of_extVecRepresentationFromExtension hrep hAV'⟩

/-- Compare the base change of any chosen source UVE with a target UVE once
the finite-projective relative-`H¹` extension remains universal after scalar
extension.  Uniqueness identifies the arbitrary source choice with the
relative-`H¹` construction. -/
theorem universalVectorExtensionBaseChange_of_h1ProjectiveModule_for
    (D : RelativeH1ProjectiveModuleDatum A.toCommGroupSchemeOver)
    (hAV : AbelianToLocallyFreeVectorGroupHomZero
      A.toCommGroupSchemeOver)
    (h : AbelianSchemeUniversalVectorExtensionExists A)
    (h' : AbelianSchemeUniversalVectorExtensionExists
      (A.baseChange (ModuleVectorGroup.specAlg R R')))
    (hbc : IsUniversalMessingVectorExtension
      (D.universalExtensionBaseChange (R' := R'))) :
    UniversalVectorExtensionBaseChangeStatement
      (CommRingCat.ofHom (algebraMap R R')) A h h' := by
  let eSource : GroupSchemeIsoOver
      (universalVectorExtension A h).E D.universalExtension.E :=
    universalTotalSpaceIso (isUniversal_universalVectorExtension A h)
      (D.isUniversal_universalExtension hAV)
  let eTarget : GroupSchemeIsoOver
      (D.universalExtensionBaseChange (R' := R')).E
      (universalVectorExtension
        (A.baseChange (ModuleVectorGroup.specAlg R R')) h').E :=
    universalTotalSpaceIso hbc
      (isUniversal_universalVectorExtension
        (A.baseChange (ModuleVectorGroup.specAlg R R')) h')
  exact ⟨(eSource.baseChangeIso (ModuleVectorGroup.specAlg R R')).trans eTarget⟩

/-- For the relative-`H¹` construction, the remaining universal-vector-
extension base-change theorem has exactly one substantive input: the
base-changed extension remains universal.  The kernel condition and the final
comparison isomorphism are both theorems. -/
theorem universalVectorExtensionBaseChange_of_h1ProjectiveModule
    (D : RelativeH1ProjectiveModuleDatum A.toCommGroupSchemeOver)
    (hAV : AbelianToLocallyFreeVectorGroupHomZero
      A.toCommGroupSchemeOver)
    (h' : AbelianSchemeUniversalVectorExtensionExists
      (A.baseChange (ModuleVectorGroup.specAlg R R')))
    (hbc : IsUniversalMessingVectorExtension
      (D.universalExtensionBaseChange (R' := R'))) :
    UniversalVectorExtensionBaseChangeStatement
      (CommRingCat.ofHom (algebraMap R R')) A
      (abelianSchemeUniversalVectorExtensionExistsFromH1ProjectiveModule
        A D hAV) h' :=
  D.universalVectorExtensionBaseChange_of_h1ProjectiveModule_for hAV
    (abelianSchemeUniversalVectorExtensionExistsFromH1ProjectiveModule
      A D hAV) h' hbc

/-- **Finite-projective coherent base change in its source-native form.**

If the actual scalar extension of the source identity extension represents
the target vector-extension functor, its universality, target UVE existence,
and the comparison with the source UVE are all consequences.  Thus no
independent target classification or equality with an arbitrarily chosen
target identity class is required. -/
theorem universalVectorExtensionBaseChange_of_targetExtRepresentation
    (D : RelativeH1ProjectiveModuleDatum A.toCommGroupSchemeOver)
    (hAV : AbelianToLocallyFreeVectorGroupHomZero
      A.toCommGroupSchemeOver)
    (H' : VectorExtensionPushoutRepresentabilityLocallyFree
      (A.toCommGroupSchemeOver.baseChange
        (ModuleVectorGroup.specAlg R R')))
    (hrep : ExtVecRepresentationLocallyFree H'
      (D.universalExtensionByBaseChangedK (R' := R')))
    (hAV' : AbelianToLocallyFreeVectorGroupHomZero
      (A.toCommGroupSchemeOver.baseChange
        (ModuleVectorGroup.specAlg R R'))) :
    UniversalVectorExtensionBaseChangeStatement
      (CommRingCat.ofHom (algebraMap R R')) A
      (abelianSchemeUniversalVectorExtensionExistsFromH1ProjectiveModule
        A D hAV)
      (D.abelianSchemeUniversalVectorExtensionExistsFromBaseChangedExtRepresentation
        H' hrep hAV') :=
  D.universalVectorExtensionBaseChange_of_h1ProjectiveModule hAV
    (D.abelianSchemeUniversalVectorExtensionExistsFromBaseChangedExtRepresentation
      H' hrep hAV')
    (isUniversal_of_extVecRepresentationLocallyFree' H' hrep hAV')

/-- **Coherent base change from the fixed-extension representation theorem.**

This is the production-strength weakening of
`universalVectorExtensionBaseChange_of_targetExtRepresentation`: target
pushouts are required only for the actual scalar extension of the source
universal extension. -/
theorem universalVectorExtensionBaseChange_of_fixedTargetExtRepresentation
    (D : RelativeH1ProjectiveModuleDatum A.toCommGroupSchemeOver)
    (hAV : AbelianToLocallyFreeVectorGroupHomZero
      A.toCommGroupSchemeOver)
    (hrep : ExtVecRepresentationFromExtension
      (D.universalExtensionByBaseChangedK (R' := R')))
    (hAV' : AbelianToLocallyFreeVectorGroupHomZero
      (A.toCommGroupSchemeOver.baseChange
        (ModuleVectorGroup.specAlg R R'))) :
    UniversalVectorExtensionBaseChangeStatement
      (CommRingCat.ofHom (algebraMap R R')) A
      (abelianSchemeUniversalVectorExtensionExistsFromH1ProjectiveModule
        A D hAV)
      (D.abelianSchemeUniversalVectorExtensionExistsFromFixedExtRepresentation
        hrep hAV') :=
  D.universalVectorExtensionBaseChange_of_h1ProjectiveModule hAV
    (D.abelianSchemeUniversalVectorExtensionExistsFromFixedExtRepresentation
      hrep hAV')
    (isUniversal_of_extVecRepresentationFromExtension hrep hAV')

/-- **The finite-projective coherent-base-change production theorem.**

Once coherent base change identifies the scalar extension of the source
identity class with the target identity class, both target UVE existence and
the canonical UVE comparison follow.  Thus `hclass` is the sole remaining
coherent-cohomological compatibility assertion on this route. -/
theorem universalVectorExtensionBaseChange_of_extClass_eq
    (D : RelativeH1ProjectiveModuleDatum A.toCommGroupSchemeOver)
    (hAV : AbelianToLocallyFreeVectorGroupHomZero
      A.toCommGroupSchemeOver)
    (H' : VectorExtensionPushoutRepresentabilityLocallyFree
      (A.toCommGroupSchemeOver.baseChange
        (ModuleVectorGroup.specAlg R R')))
    (Θ' : ExtVecNaturalRepresentationLF
      (A.toCommGroupSchemeOver.baseChange
        (ModuleVectorGroup.specAlg R R')) H'
      (D.baseChangedK (R' := R')))
    (hAV' : AbelianToLocallyFreeVectorGroupHomZero
      (A.toCommGroupSchemeOver.baseChange
        (ModuleVectorGroup.specAlg R R')))
    (hclass : extClassLF
        (D.universalExtensionByBaseChangedK (R' := R')) = Θ'.universalClass) :
    UniversalVectorExtensionBaseChangeStatement
      (CommRingCat.ofHom (algebraMap R R')) A
      (abelianSchemeUniversalVectorExtensionExistsFromH1ProjectiveModule
        A D hAV)
      (abelianSchemeUniversalVectorExtensionExistsFromBaseChangedRepresentation
        D H' Θ' hAV') :=
  D.universalVectorExtensionBaseChange_of_h1ProjectiveModule hAV
    (abelianSchemeUniversalVectorExtensionExistsFromBaseChangedRepresentation
      D H' Θ' hAV')
    (D.isUniversal_universalExtensionBaseChange_of_extClass_eq
      H' Θ' hAV' hclass)

/-- **Production UVE base change from the coherent `Ext¹` naturality
square.**  Target existence and the comparison isomorphism are derived; the
only source input is compatibility of the source and target classifications
with the scalar-extension map on actual extension classes. -/
theorem universalVectorExtensionBaseChange_of_coherent
    (D : RelativeH1ProjectiveModuleDatum A.toCommGroupSchemeOver)
    (hAV : AbelianToLocallyFreeVectorGroupHomZero
      A.toCommGroupSchemeOver)
    (H' : VectorExtensionPushoutRepresentabilityLocallyFree
      (A.toCommGroupSchemeOver.baseChange
        (ModuleVectorGroup.specAlg R R')))
    (Θ' : ExtVecNaturalRepresentationLF
      (A.toCommGroupSchemeOver.baseChange
        (ModuleVectorGroup.specAlg R R')) H'
      (D.baseChangedK (R' := R')))
    (hAV' : AbelianToLocallyFreeVectorGroupHomZero
      (A.toCommGroupSchemeOver.baseChange
        (ModuleVectorGroup.specAlg R R')))
    (hcoh : D.ExtClassCoherentBaseChange (R' := R') H' Θ') :
    UniversalVectorExtensionBaseChangeStatement
      (CommRingCat.ofHom (algebraMap R R')) A
      (abelianSchemeUniversalVectorExtensionExistsFromH1ProjectiveModule
        A D hAV)
      (abelianSchemeUniversalVectorExtensionExistsFromBaseChangedRepresentation
        D H' Θ' hAV') :=
  D.universalVectorExtensionBaseChange_of_h1ProjectiveModule hAV
    (abelianSchemeUniversalVectorExtensionExistsFromBaseChangedRepresentation
      D H' Θ' hAV')
    (D.isUniversal_universalExtensionBaseChange_of_coherent
      H' Θ' hAV' hcoh)

end RelativeH1ProjectiveModuleDatum

end Messing
end Dieudonne
end Va3

end
