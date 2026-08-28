import RequestProject.Crystalline.ModuleVectorGroupFree
import Mathlib.RingTheory.IsTensorProduct

/-!
# Base change of the vector group `V(M)`

Informal source references.

* Mazur–Messing, *Universal extensions and one dimensional crystalline
  cohomology*, LNM 370, I §1: the vector group `V(M)` of a finite locally free
  module, and its formation commuting with base change.
* W. Messing, LNM 264, I §1 (functor of points of `V(M)`).

For an `R`-algebra `R'` and a base change `jm : M → M'` of `R`-modules
(`IsBaseChange R' jm`, e.g. `M' = M ⊗_R R'` or a localization of `M`), the actual
group scheme `V(M) ×_{Spec R} Spec R'` is identified with `V(M')`.  Everything is
proved on the actual functor of points: a point of the base change over an
`R'`-scheme `Y` is an `R`-linear map `M → Γ(Y, O_Y)`, and such maps correspond
to `R'`-linear maps `M' → Γ(Y, O_Y)` by the universal property of the base
change.

## Main declarations

* `VasiuICM.ModuleVectorGroup.gammaOver_restrictBase` — restriction of scalars
  on the structure homomorphism of the global sections.
* `VasiuICM.ModuleVectorGroup.extPt`, `restrPt` — the two directions of the
  point comparison, with the uniqueness lemma `pts_ext_of_jm`.
* `VasiuICM.ModuleVectorGroup.baseChangeOverHom` — the actual comparison
  morphism of `Spec R'`-schemes `V(M) ×_{Spec R} Spec R' ⟶ V(M')`, with
  `isMonHom_baseChangeOverHom` (it is a homomorphism of group objects) and
  `isIso_baseChangeOverHom` (it is an isomorphism).
* `VasiuICM.ModuleVectorGroup.baseChangeIsoModule` — the actual isomorphism of
  group schemes `V(M) ×_{Spec R} Spec R' ≅ V(M')`.
* `VasiuICM.isVectorGroup_baseChange_moduleVectorGroup` — the base change of
  `V(M)` is a vector group as soon as `M'` is finite free.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

noncomputable section

namespace VasiuICM
namespace ModuleVectorGroup

variable {R R' : CommRingCat.{u}} [Algebra R R']
variable {M : Type u} [AddCommGroup M] [Module R M]
variable {M' : Type u} [AddCommGroup M'] [Module R M'] [Module R' M'] [IsScalarTower R R' M']

variable (R R') in
/-- The structural morphism `Spec R' ⟶ Spec R` of an `R`-algebra `R'`. -/
def specAlg : Spec R' ⟶ Spec R := Spec.map (CommRingCat.ofHom (algebraMap R R'))

variable (R) in
/-- An `R'`-scheme, read as an `R`-scheme. -/
def restrictBase (Y : Over (Spec R')) : Over (Spec R) := Over.mk (Y.hom ≫ specAlg R R')

@[simp] theorem restrictBase_left (Y : Over (Spec R')) : (restrictBase R Y).left = Y.left := rfl

@[simp] theorem restrictBase_hom (Y : Over (Spec R')) :
    (restrictBase R Y).hom = Y.hom ≫ specAlg R R' := rfl

/-- **Restriction of scalars on the structure homomorphism of the global
sections**: the `R`-algebra structure of `Γ(Y, O_Y)` for an `R'`-scheme `Y` is
the `R'`-algebra structure composed with `R → R'`. -/
theorem gammaOver_restrictBase (Y : Over (Spec R')) :
    gammaOver (restrictBase R Y) = CommRingCat.ofHom (algebraMap R R') ≫ gammaOver Y :=
  specHomEquiv_comp_specMap Y.hom (CommRingCat.ofHom (algebraMap R R'))

theorem gammaOver_restrictBase_apply (Y : Over (Spec R')) (r : R) :
    gammaOver (restrictBase R Y) r = gammaOver Y (algebraMap R R' r) :=
  congrArg (fun t : R ⟶ Γ(Y.left, ⊤) => t r) (gammaOver_restrictBase Y)

variable (R) in
/-- A morphism of `R'`-schemes, read as a morphism of `R`-schemes. -/
def restrictBaseHom {Y Z : Over (Spec R')} (f : Y ⟶ Z) : restrictBase R Y ⟶ restrictBase R Z :=
  Over.homMk f.left (by simp [restrictBase, ← Category.assoc, Over.w f])

@[simp] theorem restrictBaseHom_left {Y Z : Over (Spec R')} (f : Y ⟶ Z) :
    (restrictBaseHom R f).left = f.left := rfl

/-! ## 1. The comparison of points -/

section Points

variable (jm : M →ₗ[R] M')

/-- The `R'`-algebra structure of the global sections of an `R'`-scheme. -/
local instance gammaAlg' (Y : Over (Spec R')) : Algebra R' Γ(Y.left, ⊤) :=
  (gammaOver Y).hom.toAlgebra

/-- The `R`-algebra structure of the global sections, through the base. -/
local instance gammaAlg (Y : Over (Spec R')) : Algebra R Γ(Y.left, ⊤) :=
  ((gammaOver Y).hom.comp (algebraMap R R')).toAlgebra

local instance gammaTower (Y : Over (Spec R')) : IsScalarTower R R' Γ(Y.left, ⊤) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem algebraMap_gamma (Y : Over (Spec R')) (r : R) :
    algebraMap R Γ(Y.left, ⊤) r = gammaOver (restrictBase R Y) r :=
  (gammaOver_restrictBase_apply Y r).symm

/-- A point of `V(M')` over `Y`, read as an actual `R'`-linear map. -/
def ptsLinearAlg {Y : Over (Spec R')} (p : ↥(ptsSubgroup R' M' Y)) :
    M' →ₗ[R'] Γ(Y.left, ⊤) where
  toFun := p.1
  map_add' a b := by simp
  map_smul' r m := p.2 r m

/-- A point of `V(M)` over the restriction of `Y`, read as an actual `R`-linear
map into the global sections of `Y`. -/
def ptsLinearBase {Y : Over (Spec R')} (q : ↥(ptsSubgroup R M (restrictBase R Y))) :
    M →ₗ[R] Γ(Y.left, ⊤) where
  toFun := q.1
  map_add' a b := by simp
  map_smul' r m := by
    have h := q.2 r m
    rw [gammaOver_restrictBase_apply] at h
    exact h

/-- **Restriction of a point along `jm`**: an `R'`-linear map `M' → Γ(Y, O_Y)`
gives an `R`-linear map `M → Γ(Y, O_Y)`. -/
def restrPt {Y : Over (Spec R')} (p : ↥(ptsSubgroup R' M' Y)) :
    ↥(ptsSubgroup R M (restrictBase R Y)) := by
  refine ⟨p.1.comp jm.toAddMonoidHom, fun r m => ?_⟩
  have h1 : (r : R) • (jm m) = (algebraMap R R' r) • (jm m) := (algebraMap_smul R' r (jm m)).symm
  have h2 : p.1 (jm (r • m)) = gammaOver Y (algebraMap R R' r) * p.1 (jm m) := by
    rw [map_smul, h1, p.2]
  rw [gammaOver_restrictBase_apply]
  exact h2

@[simp] theorem restrPt_apply {Y : Over (Spec R')} (p : ↥(ptsSubgroup R' M' Y)) (m : M) :
    (restrPt jm p).1 m = p.1 (jm m) := rfl

theorem restrPt_zero {Y : Over (Spec R')} : restrPt jm (0 : ↥(ptsSubgroup R' M' Y)) = 0 :=
  Subtype.ext (AddMonoidHom.ext fun m => by rw [restrPt_apply]; rfl)

theorem restrPt_add {Y : Over (Spec R')} (p q : ↥(ptsSubgroup R' M' Y)) :
    restrPt jm (p + q) = restrPt jm p + restrPt jm q :=
  Subtype.ext (AddMonoidHom.ext fun _ => rfl)

/-- **Restriction of points is natural in the `R'`-scheme.** -/
theorem ptsPullback_restrPt {Y Z : Over (Spec R')} (u : Y ⟶ Z)
    (p : ↥(ptsSubgroup R' M' Z)) :
    ptsPullback (restrictBaseHom R u) (restrPt jm p) = restrPt jm (ptsPullback u p) :=
  Subtype.ext (AddMonoidHom.ext fun _ => rfl)

/-- **Two points of `V(M')` agreeing on `jm(M)` are equal** (the uniqueness half
of the universal property of the base change). -/
theorem pts_ext_of_jm (hbc : IsBaseChange R' jm) {Y : Over (Spec R')}
    {p q : ↥(ptsSubgroup R' M' Y)} (h : ∀ m : M, p.1 (jm m) = q.1 (jm m)) : p = q := by
  have hl := hbc.algHom_ext (ptsLinearAlg p) (ptsLinearAlg q) h
  exact Subtype.ext (AddMonoidHom.ext fun m => congrFun (congrArg DFunLike.coe hl) m)

/-- **Extension of a point along `jm`**: an `R`-linear map `M → Γ(Y, O_Y)`
extends uniquely to an `R'`-linear map `M' → Γ(Y, O_Y)`. -/
def extPt (hbc : IsBaseChange R' jm) {Y : Over (Spec R')}
    (q : ↥(ptsSubgroup R M (restrictBase R Y))) : ↥(ptsSubgroup R' M' Y) := by
  refine ⟨(hbc.lift (ptsLinearBase q)).toAddMonoidHom, ?_⟩
  intro r m
  show hbc.lift (ptsLinearBase q) (r • m) = gammaOver Y r * hbc.lift (ptsLinearBase q) m
  rw [map_smul]
  exact Algebra.smul_def (A := Γ(Y.left, ⊤)) r _

@[simp] theorem extPt_jm (hbc : IsBaseChange R' jm) {Y : Over (Spec R')}
    (q : ↥(ptsSubgroup R M (restrictBase R Y))) (m : M) :
    (extPt jm hbc q).1 (jm m) = q.1 m :=
  hbc.lift_eq (ptsLinearBase q) m

theorem restrPt_extPt (hbc : IsBaseChange R' jm) {Y : Over (Spec R')}
    (q : ↥(ptsSubgroup R M (restrictBase R Y))) : restrPt jm (extPt jm hbc q) = q := by
  refine Subtype.ext (AddMonoidHom.ext fun m => ?_)
  rw [restrPt_apply, extPt_jm]

theorem extPt_restrPt (hbc : IsBaseChange R' jm) {Y : Over (Spec R')}
    (p : ↥(ptsSubgroup R' M' Y)) : extPt jm hbc (restrPt jm p) = p :=
  pts_ext_of_jm jm hbc fun m => by rw [extPt_jm, restrPt_apply]

theorem extPt_zero (hbc : IsBaseChange R' jm) {Y : Over (Spec R')} :
    extPt jm hbc (0 : ↥(ptsSubgroup R M (restrictBase R Y))) = 0 :=
  pts_ext_of_jm jm hbc fun m => by rw [extPt_jm]; rfl

theorem extPt_add (hbc : IsBaseChange R' jm) {Y : Over (Spec R')}
    (p q : ↥(ptsSubgroup R M (restrictBase R Y))) :
    extPt jm hbc (p + q) = extPt jm hbc p + extPt jm hbc q :=
  pts_ext_of_jm jm hbc fun m => by
    rw [extPt_jm]
    show p.1 m + q.1 m = (extPt jm hbc p).1 (jm m) + (extPt jm hbc q).1 (jm m)
    rw [extPt_jm, extPt_jm]

theorem ptsPullback_extPt (hbc : IsBaseChange R' jm) {Y Z : Over (Spec R')} (f : Y ⟶ Z)
    (q : ↥(ptsSubgroup R M (restrictBase R Z))) :
    ptsPullback f (extPt jm hbc q) = extPt jm hbc (ptsPullback (restrictBaseHom R f) q) := by
  refine pts_ext_of_jm jm hbc fun m => ?_
  rw [ptsPullback_apply, extPt_jm, extPt_jm, ptsPullback_apply]
  rfl

end Points

/-! ## 2. The actual isomorphism of group schemes `V(M) ×_{Spec R} Spec R' ≅ V(M')` -/

section BaseChangeIso

variable (jm : M →ₗ[R] M')

variable (R R' M) in
/-- The actual base change `V(M) ×_{Spec R} Spec R'`, as an object of the
category of `Spec R'`-schemes. -/
abbrev bcOver : Over (Spec R') := ((moduleVectorGroup R M).baseChange (specAlg R R')).overObj

variable (R R' M) in
/-- The first projection `V(M) ×_{Spec R} Spec R' ⟶ V(M)`, as a morphism of
`Spec R`-schemes. -/
def bcFst : restrictBase R (bcOver R R' M) ⟶ vgOver R M :=
  Over.homMk (pullback.fst (moduleVectorGroup R M).hom (specAlg R R')) pullback.condition

variable (R R' M) in
@[simp] theorem bcFst_left :
    (bcFst R R' M).left = pullback.fst (moduleVectorGroup R M).hom (specAlg R R') := rfl

/-- **The comparison morphism `V(M) ×_{Spec R} Spec R' ⟶ V(M')`**: the point of
`V(M')` extending, along the base change `jm`, the tautological point of `V(M)`
given by the first projection. -/
def baseChangeOverHom (hbc : IsBaseChange R' jm) : bcOver R R' M ⟶ vgOver R' M' :=
  ofPts (extPt jm hbc (toPts (bcFst R R' M)))

/-- The comparison morphism `V(M') ⟶ V(M)` over `Spec R`, given by restricting
the tautological point of `V(M')` along `jm`. -/
def bcCompHom : restrictBase R (vgOver R' M') ⟶ vgOver R M :=
  ofPts (restrPt jm (tautPt (R := R') (M := M')))

/-- **The inverse comparison morphism `V(M') ⟶ V(M) ×_{Spec R} Spec R'`**, given
by its two components. -/
def baseChangeOverInv : vgOver R' M' ⟶ bcOver R R' M :=
  Over.homMk (pullback.lift (bcCompHom jm).left (vgStruct R' M') (Over.w (bcCompHom jm)))
    (pullback.lift_snd _ _ _)

theorem baseChangeOverInv_left :
    (baseChangeOverInv (R := R) (M := M) jm).left
      = pullback.lift (bcCompHom jm).left (vgStruct R' M') (Over.w (bcCompHom jm)) := rfl

@[simp] theorem baseChangeOverInv_left_fst :
    (baseChangeOverInv (R := R) (M := M) jm).left
        ≫ pullback.fst (moduleVectorGroup R M).hom (specAlg R R')
      = (bcCompHom jm).left :=
  pullback.lift_fst _ _ _

@[simp] theorem baseChangeOverInv_left_snd :
    (baseChangeOverInv (R := R) (M := M) jm).left
        ≫ pullback.snd (moduleVectorGroup R M).hom (specAlg R R')
      = vgStruct R' M' :=
  pullback.lift_snd _ _ _

theorem restrictBaseHom_baseChangeOverInv_comp_bcFst :
    restrictBaseHom R (baseChangeOverInv (R := R) (M := M) jm) ≫ bcFst R R' M = bcCompHom jm := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left]
  exact pullback.lift_fst _ _ _

theorem baseChangeOverInv_comp_baseChangeOverHom (hbc : IsBaseChange R' jm) :
    baseChangeOverInv (R := R) (M := M) jm ≫ baseChangeOverHom jm hbc = 𝟙 (vgOver R' M') := by
  apply (ptsEquiv (vgOver R' M')).injective
  show toPts (baseChangeOverInv jm ≫ baseChangeOverHom jm hbc) = toPts (𝟙 (vgOver R' M'))
  rw [toPts_comp, baseChangeOverHom, toPts_ofPts, ptsPullback_extPt, ← toPts_comp,
    restrictBaseHom_baseChangeOverInv_comp_bcFst, bcCompHom, toPts_ofPts, extPt_restrPt]

theorem restrictBaseHom_baseChangeOverHom_comp_bcCompHom (hbc : IsBaseChange R' jm) :
    restrictBaseHom R (baseChangeOverHom jm hbc) ≫ bcCompHom jm = bcFst R R' M := by
  apply (ptsEquiv (restrictBase R (bcOver R R' M))).injective
  show toPts (restrictBaseHom R (baseChangeOverHom jm hbc) ≫ bcCompHom jm)
      = toPts (bcFst R R' M)
  rw [toPts_comp, bcCompHom, toPts_ofPts, ptsPullback_restrPt, ← toPts_comp, Category.comp_id,
    baseChangeOverHom, toPts_ofPts, restrPt_extPt]

theorem baseChangeOverHom_comp_baseChangeOverInv (hbc : IsBaseChange R' jm) :
    baseChangeOverHom jm hbc ≫ baseChangeOverInv (R := R) (M := M) jm = 𝟙 (bcOver R R' M) := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, Over.id_left]
  apply pullback.hom_ext
  · have h2 := congrArg CommaMorphism.left
      (restrictBaseHom_baseChangeOverHom_comp_bcCompHom jm hbc)
    rw [Over.comp_left, restrictBaseHom_left] at h2
    rw [Category.assoc, baseChangeOverInv_left_fst, h2, bcFst_left, Category.id_comp]
  · have hw := Over.w (baseChangeOverHom jm hbc)
    rw [Category.assoc, baseChangeOverInv_left_snd]
    exact hw.trans (Category.id_comp _).symm

theorem isIso_baseChangeOverHom (hbc : IsBaseChange R' jm) :
    IsIso (baseChangeOverHom jm hbc) :=
  ⟨baseChangeOverInv jm, baseChangeOverHom_comp_baseChangeOverInv jm hbc,
    baseChangeOverInv_comp_baseChangeOverHom jm hbc⟩

/-! ### The comparison morphism is a homomorphism of group objects -/

theorem restrictBaseHom_one_comp_bcFst :
    restrictBaseHom R (η[bcOver R R' M]) ≫ bcFst R R' M
      = (1 : restrictBase R (𝟙_ (Over (Spec R'))) ⟶ vgOver R M) := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, restrictBaseHom_left, bcFst_left,
    _root_.CategoryTheory.Hom.one_def, Over.comp_left]
  show ((moduleVectorGroup R M).baseChange (specAlg R R')).one
      ≫ pullback.fst (moduleVectorGroup R M).hom (specAlg R R')
    = (𝟙 (Spec R') ≫ specAlg R R') ≫ (moduleVectorGroup R M).one
  rw [CommGroupSchemeOver.baseChange_one_comp_fst, Category.id_comp]

theorem restrictBaseHom_mul_comp_bcFst :
    restrictBaseHom R (μ[bcOver R R' M]) ≫ bcFst R R' M
      = (restrictBaseHom R (CartesianMonoidalCategory.fst (bcOver R R' M) (bcOver R R' M))
            ≫ bcFst R R' M)
        * (restrictBaseHom R (CartesianMonoidalCategory.snd (bcOver R R' M) (bcOver R R' M))
            ≫ bcFst R R' M) := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, restrictBaseHom_left, bcFst_left,
    _root_.CategoryTheory.Hom.mul_def, Over.comp_left, Over.lift_left]
  show ((moduleVectorGroup R M).baseChange (specAlg R R')).mul
      ≫ pullback.fst (moduleVectorGroup R M).hom (specAlg R R') = _
  rw [CommGroupSchemeOver.baseChange_mul_comp_fst]
  congr 1

/-- The point of `V(M')` attached to a morphism into the base change. -/
theorem toPts_comp_baseChangeOverHom (hbc : IsBaseChange R' jm) {Y : Over (Spec R')}
    (u : Y ⟶ bcOver R R' M) :
    toPts (u ≫ baseChangeOverHom jm hbc)
      = extPt jm hbc (toPts (restrictBaseHom R u ≫ bcFst R R' M)) := by
  rw [toPts_comp, baseChangeOverHom, toPts_ofPts, ptsPullback_extPt, ← toPts_comp]

set_option maxHeartbeats 1000000 in
instance isMonHom_baseChangeOverHom (hbc : IsBaseChange R' jm) :
    IsMonHom (baseChangeOverHom jm hbc) where
  one_hom := by
    apply (ptsEquiv (𝟙_ (Over (Spec R')))).injective
    show toPts (η[bcOver R R' M] ≫ baseChangeOverHom jm hbc) = toPts η[vgOver R' M']
    have hone : η[vgOver R' M'] = (1 : 𝟙_ (Over (Spec R')) ⟶ vgOver R' M') := by
      rw [_root_.CategoryTheory.Hom.one_def,
        toUnit_unique (toUnit (𝟙_ (Over (Spec R')))) (𝟙 _), Category.id_comp]
    rw [hone, toPts_one, toPts_comp_baseChangeOverHom, restrictBaseHom_one_comp_bcFst,
      toPts_one, extPt_zero]
  mul_hom := by
    apply (ptsEquiv (bcOver R R' M ⊗ bcOver R R' M)).injective
    show toPts (μ[bcOver R R' M] ≫ baseChangeOverHom jm hbc)
      = toPts ((baseChangeOverHom jm hbc ⊗ₘ baseChangeOverHom jm hbc) ≫ μ[vgOver R' M'])
    have hmul : (baseChangeOverHom jm hbc ⊗ₘ baseChangeOverHom jm hbc) ≫ μ[vgOver R' M']
        = (CartesianMonoidalCategory.fst _ _ ≫ baseChangeOverHom jm hbc)
          * (CartesianMonoidalCategory.snd _ _ ≫ baseChangeOverHom jm hbc) := by
      rw [_root_.CategoryTheory.Hom.mul_def, lift_fst_comp_snd_comp]
    rw [hmul, toPts_mul, toPts_comp_baseChangeOverHom, toPts_comp_baseChangeOverHom,
      toPts_comp_baseChangeOverHom, restrictBaseHom_mul_comp_bcFst, toPts_mul, extPt_add]

/-- **Base change of the vector group of a module** (Mazur–Messing I §1: the
formation of `V(M)` commutes with base change).

For an `R`-algebra `R'` and an actual base change `jm : M → M'` of `R`-modules,
this is the actual isomorphism of commutative group schemes over `Spec R'`

```text
V(M) ×_{Spec R} Spec R'  ≅  V(M')
```

with an actual morphism of schemes, an actual inverse (`baseChangeOverInv`) and
actual compatibility with the two group laws
(`isMonHom_baseChangeOverHom`). -/
def baseChangeIsoModule (hbc : IsBaseChange R' jm) :
    GroupSchemeIsoOver ((moduleVectorGroup R M).baseChange (specAlg R R'))
      (moduleVectorGroup R' M') where
  toGroupSchemeHomOver :=
    letI := isMonHom_baseChangeOverHom jm hbc
    GroupSchemeHomOver.ofOverHom (baseChangeOverHom jm hbc)
  isIso_toHom := by
    refine ⟨(baseChangeOverInv (R := R) (M := M) jm).left, ?_, ?_⟩
    · have h := congrArg CommaMorphism.left (baseChangeOverHom_comp_baseChangeOverInv jm hbc)
      rwa [Over.comp_left, Over.id_left] at h
    · have h := congrArg CommaMorphism.left (baseChangeOverInv_comp_baseChangeOverHom jm hbc)
      rwa [Over.comp_left, Over.id_left] at h

end BaseChangeIso

end ModuleVectorGroup

/-- **The base change of `V(M)` is a vector group as soon as the base-changed
module `M'` is finite free** (Mazur–Messing I §1). -/
theorem isVectorGroup_baseChange_moduleVectorGroup {R R' : CommRingCat.{u}} [Algebra R R']
    {M : Type u} [AddCommGroup M] [Module R M]
    {M' : Type u} [AddCommGroup M'] [Module R M'] [Module R' M'] [IsScalarTower R R' M']
    {jm : M →ₗ[R] M'} (hbc : IsBaseChange R' jm)
    {n : Type u} [Fintype n] (b : Module.Basis n R' M') :
    IsVectorGroup ((moduleVectorGroup R M).baseChange (ModuleVectorGroup.specAlg R R')) :=
  ⟨n, inferInstance,
    ⟨(ModuleVectorGroup.baseChangeIsoModule jm hbc).trans
      (ModuleVectorGroup.affineSpaceGroupIso R' M' b).symm⟩⟩

end VasiuICM

end
