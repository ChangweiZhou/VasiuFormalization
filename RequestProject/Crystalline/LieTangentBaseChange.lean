import RequestProject.Crystalline.LieTangent

/-!
# Base change of the intrinsic Lie algebra

Informal source references.

* Vasiu, `Va3_src/Va3_2003.tex`, §5.2.2 and §5.3: the crystal `M` is evaluated
  at several bases (`R_e`, `V_0`, `V`), and passing from one to another is base
  change of `Lie(E(A))`.
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264,
  Ch. I: `Lie` commutes with base change for smooth group schemes.  Flatness
  and finite presentation alone are not sufficient (for example `mu_p` over
  `Z`).

## What this file does (round M-CRYS 5D, §7)

For an actual ring map `φ : R ⟶ R'` and an actual commutative group scheme `G`
over `Spec R` it constructs the **natural comparison map**

```text
Va3.Lie.lieTangentBaseChange φ G :
  LieTangent R G  →ₛₗ[φ]  LieTangent R' (G ×_{Spec R} Spec R')
```

an actual `φ`-semilinear map obtained by transporting a dual-number point along

* the ring map `R[ε] ⟶ R'[ε]` induced by `φ` (`Va3.Lie.dnumMap`), and
* the base-change functor `Over.pullback (Spec φ)`, which is monoidal and hence
  carries the group law of `G` to the group law of `G_{R'}`.

No affineness, smoothness or flatness hypothesis is used to build the map: it
exists for every commutative group scheme.

The exact statement whose proof would upgrade the comparison map to an
isomorphism is isolated as

```text
Va3.Lie.LieTangentIsBaseChangeStatement φ G
```

which says (`Mathlib.RingTheory.IsTensorProduct.IsBaseChange`) that the map
exhibits `LieTangent R' G_{R'}` as `R' ⊗_R LieTangent R G`.  It is *not* proved
here, but it **is** proved in
`RequestProject/Crystalline/LieChartBaseChange.lean` for a smooth group scheme
over a local principal ideal domain with local target
(`Va3.Lie.AffineIdentityChart.lieTangentIsBaseChange`).  For the production Messing total space, flatness and local finite
presentation are proved by
`MessingVectorExtension.totalSpace_flat_and_locallyOfFinitePresentation`, and
smoothness holds fppf-locally by its vector-group torsor description.  The
remaining geometric step is descent of that smoothness; after it, the
cotangent/base-change theorem must be identified with this comparison map.

## Main declarations

* `Va3.Lie.dnumMap`, `Va3.Lie.dnum2Map` — the dual-number rings are functorial
  in the base ring.
* `Va3.Lie.bcTangent` — base change of an individual tangent vector.
* `Va3.Lie.lieTangentBaseChange` — the semilinear comparison map.
* `Va3.Lie.LieTangentIsBaseChangeStatement` — the isolated theorem.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open VasiuICM
open scoped MonObj Obj

noncomputable section

namespace Va3
namespace Lie

variable {R R' : CommRingCat.{u}}

/-! ## 1. Functoriality of the dual-number rings in the base ring -/

/-- **`R[ε] ⟶ R'[ε]`, the dual numbers as a functor of the base ring.** -/
def dnumMap (phi : R ⟶ R') : dnum R ⟶ dnum R' :=
  CommRingCat.ofHom
    { toFun := fun x => ((phi x.fst, phi x.snd) : TrivSqZeroExt R' R')
      map_one' := by ext <;> simp
      map_mul' := by
        intro x y
        ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, mul_comm]
      map_zero' := by ext <;> simp
      map_add' := by intro x y; ext <;> simp }

/-- **`R[ε₁, ε₂] ⟶ R'[ε₁, ε₂]`.** -/
def dnum2Map (phi : R ⟶ R') : dnum2 R ⟶ dnum2 R' :=
  CommRingCat.ofHom
    { toFun := fun x => ((phi x.fst, (phi x.snd.1, phi x.snd.2)) : TrivSqZeroExt R' (R' × R'))
      map_one' := by ext <;> simp
      map_mul' := by
        intro x y
        ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, mul_comm]
      map_zero' := by ext <;> simp
      map_add' := by intro x y; ext <;> simp }

lemma dInl_dnumMap (phi : R ⟶ R') : dInl R ≫ dnumMap phi = phi ≫ dInl R' := by
  ext x <;> simp [dInl, dnumMap, TrivSqZeroExt.algebraMap_eq_inl]

lemma dInl2_dnum2Map (phi : R ⟶ R') : dInl2 R ≫ dnum2Map phi = phi ≫ dInl2 R' := by
  ext x <;> simp [dInl2, dnum2Map, TrivSqZeroExt.algebraMap_eq_inl]

lemma dnumMap_dFst (phi : R ⟶ R') : dnumMap phi ≫ dFst R' = dFst R ≫ phi := by
  ext x <;> simp [dFst, dnumMap, TrivSqZeroExt.algebraMap_eq_inl]

lemma dnumMap_dmap12_lDiag (phi : R ⟶ R') :
    dnumMap phi ≫ dmap12 R' (lDiag R') = dmap12 R (lDiag R) ≫ dnum2Map phi := by
  ext x <;> simp [dmap12, lDiag, dnumMap, dnum2Map, TrivSqZeroExt.algebraMap_eq_inl]

lemma dnumMap_dmap12_inl (phi : R ⟶ R') :
    dnumMap phi ≫ dmap12 R' (LinearMap.inl R' R' R')
      = dmap12 R (LinearMap.inl R R R) ≫ dnum2Map phi := by
  ext x <;> simp [dmap12, dnumMap, dnum2Map, TrivSqZeroExt.algebraMap_eq_inl]

lemma dnumMap_dmap12_inr (phi : R ⟶ R') :
    dnumMap phi ≫ dmap12 R' (LinearMap.inr R' R' R')
      = dmap12 R (LinearMap.inr R R R) ≫ dnum2Map phi := by
  ext x <;> simp [dmap12, dnumMap, dnum2Map, TrivSqZeroExt.algebraMap_eq_inl]

lemma dnumMap_dmap11_lScale (phi : R ⟶ R') (r : R) :
    dnumMap phi ≫ dmap11 R' (lScale R' (phi r)) = dmap11 R (lScale R r) ≫ dnumMap phi := by
  ext x <;> simp [dmap11, lScale, dnumMap, TrivSqZeroExt.algebraMap_eq_inl]

/-! ## 2. The base-change functor and the dual-number points -/

variable (phi : R ⟶ R')

/-- The base-change functor `Over (Spec R) ⥤ Over (Spec R')` along `Spec φ`.
It is monoidal, which is what transports the group law. -/
abbrev bcFunctor : Over (Spec R) ⥤ Over (Spec R') := Over.pullback (Spec.map phi)

/-- The comparison `Spec R'[ε] ⟶ Spec R[ε] ×_{Spec R} Spec R'` coming from
`R[ε] ⟶ R'[ε]`.  (It is in fact an isomorphism, `R[ε] ⊗_R R' = R'[ε]`, but only
the morphism is needed to construct the comparison map.) -/
def bcPt : dPt R' ⟶ (bcFunctor phi).obj (dPt R) :=
  Over.homMk
    (pullback.lift (Spec.map (dnumMap phi)) (Spec.map (dInl R'))
      (by rw [dPt_hom, ← Spec.map_comp, ← Spec.map_comp, dInl_dnumMap]))
    (by simp)

/-- The two-variable version of `bcPt`. -/
def bcPt2 : dPt2 R' ⟶ (bcFunctor phi).obj (dPt2 R) :=
  Over.homMk
    (pullback.lift (Spec.map (dnum2Map phi)) (Spec.map (dInl2 R'))
      (by rw [dPt2_hom, ← Spec.map_comp, ← Spec.map_comp, dInl2_dnum2Map]))
    (by simp)

/-- The comparison for the unit object, `Spec R' ⟶ Spec R ×_{Spec R} Spec R'`. -/
def bcUnit : 𝟙_ (Over (Spec R')) ⟶ (bcFunctor phi).obj (𝟙_ (Over (Spec R))) :=
  Over.homMk (pullback.lift (Spec.map phi) (𝟙 (Spec R')) (by simp)) (by simp)

lemma bcPt_left_fst :
    (bcPt phi).left ≫ pullback.fst (dPt R).hom (Spec.map phi) = Spec.map (dnumMap phi) :=
  pullback.lift_fst _ _ _

lemma bcPt_left_snd :
    (bcPt phi).left ≫ pullback.snd (dPt R).hom (Spec.map phi) = Spec.map (dInl R') :=
  pullback.lift_snd _ _ _

lemma bcPt2_left_fst :
    (bcPt2 phi).left ≫ pullback.fst (dPt2 R).hom (Spec.map phi) = Spec.map (dnum2Map phi) :=
  pullback.lift_fst _ _ _

lemma bcPt2_left_snd :
    (bcPt2 phi).left ≫ pullback.snd (dPt2 R).hom (Spec.map phi) = Spec.map (dInl2 R') :=
  pullback.lift_snd _ _ _

lemma bcUnit_left_fst :
    (bcUnit phi).left ≫ pullback.fst (𝟙_ (Over (Spec R))).hom (Spec.map phi) = Spec.map phi :=
  pullback.lift_fst _ _ _

lemma bcUnit_left_snd :
    (bcUnit phi).left ≫ pullback.snd (𝟙_ (Over (Spec R))).hom (Spec.map phi) = 𝟙 (Spec R') :=
  pullback.lift_snd _ _ _

/-! ### How the base-change functor acts on the two projections -/

lemma bcFunctor_map_left_fst {X Y : Over (Spec R)} (h : X ⟶ Y) :
    ((bcFunctor phi).map h).left ≫ pullback.fst Y.hom (Spec.map phi)
      = pullback.fst X.hom (Spec.map phi) ≫ h.left := by
  simp [Over.pullback]

lemma bcFunctor_map_left_snd {X Y : Over (Spec R)} (h : X ⟶ Y) :
    ((bcFunctor phi).map h).left ≫ pullback.snd Y.hom (Spec.map phi)
      = pullback.snd X.hom (Spec.map phi) := by
  simp [Over.pullback]

/-! ### The two coordinates of a base-changed morphism -/

lemma comp_bcPt_fst {T : Over (Spec R')} (m : T ⟶ dPt R') :
    (m ≫ bcPt phi).left ≫ pullback.fst (dPt R).hom (Spec.map phi)
      = m.left ≫ Spec.map (dnumMap phi) := by
  rw [Over.comp_left, Category.assoc, bcPt_left_fst]

lemma comp_bcPt_snd {T : Over (Spec R')} (m : T ⟶ dPt R') :
    (m ≫ bcPt phi).left ≫ pullback.snd (dPt R).hom (Spec.map phi)
      = m.left ≫ Spec.map (dInl R') := by
  rw [Over.comp_left, Category.assoc, bcPt_left_snd]

lemma bcPt_comp_map_fst {X : Over (Spec R)} (h : dPt R ⟶ X) :
    (bcPt phi ≫ (bcFunctor phi).map h).left ≫ pullback.fst X.hom (Spec.map phi)
      = Spec.map (dnumMap phi) ≫ h.left := by
  rw [Over.comp_left, Category.assoc, bcFunctor_map_left_fst, ← Category.assoc, bcPt_left_fst]

lemma bcPt_comp_map_snd {X : Over (Spec R)} (h : dPt R ⟶ X) :
    (bcPt phi ≫ (bcFunctor phi).map h).left ≫ pullback.snd X.hom (Spec.map phi)
      = Spec.map (dInl R') := by
  rw [Over.comp_left, Category.assoc, bcFunctor_map_left_snd, bcPt_left_snd]

lemma bcPt2_comp_map_fst {X : Over (Spec R)} (h : dPt2 R ⟶ X) :
    (bcPt2 phi ≫ (bcFunctor phi).map h).left ≫ pullback.fst X.hom (Spec.map phi)
      = Spec.map (dnum2Map phi) ≫ h.left := by
  rw [Over.comp_left, Category.assoc, bcFunctor_map_left_fst, ← Category.assoc, bcPt2_left_fst]

lemma bcPt2_comp_map_snd {X : Over (Spec R)} (h : dPt2 R ⟶ X) :
    (bcPt2 phi ≫ (bcFunctor phi).map h).left ≫ pullback.snd X.hom (Spec.map phi)
      = Spec.map (dInl2 R') := by
  rw [Over.comp_left, Category.assoc, bcFunctor_map_left_snd, bcPt2_left_snd]

lemma bcUnit_comp_map_fst {X : Over (Spec R)} (h : 𝟙_ (Over (Spec R)) ⟶ X) :
    (bcUnit phi ≫ (bcFunctor phi).map h).left ≫ pullback.fst X.hom (Spec.map phi)
      = Spec.map phi ≫ h.left := by
  rw [Over.comp_left, Category.assoc, bcFunctor_map_left_fst, ← Category.assoc, bcUnit_left_fst]

lemma bcUnit_comp_map_snd {X : Over (Spec R)} (h : 𝟙_ (Over (Spec R)) ⟶ X) :
    (bcUnit phi ≫ (bcFunctor phi).map h).left ≫ pullback.snd X.hom (Spec.map phi)
      = 𝟙 (Spec R') := by
  rw [Over.comp_left, Category.assoc, bcFunctor_map_left_snd, bcUnit_left_snd]

/-! ### The five compatibilities

Each says that a structural morphism of dual-number schemes over `Spec R'`
matches, through the comparison morphisms, the base change of the corresponding
morphism over `Spec R`.  All five are proved by `pullback.hom_ext`, i.e. by the
ring identities of §1. -/

lemma zeroSec_bcPt : zeroSec R' ≫ bcPt phi = bcUnit phi ≫ (bcFunctor phi).map (zeroSec R) := by
  apply Over.OverMorphism.ext
  refine pullback.hom_ext ?_ ?_
  · rw [comp_bcPt_fst, bcUnit_comp_map_fst, zeroSec_left, zeroSec_left,
      ← Spec.map_comp, ← Spec.map_comp, dnumMap_dFst]
  · rw [comp_bcPt_snd, bcUnit_comp_map_snd, zeroSec_left, ← Spec.map_comp, dInl_dFst,
      Spec.map_id]

lemma tDiag_bcPt : tDiag R' ≫ bcPt phi = bcPt2 phi ≫ (bcFunctor phi).map (tDiag R) := by
  apply Over.OverMorphism.ext
  refine pullback.hom_ext ?_ ?_
  · rw [comp_bcPt_fst, bcPt2_comp_map_fst, tDiag_left, tDiag_left, ← Spec.map_comp,
      ← Spec.map_comp, dnumMap_dmap12_lDiag]
  · rw [comp_bcPt_snd, bcPt2_comp_map_snd, tDiag_left, ← Spec.map_comp, dInl_dmap12]

lemma tInjLeft_bcPt :
    tInjLeft R' ≫ bcPt phi = bcPt2 phi ≫ (bcFunctor phi).map (tInjLeft R) := by
  apply Over.OverMorphism.ext
  refine pullback.hom_ext ?_ ?_
  · rw [comp_bcPt_fst, bcPt2_comp_map_fst, tInjLeft_left, tInjLeft_left, ← Spec.map_comp,
      ← Spec.map_comp, dnumMap_dmap12_inl]
  · rw [comp_bcPt_snd, bcPt2_comp_map_snd, tInjLeft_left, ← Spec.map_comp, dInl_dmap12]

lemma tInjRight_bcPt :
    tInjRight R' ≫ bcPt phi = bcPt2 phi ≫ (bcFunctor phi).map (tInjRight R) := by
  apply Over.OverMorphism.ext
  refine pullback.hom_ext ?_ ?_
  · rw [comp_bcPt_fst, bcPt2_comp_map_fst, tInjRight_left, tInjRight_left, ← Spec.map_comp,
      ← Spec.map_comp, dnumMap_dmap12_inr]
  · rw [comp_bcPt_snd, bcPt2_comp_map_snd, tInjRight_left, ← Spec.map_comp, dInl_dmap12]

lemma tScale_bcPt (r : R) :
    tScale R' (phi r) ≫ bcPt phi = bcPt phi ≫ (bcFunctor phi).map (tScale R r) := by
  apply Over.OverMorphism.ext
  refine pullback.hom_ext ?_ ?_
  · rw [comp_bcPt_fst, bcPt_comp_map_fst, tScale_left, tScale_left, ← Spec.map_comp,
      ← Spec.map_comp, dnumMap_dmap11_lScale]
  · rw [comp_bcPt_snd, bcPt_comp_map_snd, tScale_left, ← Spec.map_comp, dInl_dmap11]

/-! ## 3. Base change of a tangent vector -/

variable (G : CommGroupSchemeOver (Spec R))

/-- **Base change of a dual-number point.**  The `R'[ε]`-point of `G_{R'}`
obtained from an `R[ε]`-point of `G`. -/
def bcTangent (v : dPt R ⟶ G.overObj) :
    dPt R' ⟶ (G.baseChange (Spec.map phi)).overObj :=
  bcPt phi ≫ (bcFunctor phi).map v

lemma bcTangent_mul (v w : dPt R ⟶ G.overObj) :
    bcTangent phi G (v * w) = bcTangent phi G v * bcTangent phi G w := by
  show bcPt phi ≫ (bcFunctor phi).map (v * w)
      = (bcPt phi ≫ (bcFunctor phi).map v) * (bcPt phi ≫ (bcFunctor phi).map w)
  rw [Functor.map_mul, MonObj.comp_mul]

lemma bcTangent_tScale (r : R) (v : dPt R ⟶ G.overObj) :
    bcTangent phi G (tScale R r ≫ v) = tScale R' (phi r) ≫ bcTangent phi G v := by
  show bcPt phi ≫ (bcFunctor phi).map (tScale R r ≫ v)
      = tScale R' (phi r) ≫ bcPt phi ≫ (bcFunctor phi).map v
  rw [Functor.map_comp, ← Category.assoc, ← tScale_bcPt phi r, Category.assoc]

lemma isTangentVector_bcTangent {v : dPt R ⟶ G.overObj} (hv : IsTangentVector v) :
    IsTangentVector (bcTangent phi G v) := by
  show zeroSec R' ≫ bcPt phi ≫ (bcFunctor phi).map v = 1
  rw [← Category.assoc, zeroSec_bcPt, Category.assoc, ← Functor.map_comp, hv,
    Functor.map_one]
  exact MonObj.comp_one _

lemma isInfinitesimallyAdditive_bcTangent {v : dPt R ⟶ G.overObj}
    (hv : IsInfinitesimallyAdditive v) :
    IsInfinitesimallyAdditive (bcTangent phi G v) := by
  show tDiag R' ≫ bcPt phi ≫ (bcFunctor phi).map v
      = (tInjLeft R' ≫ bcPt phi ≫ (bcFunctor phi).map v)
        * (tInjRight R' ≫ bcPt phi ≫ (bcFunctor phi).map v)
  rw [← Category.assoc, tDiag_bcPt, Category.assoc, ← Functor.map_comp, hv,
    Functor.map_mul, MonObj.comp_mul]
  congr 1
  · rw [Functor.map_comp, ← Category.assoc, ← tInjLeft_bcPt, Category.assoc]
  · rw [Functor.map_comp, ← Category.assoc, ← tInjRight_bcPt, Category.assoc]

/-! ## 4. The comparison map -/

/-- **The base-change comparison map for the intrinsic Lie algebra.**

An actual `φ`-semilinear map

```text
Lie(G)  ⟶  Lie(G ×_{Spec R} Spec R'),
```

natural in `G`, defined with no affineness, smoothness or flatness hypothesis.
On a tangent vector it transports the dual-number point along `R[ε] ⟶ R'[ε]`
and the base-change functor. -/
def lieTangentBaseChange :
    LieTangent R G →ₛₗ[CommRingCat.Hom.hom phi] LieTangent R' (G.baseChange (Spec.map phi)) where
  toFun v := LieTangent.mk (bcTangent phi G v.hom)
    (isTangentVector_bcTangent phi G v.isTangentVector)
    (isInfinitesimallyAdditive_bcTangent phi G v.isInfinitesimallyAdditive)
  map_add' v w := by
    refine LieTangent.ext ?_
    show bcTangent phi G (v.hom * w.hom) = bcTangent phi G v.hom * bcTangent phi G w.hom
    exact bcTangent_mul phi G v.hom w.hom
  map_smul' r v := by
    refine LieTangent.ext ?_
    show bcTangent phi G (tScale R r ≫ v.hom) = tScale R' (phi r) ≫ bcTangent phi G v.hom
    exact bcTangent_tScale phi G r v.hom

@[simp] lemma lieTangentBaseChange_hom (v : LieTangent R G) :
    (lieTangentBaseChange phi G v).hom = bcTangent phi G v.hom := rfl

/-! ## 5. The isolated theorem

Below is the exact statement whose proof would upgrade the comparison map of §4
to an isomorphism `Lie(G) ⊗_R R' ≅ Lie(G_{R'})`.  It is a theorem for smooth
group schemes.  Flatness and local finite presentation alone are insufficient
(for example `mu_p` over `Z`), so the remaining production step is smoothness
descent for the Messing vector-group torsor, followed by the cotangent
base-change argument. -/

/-- The comparison map of §4, regarded as an `R`-linear map into
`Lie(G_{R'})` with the `R`-module structure obtained by restricting scalars
along `φ`. -/
def lieTangentBaseChangeRestrict :
    letI : Module R (LieTangent R' (G.baseChange (Spec.map phi))) :=
      Module.compHom _ (CommRingCat.Hom.hom phi)
    LieTangent R G →ₗ[R] LieTangent R' (G.baseChange (Spec.map phi)) :=
  letI : Module R (LieTangent R' (G.baseChange (Spec.map phi))) :=
    Module.compHom _ (CommRingCat.Hom.hom phi)
  { toFun := fun v => lieTangentBaseChange phi G v
    map_add' := fun v w => (lieTangentBaseChange phi G).map_add v w
    map_smul' := fun r v => (lieTangentBaseChange phi G).map_smulₛₗ r v }

/-- **The base-change theorem (§7 of round M-CRYS 5D).**

Proved in `RequestProject/Crystalline/LieChartBaseChange.lean` as
`Va3.Lie.AffineIdentityChart.lieTangentIsBaseChange`, for a smooth group scheme
over a local principal ideal domain with local target.  It is stated here as a
`Prop` so that consumers can quantify over it.

`Lie` commutes with the base change `R ⟶ R'`: the comparison map of §4 exhibits
`Lie(G_{R'})` as `R' ⊗_R Lie(G)`.  This is Messing, LNM 264, Ch. I for smooth
group schemes.  The production Messing space is flat and locally finitely
presented, but those conditions alone do not imply arbitrary Lie base change
(finite flat group schemes in residue characteristic give counterexamples).
Its vector-group torsor structure supplies smoothness fppf-locally; smoothness
descent and then the source cotangent base-change argument remain. -/
def LieTangentIsBaseChangeStatement : Prop :=
  letI : Algebra R R' := (CommRingCat.Hom.hom phi).toAlgebra
  letI : Module R (LieTangent R' (G.baseChange (Spec.map phi))) :=
    Module.compHom _ (CommRingCat.Hom.hom phi)
  letI : IsScalarTower R R' (LieTangent R' (G.baseChange (Spec.map phi))) :=
    ⟨fun r s v => mul_smul (CommRingCat.Hom.hom phi r) s v⟩
  IsBaseChange R' (lieTangentBaseChangeRestrict phi G)

end Lie
end Va3
