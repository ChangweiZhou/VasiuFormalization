import RequestProject.External.FLT.LevelModuliPackage
import Mathlib.AlgebraicGeometry.Limits

/-!
# The principal-level tower of a representable moduli problem, and its inverse limit

Informal source references.

* `Va3_src/Va3_2003.tex`, 3.2.3 2): the finite levels `𝓜/H^p` of the integral
  canonical model, with their transition morphisms, and `𝓜 = lim 𝓜/H^p`.
* `Va3_src/Va3_2003.tex`, 3.2.3 1): the whole tower lives over `Spec O_(v)`.

## What this module supplies (K-CERT Parts B, C, F in the affine moduli setting)

Given a family of level moduli data over a base ring `A`, each **represented**
by an affine package in the sense of
`RequestProject/External/FLT/LevelModuliPackage.lean` (the ported donor
representability structure), this module constructs:

* `LevelModuli.ModuliForget` — the level-forgetting natural transformation
  between two moduli data, with identity and composition;
* `LevelModuli.levelHom` — the induced `A`-algebra map between the representing
  algebras, **constructed from the universal property**, together with
  `levelHom_id` and `levelHom_comp`: the transition maps of the tower are the
  moduli maps, not arbitrary categorical choices (Part C);
* `LevelModuli.packageEquiv` — uniqueness of the representing package: two
  packages of the same moduli datum are canonically isomorphic over `A`, so the
  finite level does not depend on the chosen presentation;
* `LevelModuli.PrincipalLevelTower` — a tower of represented finite levels
  indexed by a preorder ("refinement of level"), with its affine models
  `obj i = Spec B₀ i` over `Spec A`, its transition morphisms, and the identity
  and composition laws (Parts B and C);
* `LevelModuli.PrincipalLevelTower.limitModel` — the **actual inverse limit**
  `Spec (colim_i B₀ i)` of the tower, its projections, their compatibility with
  the transitions, and the limit universal property
  `PrincipalLevelTower.existsUnique_lift` in exactly the shape of the
  `isLimitOfLevels` clause of [Va3, 3.2.3 2)] (Part F);
* `LevelModuli.PrincipalLevelTower.limitStruct` and its factorizations: the
  limit is a scheme over `Spec A`.

No geometric property (smoothness, étaleness, finiteness) is claimed here: those
are properties of a particular modular moduli problem, not of the formal tower.
What is proved here is that once the finite levels are *represented*, the tower
and its inverse limit exist and are computed by the colimit of the coordinate
rings.
-/

noncomputable section

universe u

namespace VasiuICM
namespace LevelModuli

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-! ## 1. Forgetting level structure -/

variable {A : Type u} [CommRing A]

/-- **Forgetting level structure**: a natural map from the points of the finer
moduli datum `D'` to those of the coarser datum `D`.  For the modular tower with
`N ∣ M` this is "an elliptic curve with `K(M)`-level structure, remembered only
with its `K(N)`-level structure". -/
structure ModuliForget (D' D : LevelModuliDatum.{u} A) where
  /-- The map on points. -/
  forget : {T : Type u} → [CommRing T] → [Algebra A T] → D'.Pt T → D.Pt T
  /-- Naturality in the `A`-algebra `T`. -/
  forget_map : ∀ {T T' : Type u} [CommRing T] [Algebra A T] [CommRing T'] [Algebra A T']
    (f : T →ₐ[A] T') (x : D'.Pt T), forget (D'.map f x) = D.map f (forget x)

namespace ModuliForget

/-- Forgetting nothing. -/
def id (D : LevelModuliDatum.{u} A) : ModuliForget D D where
  forget x := x
  forget_map _ _ := rfl

/-- Forgetting in two stages. -/
def comp {D'' D' D : LevelModuliDatum.{u} A} (F : ModuliForget D' D) (G : ModuliForget D'' D') :
    ModuliForget D'' D where
  forget x := F.forget (G.forget x)
  forget_map f x := by rw [G.forget_map, F.forget_map]

@[simp] theorem id_forget (D : LevelModuliDatum.{u} A) {T : Type u} [CommRing T] [Algebra A T]
    (x : D.Pt T) : (ModuliForget.id D).forget x = x := rfl

@[simp] theorem comp_forget {D'' D' D : LevelModuliDatum.{u} A} (F : ModuliForget D' D)
    (G : ModuliForget D'' D') {T : Type u} [CommRing T] [Algebra A T] (x : D''.Pt T) :
    (F.comp G).forget x = F.forget (G.forget x) := rfl

end ModuliForget

/-! ## 2. The transition map of representing algebras -/

variable {D D' D'' : LevelModuliDatum.{u} A}

/-- **The transition map of the tower, constructed from the moduli universal
property**: the classifying map of the forgotten universal point of the finer
level.  On spectra this is the finite-level transition morphism
`𝓜/K(M) ⟶ 𝓜/K(N)` of [Va3, 3.2.3 2)]. -/
def levelHom (P : LevelModuliPackageAbs A D) (P' : LevelModuliPackageAbs A D')
    (F : ModuliForget D' D) : P.B₀ →ₐ[A] P'.B₀ :=
  P.classify (F.forget P'.univ)

@[simp] theorem map_levelHom (P : LevelModuliPackageAbs A D) (P' : LevelModuliPackageAbs A D')
    (F : ModuliForget D' D) : D.map (levelHom P P' F) P.univ = F.forget P'.univ :=
  P.map_classify _

/-- **The transition map of a level with itself is the identity.** -/
theorem levelHom_id (P : LevelModuliPackageAbs A D) :
    levelHom P P (ModuliForget.id D) = AlgHom.id A P.B₀ := by
  refine (P.classify_unique _ (AlgHom.id A P.B₀) ?_).symm.trans rfl
  simpa using! D.map_id P.B₀ P.univ

/-- **The transition maps compose**: forgetting in two stages is forgetting
once.  This is the functoriality of the finite-level tower. -/
theorem levelHom_comp (P : LevelModuliPackageAbs A D) (P' : LevelModuliPackageAbs A D')
    (P'' : LevelModuliPackageAbs A D'') (F : ModuliForget D' D) (G : ModuliForget D'' D') :
    levelHom P P'' (F.comp G) = (levelHom P' P'' G).comp (levelHom P P' F) := by
  refine (P.classify_unique _ _ ?_).symm.trans rfl
  rw [D.map_comp, map_levelHom, ← F.forget_map, map_levelHom]
  rfl

/-- **Uniqueness of the representing package**: two affine packages of the same
moduli datum are canonically isomorphic as `A`-algebras, compatibly with the
universal points.  So a finite level of the tower is well defined. -/
def packageEquiv (P Q : LevelModuliPackageAbs A D) : P.B₀ ≃ₐ[A] Q.B₀ where
  toFun := P.classify Q.univ
  invFun := Q.classify P.univ
  left_inv := by
    intro x
    have h : (Q.classify P.univ).comp (P.classify Q.univ) = AlgHom.id A P.B₀ := by
      refine P.algHom_ext _ _ ?_
      rw [D.map_comp, P.map_classify, Q.map_classify]
      simpa using! (D.map_id P.B₀ P.univ).symm
    exact congrArg (fun φ => (φ : P.B₀ →ₐ[A] P.B₀) x) h
  right_inv := by
    intro x
    have h : (P.classify Q.univ).comp (Q.classify P.univ) = AlgHom.id A Q.B₀ := by
      refine Q.algHom_ext _ _ ?_
      rw [D.map_comp, Q.map_classify, P.map_classify]
      simpa using! (D.map_id Q.B₀ Q.univ).symm
    exact congrArg (fun φ => (φ : Q.B₀ →ₐ[A] Q.B₀) x) h
  map_mul' := map_mul _
  map_add' := map_add _
  -- Mathlib Dec 2026: algebra equivalences record scalar compatibility instead of `commutes'`.
  map_smul' := fun r x => map_smul (P.classify Q.univ) r x

/-! ## 3. The principal-level tower -/

/-- **A tower of represented finite levels over `A`**, indexed by a preorder of
level indices in which `i ≤ j` means "level `j` refines level `i`" (for the
modular tower: `N_i ∣ N_j`).  Each level is a *represented* moduli problem, and
the transitions are the level-forgetting maps. -/
structure PrincipalLevelTower (A : Type u) [CommRing A] where
  /-- The index poset of levels. -/
  Index : Type u
  /-- Its order: `i ≤ j` means level `j` refines level `i`. -/
  [order : Preorder Index]
  /-- The moduli datum of each level. -/
  datum : Index → LevelModuliDatum.{u} A
  /-- Its affine representing package. -/
  package : ∀ i, LevelModuliPackageAbs A (datum i)
  /-- The level-forgetting map of a refinement. -/
  forget : ∀ {i j : Index}, i ≤ j → ModuliForget (datum j) (datum i)
  /-- Forgetting nothing does nothing. -/
  forget_refl : ∀ (i : Index) (T : Type u) [CommRing T] [Algebra A T] (x : (datum i).Pt T),
    (forget (le_refl i)).forget x = x
  /-- Forgetting is transitive. -/
  forget_trans : ∀ {i j k : Index} (hij : i ≤ j) (hjk : j ≤ k) (T : Type u) [CommRing T]
    [Algebra A T] (x : (datum k).Pt T),
    (forget (hij.trans hjk)).forget x = (forget hij).forget ((forget hjk).forget x)

namespace PrincipalLevelTower

attribute [instance] PrincipalLevelTower.order

variable (T : PrincipalLevelTower A)

/-- The coordinate ring of a finite level. -/
def ring (i : T.Index) : CommRingCat.{u} := CommRingCat.of (T.package i).B₀

/-- The transition map of coordinate rings, for a refinement `i ≤ j`. -/
def ringMap {i j : T.Index} (h : i ≤ j) : T.ring i ⟶ T.ring j :=
  CommRingCat.ofHom (levelHom (T.package i) (T.package j) (T.forget h)).toRingHom

theorem ringMap_refl (i : T.Index) : T.ringMap (le_refl i) = 𝟙 (T.ring i) := by
  have hF : levelHom (T.package i) (T.package i) (T.forget (le_refl i)) = AlgHom.id A _ := by
    refine ((T.package i).classify_unique _ (AlgHom.id A _) ?_).symm
    rw [(T.datum i).map_id]
    exact (T.forget_refl i _ (T.package i).univ).symm
  rw [ringMap, hF]
  rfl

theorem ringMap_comp {i j k : T.Index} (hij : i ≤ j) (hjk : j ≤ k) :
    T.ringMap hij ≫ T.ringMap hjk = T.ringMap (hij.trans hjk) := by
  have key : levelHom (T.package i) (T.package k) (T.forget (hij.trans hjk)) =
      (levelHom (T.package j) (T.package k) (T.forget hjk)).comp
        (levelHom (T.package i) (T.package j) (T.forget hij)) := by
    refine ((T.package i).classify_unique _ _ ?_).symm.trans rfl
    rw [(T.datum i).map_comp, map_levelHom, ← (T.forget hij).forget_map, map_levelHom]
    exact (T.forget_trans hij hjk _ (T.package k).univ).symm
  rw [ringMap, ringMap, ringMap, key]
  rfl

/-- **The diagram of coordinate rings of the tower**: a functor from the index
poset to commutative rings. -/
@[simps]
def ringDiagram : T.Index ⥤ CommRingCat.{u} where
  obj i := T.ring i
  map h := T.ringMap (leOfHom h)
  map_id i := T.ringMap_refl i
  map_comp f g := (T.ringMap_comp (leOfHom f) (leOfHom g)).symm

/-- **The finite level of the tower as an actual affine scheme**: `Spec` of its
representing algebra. -/
def obj (i : T.Index) : Scheme.{u} := Spec (T.ring i)

/-- **The transition morphism of the tower**, `𝓜/K(M) ⟶ 𝓜/K(N)` for a
refinement `i ≤ j` of levels: the `Spec` of the moduli transition map. -/
def transition {i j : T.Index} (h : i ≤ j) : T.obj j ⟶ T.obj i :=
  Spec.map (T.ringMap h)

@[simp] theorem transition_refl (i : T.Index) : T.transition (le_refl i) = 𝟙 (T.obj i) := by
  rw [transition, T.ringMap_refl i, Spec.map_id]
  rfl

@[reassoc]
theorem transition_comp {i j k : T.Index} (hij : i ≤ j) (hjk : j ≤ k) :
    T.transition hjk ≫ T.transition hij = T.transition (hij.trans hjk) := by
  simp [transition, ← Spec.map_comp, T.ringMap_comp hij hjk]

/-- The structure morphism of a finite level over the arithmetic base
`Spec A`. -/
def structMor (i : T.Index) : T.obj i ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (T.package i).B₀))

@[reassoc (attr := simp)]
theorem transition_structMor {i j : T.Index} (h : i ≤ j) :
    T.transition h ≫ T.structMor i = T.structMor j := by
  rw [transition, structMor, structMor, ← Spec.map_comp]
  congr 1
  ext a
  exact ((levelHom (T.package i) (T.package j) (T.forget h)).commutes a)


/-! ## 4. The inverse limit of the tower -/

/-- **The coordinate ring of the inverse limit**: the filtered colimit of the
coordinate rings of the finite levels. -/
def limitRing : CommRingCat.{u} := colimit T.ringDiagram

/-- **The full object `𝓜 = lim_i 𝓜_i`** of [Va3, 3.2.3 1)] for a represented
tower: the `Spec` of the colimit of the finite-level coordinate rings.  This is
an actual construction, not a postulated pro-object. -/
def limitModel : Scheme.{u} := Spec T.limitRing

/-- **The projection `𝓜 ⟶ 𝓜_i` onto a finite level** of [Va3, 3.2.3 2)]. -/
def proj (i : T.Index) : T.limitModel ⟶ T.obj i := Spec.map (colimit.ι T.ringDiagram i)

/-- The projections are compatible with the transition morphisms of the
tower. -/
@[reassoc (attr := simp)]
theorem proj_transition {i j : T.Index} (h : i ≤ j) : T.proj j ≫ T.transition h = T.proj i := by
  rw [proj, transition, ← Spec.map_comp]
  have hw : T.ringMap h ≫ colimit.ι T.ringDiagram j = colimit.ι T.ringDiagram i :=
    colimit.w T.ringDiagram (homOfLE h)
  rw [hw]
  rfl

/-- The cone exhibiting the limit model over the diagram of finite levels. -/
def limitCone : Cone (T.ringDiagram.op ⋙ Scheme.Spec) :=
  Scheme.Spec.mapCone (colimit.cocone T.ringDiagram).op

/-- **The limit model is an actual limit**: `Spec` is a right adjoint, so it
carries the colimit cocone of coordinate rings to a limit cone of schemes. -/
def limitConeIsLimit : IsLimit T.limitCone :=
  isLimitOfPreserves Scheme.Spec (colimit.isColimit T.ringDiagram).op

/-- **The projective-limit universal property of the full object**
([Va3, 3.2.3 2)], "`𝓜 = lim 𝓜/H`"), in exactly the shape used by the
prime-to-`p` carriers: a compatible family of morphisms to the finite levels
factors uniquely through `𝓜`. -/
theorem existsUnique_lift {Z : Scheme.{u}} (g : ∀ i : T.Index, Z ⟶ T.obj i)
    (hg : ∀ {i j : T.Index} (h : i ≤ j), g j ≫ T.transition h = g i) :
    ∃! v : Z ⟶ T.limitModel, ∀ i, v ≫ T.proj i = g i := by
  let c : Cone (T.ringDiagram.op ⋙ Scheme.Spec) :=
    { pt := Z
      π := { app := fun i => g i.unop
             naturality := by
               intro i j f
               dsimp
               rw [Category.id_comp]
               exact (hg (leOfHom f.unop)).symm } }
  have hπ : ∀ i : T.Index, T.limitCone.π.app (Opposite.op i) = T.proj i := fun _ => rfl
  refine ⟨T.limitConeIsLimit.lift c, fun i => ?_, fun w hw => ?_⟩
  · have hfac := T.limitConeIsLimit.fac c (Opposite.op i)
    rw [hπ] at hfac
    exact hfac
  · refine T.limitConeIsLimit.uniq c w ?_
    intro j
    rw [hπ j.unop]
    exact hw j.unop

/-! ## 5. The limit over the arithmetic base -/

section Base

variable [Nonempty T.Index] [IsDirected T.Index (· ≤ ·)]

/-- A base index of the tower, used to define the structure morphism of the
limit; by directedness the resulting morphism does not depend on it
(`proj_structMor`). -/
def baseIndex : T.Index := Classical.arbitrary T.Index

/-- **The structure morphism of the full object over `Spec A`**
([Va3, 3.2.3 1)]). -/
def limitStruct : T.limitModel ⟶ Spec (CommRingCat.of A) :=
  T.proj T.baseIndex ≫ T.structMor T.baseIndex

/-- **Every finite-level projection is a morphism over the arithmetic base**;
in particular the structure morphism of the limit is independent of the chosen
base index. -/
theorem proj_structMor (i : T.Index) : T.proj i ≫ T.structMor i = T.limitStruct := by
  obtain ⟨k, hik, hbk⟩ := directed_of (· ≤ ·) i T.baseIndex
  rw [limitStruct, ← T.proj_transition hik, ← T.proj_transition hbk, Category.assoc,
    Category.assoc, T.transition_structMor hik, T.transition_structMor hbk]

end Base

end PrincipalLevelTower

/-! ## 6. Non-vacuity of the tower machinery -/

/-- The moduli datum with exactly one point over every `A`-algebra.  It is used
only to witness that the structures above are inhabited, so that the universal
properties proved for them are not vacuous. -/
def trivialDatum (A : Type u) [CommRing A] : LevelModuliDatum.{u} A where
  Pt := fun _ _ _ => PUnit
  map := fun _ _ => PUnit.unit
  map_id := by intro T _ _ x; cases x; rfl
  map_comp := by intro T T' T'' _ _ _ _ _ _ f g x; rfl
  jOf := fun _ => 0
  jOf_map := by intro T T' _ _ _ _ f x; simp

/-- `A` itself represents the one-point moduli datum. -/
def trivialPackage (A : Type u) [CommRing A] : LevelModuliPackageAbs A (trivialDatum A) where
  B₀ := A
  univ := PUnit.unit
  represents := fun T _ _ _ =>
    ⟨Algebra.ofId A T, rfl, fun φ _ => AlgHom.ext fun a => by
      simpa [Algebra.ofId] using! φ.commutes a⟩

/-- **The tower machinery is inhabited**: the constant tower on the one-point
moduli datum, indexed by an infinite directed poset.  Its inverse limit is
therefore an actual scheme, and `PrincipalLevelTower.existsUnique_lift` is a
statement about an inhabited structure. -/
def trivialTower (A : Type u) [CommRing A] : PrincipalLevelTower A where
  Index := ULift ℕ
  datum := fun _ => trivialDatum A
  package := fun _ => trivialPackage A
  forget := fun _ => ModuliForget.id _
  forget_refl := fun _ _ _ _ _ => rfl
  forget_trans := fun _ _ _ _ _ _ => rfl

/-- A represented principal-level tower over any base ring exists. -/
theorem nonempty_principalLevelTower (A : Type u) [CommRing A] :
    Nonempty (PrincipalLevelTower A) := ⟨trivialTower A⟩

end LevelModuli
end VasiuICM

