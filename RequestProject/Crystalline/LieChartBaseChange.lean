import RequestProject.Crystalline.LieTangentAffineComparison
import RequestProject.Crystalline.LieTangentBaseChange

/-!
# Base change of affine identity charts

Informal source references.

* W. Messing, *The crystals associated to Barsotti-Tate groups*, LNM 264,
  Ch. I: `Lie(G) = (e^*Omega^1_{G/S})^dual` and `Lie` commutes with base change
  for smooth group schemes.
* Vasiu, `Va3_src/Va3_2003.tex`, SS5.2.2 and SS5.3: the crystal is evaluated at
  several bases and passing between them is base change of `Lie(E(A))`.

## What this file does

`RequestProject/Crystalline/LieAlgebraAffine.lean` proves, purely
algebraically, that the conormal module `omega(A) = I/I^2` of an augmented
algebra commutes with every scalar extension, and that the same holds for
`Lie(A) = omega(A)^dual` when `omega(A)` is finite free (in particular for a
smooth algebra over a principal ideal domain).

This file supplies the missing *geometric* half: for a group scheme `G` over
`Spec R`, an affine identity chart `U` of `G`, and a ring map `phi : R -> R'`,
the preimage `U'` of `U` in `G_{R'}` is again an affine identity chart, and its
augmented coordinate algebra is canonically the scalar extension of the
augmented coordinate algebra of `U`.

The key computation is that the square

```text
    U'  --->  U
    |         |
    v         v
 Spec R' --> Spec R
```

is cartesian: pasting the restriction square of `U` along the projection with
the base-change square of `G` gives it.  Since all four corners are affine and
`Spec` is fully faithful, the corresponding square of coordinate rings is a
pushout, i.e. `Gamma(U') = R' tensor_R Gamma(U)`.  Matching the two marked
points is the statement that the identity sections agree over `Spec phi`.

## Main declarations

* `Va3.Lie.AffineIdentityChart.bcOpens` - the base-changed chart.
* `Va3.Lie.AffineIdentityChart.isPullback_bcOpens` - the cartesian square.
* `Va3.Lie.AffineIdentityChart.isPushout_bcChart` - the coordinate pushout.
* `Va3.Lie.AffineIdentityChart.bcCoordAugEquiv` - the identification of
  augmented algebras.
* `Va3.Lie.AffineIdentityChart.bcOmegaEquiv`,
  `Va3.Lie.AffineIdentityChart.bcLieEquiv` - the resulting conormal and Lie
  base-change isomorphisms on charts.
-/

universe u
open CategoryTheory AlgebraicGeometry VasiuICM Limits
open scoped MonObj

noncomputable section

namespace Va3
namespace Lie
namespace AffineIdentityChart

variable {R R' : CommRingCat.{u}} (phi : R ⟶ R')
  (G : CommGroupSchemeOver (Spec R)) (U : G.carrier.Opens)

/-- The projection of the base-changed group scheme onto the original one. -/
abbrev bcProj : (G.baseChange (Spec.map phi)).carrier ⟶ G.carrier :=
  pullback.fst G.hom (Spec.map phi)

/-- The base-changed affine identity chart. -/
abbrev bcOpens : (G.baseChange (Spec.map phi)).carrier.Opens :=
  bcProj phi G ⁻¹ᵁ U

theorem baseChange_one_bcProj :
    (G.baseChange (Spec.map phi)).one ≫ bcProj phi G = Spec.map phi ≫ G.one := by
  simp [CommGroupSchemeOver.baseChange, CommGroupSchemeOver.ofOverComm,
    GroupSchemeOver.ofOver, Over.grpObjMkPullbackSnd, Over.monObjMkPullbackSnd_one]

theorem bcOpens_one (hUone : G.one ⁻¹ᵁ U = ⊤) :
    (G.baseChange (Spec.map phi)).one ⁻¹ᵁ bcOpens phi G U = ⊤ := by
  rw [← Scheme.Hom.comp_preimage, baseChange_one_bcProj, Scheme.Hom.comp_preimage,
    hUone]
  simp

theorem bcOpens_isAffineOpen (hUaff : IsAffineOpen U) :
    IsAffineOpen (bcOpens phi G U) :=
  letI : IsAffineHom (bcProj phi G) :=
    MorphismProperty.pullback_fst _ _ inferInstance
  hUaff.preimage _

/-- The base-changed chart is the pullback of the chart along `Spec φ`. -/
theorem isPullback_bcOpens :
    IsPullback (bcProj phi G ∣_ U)
      ((bcOpens phi G U).ι ≫ pullback.snd G.hom (Spec.map phi))
      (U.ι ≫ G.hom) (Spec.map phi) :=
  (isPullback_morphismRestrict (bcProj phi G) U).paste_vert
    (IsPullback.of_hasPullback G.hom (Spec.map phi))

section Pushout

variable (hUaff : IsAffineOpen U)

/-- The ring map on chart coordinate rings induced by the projection. -/
abbrev bcChartMap : Γ(U, ⊤) ⟶ Γ(bcOpens phi G U, ⊤) := (bcProj phi G ∣_ U).appTop

include hUaff in
theorem isPushout_bcChart :
    IsPushout ((Spec.map phi).appTop) ((U.ι ≫ G.hom).appTop)
      (((bcOpens phi G U).ι ≫ pullback.snd G.hom (Spec.map phi)).appTop)
      (bcChartMap phi G U) := by
  letI : IsAffine U.toScheme := hUaff
  letI : IsAffine (bcOpens phi G U).toScheme := bcOpens_isAffineOpen phi G U hUaff
  have h1 := (isPullback_bcOpens phi G U).of_iso
    (Scheme.isoSpec _) (Scheme.isoSpec _) (Scheme.isoSpec _) (Scheme.isoSpec _)
    (Scheme.isoSpec_hom_naturality _).symm
    (Scheme.isoSpec_hom_naturality _).symm
    (Scheme.isoSpec_hom_naturality _).symm
    (Scheme.isoSpec_hom_naturality _).symm
  exact (h1.of_map_of_faithful Scheme.Spec).unop

end Pushout

section Augmentation

variable (hUone : G.one ⁻¹ᵁ U = ⊤)

/-- The augmented coordinate algebra of the base-changed identity chart. -/
abbrev bcCoordAug : AugmentedAlgebra.{u, u} R' :=
  coordAug (R := R') (G := G.baseChange (Spec.map phi)) (bcOpens phi G U)
    (bcOpens_one phi G U hUone)

/-- The identity sections of the two charts agree over `Spec φ`. -/
theorem identityLift_bcOpens :
    identityLift (bcOpens phi G U) (bcOpens_one phi G U hUone) ≫
        (bcProj phi G ∣_ U)
      = Spec.map phi ≫ identityLift U hUone := by
  rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
    identityLift_comp_ι, Category.assoc, identityLift_comp_ι]
  exact baseChange_one_bcProj phi G

/-- The augmentation of the base-changed chart restricts to the original
augmentation followed by the scalar map. -/
theorem aug_bcChartMap (a : Γ(U, ⊤)) :
    (bcCoordAug phi G U hUone).aug ((bcChartMap phi G U).hom a) =
      phi.hom ((coordAug U hUone).aug a) := by
  have key : bcChartMap phi G U ≫
      ((identityLift (bcOpens phi G U) (bcOpens_one phi G U hUone)).appTop ≫
        (Scheme.ΓSpecIso R').hom)
      = ((identityLift U hUone).appTop ≫ (Scheme.ΓSpecIso R).hom) ≫ phi := by
    rw [← Scheme.Hom.comp_appTop_assoc, identityLift_bcOpens,
      Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality,
      Category.assoc]
  exact congrArg (fun m : Γ(U, ⊤) ⟶ R' => m.hom a) key

end Augmentation

section Identification

variable (hUaff : IsAffineOpen U) (hUone : G.one ⁻¹ᵁ U = ⊤)

attribute [local instance] coordAlgebra

include hUaff in
/-- The chart coordinate rings form a pushout square over `R ⟶ R'`. -/
theorem isPushout_coordAlgebra :
    letI : Algebra R R' := phi.hom.toAlgebra
    IsPushout (CommRingCat.ofHom (algebraMap R R'))
      (CommRingCat.ofHom (algebraMap R Γ(U, ⊤)))
      (CommRingCat.ofHom (algebraMap R' Γ(bcOpens phi G U, ⊤)))
      (bcChartMap phi G U) := by
  letI : Algebra R R' := phi.hom.toAlgebra
  refine (isPushout_bcChart phi G U hUaff).of_iso
    (Scheme.ΓSpecIso R) (Scheme.ΓSpecIso R') (Iso.refl _) (Iso.refl _)
    (Scheme.ΓSpecIso_naturality phi) ?_ ?_ ?_
  · show (U.ι ≫ G.hom).appTop ≫ (Iso.refl _).hom =
      (Scheme.ΓSpecIso R).hom ≫
        ((Scheme.ΓSpecIso R).inv ≫ (U.ι ≫ G.hom).appTop)
    simp
  · show (((bcOpens phi G U).ι ≫ pullback.snd G.hom (Spec.map phi)).appTop) ≫
        (Iso.refl _).hom =
      (Scheme.ΓSpecIso R').hom ≫
        ((Scheme.ΓSpecIso R').inv ≫
          ((bcOpens phi G U).ι ≫ pullback.snd G.hom (Spec.map phi)).appTop)
    simp
  · simp

attribute [local instance] coordAlgebra

/-- The scalar extension of the chart coordinate ring is the coordinate ring
of the base-changed chart. -/
def bcCoordIso (hUaff : IsAffineOpen U) :
    letI : Algebra R R' := phi.hom.toAlgebra
    CommRingCat.of (TensorProduct R R' Γ(U, ⊤)) ≅ Γ(bcOpens phi G U, ⊤) :=
  letI : Algebra R R' := phi.hom.toAlgebra
  (CommRingCat.isPushout_tensorProduct R R' Γ(U, ⊤)).isoPushout ≪≫
    (isPushout_coordAlgebra phi G U hUaff).isoPushout.symm

theorem bcCoordIso_tmul_one (hUaff : IsAffineOpen U) (r : R') :
    letI : Algebra R R' := phi.hom.toAlgebra
    (bcCoordIso phi G U hUaff).hom.hom (r ⊗ₜ[R] (1 : Γ(U, ⊤))) =
      algebraMap R' Γ(bcOpens phi G U, ⊤) r := by
  letI : Algebra R R' := phi.hom.toAlgebra
  have h := (CommRingCat.isPushout_tensorProduct R R' Γ(U, ⊤)).inl_isoPushout_hom
  have h2 := (isPushout_coordAlgebra phi G U hUaff).inl_isoPushout_hom
  have : CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := R') (B := Γ(U, ⊤))) ≫
      (bcCoordIso phi G U hUaff).hom =
      CommRingCat.ofHom (algebraMap R' Γ(bcOpens phi G U, ⊤)) := by
    rw [bcCoordIso, Iso.trans_hom, ← Category.assoc, h, Iso.symm_hom,
      IsPushout.inl_isoPushout_inv]
  exact congrArg (fun m : R' ⟶ Γ(bcOpens phi G U, ⊤) => m.hom r) this

theorem bcCoordIso_one_tmul (hUaff : IsAffineOpen U) (a : Γ(U, ⊤)) :
    letI : Algebra R R' := phi.hom.toAlgebra
    (bcCoordIso phi G U hUaff).hom.hom ((1 : R') ⊗ₜ[R] a) =
      (bcChartMap phi G U).hom a := by
  letI : Algebra R R' := phi.hom.toAlgebra
  have h := (CommRingCat.isPushout_tensorProduct R R' Γ(U, ⊤)).inr_isoPushout_hom
  have : CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := R) (A := R') (B := Γ(U, ⊤))).toRingHom ≫
      (bcCoordIso phi G U hUaff).hom = bcChartMap phi G U := by
    rw [bcCoordIso, Iso.trans_hom, ← Category.assoc, h, Iso.symm_hom,
      IsPushout.inr_isoPushout_inv]
  exact congrArg (fun m : Γ(U, ⊤) ⟶ Γ(bcOpens phi G U, ⊤) => m.hom a) this

/-- The identification of coordinate rings matches the two marked points. -/
theorem aug_bcCoordIso (hUaff : IsAffineOpen U) (hUone : G.one ⁻¹ᵁ U = ⊤) :
    letI : Algebra R R' := phi.hom.toAlgebra
    ∀ z : TensorProduct R R' Γ(U, ⊤),
      (bcCoordAug phi G U hUone).aug
          ((bcCoordIso phi G U hUaff).hom.hom z) =
        ((coordAug U hUone).baseChange R').aug z := by
  letI : Algebra R R' := phi.hom.toAlgebra
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r a =>
      have hz : (r ⊗ₜ[R] a : TensorProduct R R' Γ(U, ⊤)) =
          (r ⊗ₜ[R] (1 : Γ(U, ⊤))) * ((1 : R') ⊗ₜ[R] a) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      conv_lhs => rw [hz]
      rw [map_mul, map_mul, bcCoordIso_tmul_one, bcCoordIso_one_tmul,
        aug_bcChartMap, AugmentedAlgebra.baseChange_aug_tmul]
      have hcom : (bcCoordAug phi G U hUone).aug
          ((algebraMap R' Γ(bcOpens phi G U, ⊤)) r) = r :=
        (bcCoordAug phi G U hUone).aug.commutes r
      rw [hcom]
      rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- **The base-changed identity chart is the scalar extension of the chart.**
An isomorphism of augmented `R'`-algebras between the scalar extension of the
coordinate algebra of `U` and the coordinate algebra of the base-changed
chart. -/
def bcCoordAugEquiv (hUaff : IsAffineOpen U) (hUone : G.one ⁻¹ᵁ U = ⊤) :
    letI : Algebra R R' := phi.hom.toAlgebra
    AugmentedAlgebra.Equiv ((coordAug U hUone).baseChange R')
      (bcCoordAug phi G U hUone) :=
  letI : Algebra R R' := phi.hom.toAlgebra
  { toRingEquiv := (bcCoordIso phi G U hUaff).commRingCatIsoToRingEquiv
    commutes := fun r => bcCoordIso_tmul_one phi G U hUaff r
    aug_comp := fun z => aug_bcCoordIso phi G U hUaff hUone z }

/-- **Conormal base change on identity charts, geometric form.**  The module
of invariant differentials of the base-changed identity chart is the scalar
extension of the original one.  No smoothness or finiteness is needed. -/
def bcOmegaEquiv (hUaff : IsAffineOpen U) (hUone : G.one ⁻¹ᵁ U = ⊤) :
    letI : Algebra R R' := phi.hom.toAlgebra
    TensorProduct R R' (coordAug U hUone).omega ≃ₗ[R']
      (bcCoordAug phi G U hUone).omega :=
  letI : Algebra R R' := phi.hom.toAlgebra
  AugmentedAlgebra.omegaBaseChangeEquivOf (coordAug U hUone) R'
    (bcCoordAug phi G U hUone) (bcCoordAugEquiv phi G U hUaff hUone)

/-- **Lie base change on smooth identity charts over a PID, geometric form.**
The coordinate Lie algebra of the base-changed identity chart is the scalar
extension of the original coordinate Lie algebra. -/
def bcLieEquiv (hUaff : IsAffineOpen U) (hUone : G.one ⁻¹ᵁ U = ⊤)
    [Smooth G.hom] [IsDomain R] [IsPrincipalIdealRing R] :
    letI : Algebra R R' := phi.hom.toAlgebra
    TensorProduct R R' (coordAug U hUone).lieAlg ≃ₗ[R']
      (bcCoordAug phi G U hUone).lieAlg :=
  letI : Algebra R R' := phi.hom.toAlgebra
  letI : Algebra.Smooth R (coordAug U hUone).carrier :=
    coordAug_smooth U hUone hUaff
  AugmentedAlgebra.lieAlgBaseChangeEquivOf_of_smooth_pid (coordAug U hUone) R'
    (bcCoordAug phi G U hUone) (bcCoordAugEquiv phi G U hUaff hUone)

end Identification

/-! ### Naturality of the chart comparison in the tangent direction -/

section Naturality

variable [IsLocalRing R] [IsLocalRing R']

/-- The factored dual-number points of a tangent vector and of its base change
agree over the projection of charts. -/
theorem tangentLift_bcOpens (hUone : G.one ⁻¹ᵁ U = ⊤) (v : LieTangent R G) :
    tangentLift (bcOpens phi G U) (bcOpens_one phi G U hUone)
        (lieTangentBaseChange phi G v).isTangentVector ≫ (bcProj phi G ∣_ U)
      = Spec.map (dnumMap phi) ≫ tangentLift U hUone v.isTangentVector := by
  rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
    tangentLift_comp_ι, Category.assoc, tangentLift_comp_ι]
  exact bcPt_comp_map_fst phi v.hom

/-- **Naturality of chart-coordinate pullback under base change.**  Pulling a
chart coordinate back along the base-changed tangent vector is the scalar
extension of pulling it back along the original tangent vector. -/
theorem tangentPullback_bcChartMap (hUone : G.one ⁻¹ᵁ U = ⊤)
    (v : LieTangent R G) :
    bcChartMap phi G U ≫
        tangentPullback (bcOpens phi G U) (bcOpens_one phi G U hUone)
          (lieTangentBaseChange phi G v)
      = tangentPullback U hUone v ≫ dnumMap phi := by
  show (bcProj phi G ∣_ U).appTop ≫
      (tangentLift (bcOpens phi G U) (bcOpens_one phi G U hUone)
        (lieTangentBaseChange phi G v).isTangentVector).appTop ≫
        (Scheme.ΓSpecIso (dnum R')).hom
    = ((tangentLift U hUone v.isTangentVector).appTop ≫
        (Scheme.ΓSpecIso (dnum R)).hom) ≫ dnumMap phi
  rw [← Scheme.Hom.comp_appTop_assoc, tangentLift_bcOpens,
    Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality,
    Category.assoc]

omit [IsLocalRing R] [IsLocalRing R'] in
/-- The base-changed conormal generator: the class of a chart function pulled
back to the base-changed chart. -/
theorem bcOmegaEquiv_one_tmul_toCotangent (hUaff : IsAffineOpen U)
    (hUone : G.one ⁻¹ᵁ U = ⊤)
    (y : (coordAug (R := R) (G := G) U hUone).augIdeal) :
    letI : Algebra R R' := phi.hom.toAlgebra
    bcOmegaEquiv phi G U hUaff hUone
        ((1 : R') ⊗ₜ[R]
          (coordAug (R := R) (G := G) U hUone).augIdeal.toCotangent y) =
      (bcCoordAug phi G U hUone).augIdeal.toCotangent
        ⟨(bcChartMap phi G U).hom y.1, by
          have h := (coordAug (R := R) (G := G) U hUone).mem_augIdeal.mp y.2
          rw [AugmentedAlgebra.mem_augIdeal, aug_bcChartMap, h, map_zero]⟩ := by
  letI : Algebra R R' := phi.hom.toAlgebra
  rw [bcOmegaEquiv, AugmentedAlgebra.omegaBaseChangeEquivOf_one_tmul,
    AugmentedAlgebra.omegaBaseChangeMap_toCotangent,
    AugmentedAlgebra.Equiv.omegaEquiv_toCotangent]
  apply congrArg
  apply Subtype.ext
  exact bcCoordIso_one_tmul phi G U hUaff y.1

/-- **The chart comparison is natural in the tangent vector.**  Under the
identification of the base-changed chart with the scalar extension, the
intrinsic base-change map of tangent vectors becomes `1 ⊗ -`. -/
theorem toLieAlg_bcOpens (hUaff : IsAffineOpen U) (hUone : G.one ⁻¹ᵁ U = ⊤)
    [Smooth G.hom] [IsDomain R] [IsPrincipalIdealRing R] (v : LieTangent R G) :
    letI : Algebra R R' := phi.hom.toAlgebra
    toLieAlg (bcOpens phi G U) (bcOpens_one phi G U hUone)
        (lieTangentBaseChange phi G v)
      = bcLieEquiv phi G U hUaff hUone
          ((1 : R') ⊗ₜ[R] toLieAlg U hUone v) := by
  letI : Algebra R R' := phi.hom.toAlgebra
  letI : Algebra.Smooth R (coordAug (R := R) (G := G) U hUone).carrier :=
    coordAug_smooth U hUone hUaff
  apply LinearMap.ext
  intro m
  obtain ⟨z, rfl⟩ := (bcOmegaEquiv phi G U hUaff hUone).surjective m
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r x =>
      obtain ⟨y, rfl⟩ :=
        (coordAug (R := R) (G := G) U hUone).augIdeal.toCotangent_surjective x
      have hsm :
          (r ⊗ₜ[R] ((coordAug (R := R) (G := G) U hUone).augIdeal.toCotangent y) :
              TensorProduct R R' (coordAug (R := R) (G := G) U hUone).omega)
            = r • ((1 : R') ⊗ₜ[R]
                ((coordAug (R := R) (G := G) U hUone).augIdeal.toCotangent y)) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hsm, map_smul, map_smul, map_smul]
      congr 1
      have hR : bcLieEquiv phi G U hUaff hUone
            ((1 : R') ⊗ₜ[R] toLieAlg U hUone v)
            (bcOmegaEquiv phi G U hUaff hUone
              ((1 : R') ⊗ₜ[R]
                (coordAug (R := R) (G := G) U hUone).augIdeal.toCotangent y))
          = phi.hom (toLieAlg U hUone v
              ((coordAug (R := R) (G := G) U hUone).augIdeal.toCotangent y)) := by
        rw [bcOmegaEquiv, AugmentedAlgebra.omegaBaseChangeEquivOf_one_tmul]
        exact AugmentedAlgebra.lieAlgBaseChangeEquivOf_of_smooth_pid_one_tmul_apply
          (coordAug (R := R) (G := G) U hUone) R' _ _ _ _
      have hnat := congrArg (fun m : Γ(U, ⊤) ⟶ dnum R' => m.hom y.1)
        (tangentPullback_bcChartMap phi G U hUone v)
      rw [hR, bcOmegaEquiv_one_tmul_toCotangent, toLieAlg_toCotangent,
        toLieAlg_toCotangent]
      exact congrArg TrivSqZeroExt.snd hnat
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- **`Lie` commutes with base change** for a smooth group scheme over a local
principal ideal domain, computed on one affine identity chart.

This is Messing, LNM 264, Ch. I, in the exact form isolated as
`Va3.Lie.LieTangentIsBaseChangeStatement`: the intrinsic comparison map
exhibits `Lie(G_{R'})` as `R' ⊗_R Lie(G)`.  The proof composes the chart
identification `Lie(G) = Lie(coordAug U)` at both bases with the chart
base-change isomorphism, and uses naturality of chart-coordinate pullback to
see that the composite sends `1 ⊗ v` to the intrinsic base change of `v`. -/
theorem lieTangentIsBaseChange_of_chart
    (hUaff : IsAffineOpen U) (hUone : G.one ⁻¹ᵁ U = ⊤)
    [Smooth G.hom] [IsDomain R] [IsPrincipalIdealRing R] :
    LieTangentIsBaseChangeStatement phi G := by
  letI : Algebra R R' := phi.hom.toAlgebra
  letI : Module R (LieTangent R' (G.baseChange (Spec.map phi))) :=
    Module.compHom _ (CommRingCat.Hom.hom phi)
  letI : IsScalarTower R R' (LieTangent R' (G.baseChange (Spec.map phi))) :=
    ⟨fun r s v => mul_smul (CommRingCat.Hom.hom phi r) s v⟩
  show IsBaseChange R' (lieTangentBaseChangeRestrict phi G)
  refine IsBaseChange.of_equiv
    ((LinearEquiv.baseChange R R' _ _ (linearEquiv U hUone hUaff)).trans
      ((bcLieEquiv phi G U hUaff hUone).trans
        (linearEquiv (bcOpens phi G U) (bcOpens_one phi G U hUone)
          (bcOpens_isAffineOpen phi G U hUaff)).symm)) ?_
  intro v
  show (linearEquiv (bcOpens phi G U) (bcOpens_one phi G U hUone)
      (bcOpens_isAffineOpen phi G U hUaff)).symm
        (bcLieEquiv phi G U hUaff hUone ((1 : R') ⊗ₜ[R] toLieAlg U hUone v)) = _
  rw [← toLieAlg_bcOpens phi G U hUaff hUone v]
  exact (linearEquiv (bcOpens phi G U) (bcOpens_one phi G U hUone)
    (bcOpens_isAffineOpen phi G U hUaff)).symm_apply_apply _

/-- **`Lie` commutes with base change** for a smooth group scheme over a local
principal ideal domain.  No chart has to be supplied: one is produced from the
identity section. -/
theorem lieTangentIsBaseChange
    [Smooth G.hom] [IsDomain R] [IsPrincipalIdealRing R] :
    LieTangentIsBaseChangeStatement phi G := by
  obtain ⟨U, hUaff, hUone⟩ :=
    LieTangent.exists_affineOpen_identitySection (R := R) (G := G)
  exact lieTangentIsBaseChange_of_chart phi G U hUaff hUone

omit [IsLocalRing R'] in
/-- Over a local principal ideal domain a smooth group scheme has free
intrinsic tangent module: it is finite and torsion-free. -/
theorem lieTangent_free (hUaff : IsAffineOpen U) (hUone : G.one ⁻¹ᵁ U = ⊤)
    [Smooth G.hom] [IsDomain R] [IsPrincipalIdealRing R] :
    Module.Free R (LieTangent R G) := by
  letI : Module.Finite R (LieTangent R G) := lieTangent_finite U hUone hUaff
  letI : Module.IsTorsionFree R (LieTangent R G) :=
    lieTangent_isTorsionFree U hUone hUaff
  exact Module.free_of_finite_type_torsion_free'

omit [IsLocalRing R'] in
/-- The same, with the chart produced from the identity section. -/
theorem lieTangent_free_finite [Smooth G.hom] [IsDomain R]
    [IsPrincipalIdealRing R] :
    Module.Free R (LieTangent R G) ∧ Module.Finite R (LieTangent R G) := by
  obtain ⟨V, hVaff, hVone⟩ :=
    LieTangent.exists_affineOpen_identitySection (R := R) (G := G)
  exact ⟨lieTangent_free G V hVaff hVone, lieTangent_finite V hVone hVaff⟩

end Naturality

end AffineIdentityChart
end Lie
end Va3
