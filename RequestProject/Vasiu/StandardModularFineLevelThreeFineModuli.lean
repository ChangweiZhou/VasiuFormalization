import RequestProject.Vasiu.StandardModularFineLevelThreeClassifyingMap
import RequestProject.Vasiu.StandardModularFineLevelThreeGroupSchemeBaseChange
import RequestProject.Vasiu.StandardModularFineLevelThreeLevelStructureBaseChange

/-!
# Base change of marked level-three data and the universal marked family

This module assembles the functor-of-points statement for the fixed fine
level-three scheme.  It contains

* the base change `MarkedLevelThree.mapData φ` of marked level-three data along an
  arbitrary ring homomorphism, and the **naturality** of the constructed
  normalization and parameters, proved from the rigidity theorem;
* the **universal marked family** `universalMarked` over the fixed fine
  level-three coordinate ring, whose constructed parameters are the coordinates
  `B` and `C` themselves and whose constructed normalization is the identity;
* the extensionality principle for `ℚ`-algebra maps out of the fine level-three
  coordinate ring: such a map is determined by the images of `B` and `C`.

It imports the scheme-level level-three group-scheme modules, whose universal
basis morphism `levelBasisMorphism`, its `IsIso` instance, its arbitrary
base-change square `levelBasisMorphism_baseChange_square` and the associated
`μ₃`-pairing are the level structure carried by the universal family.

The marking of the universal family is *proved* to be a full level-three
structure at the level of group schemes, in
`universalMarked_full_level_three`: the two marked sections of
`universalMarked` are the two universal sections inducing the isomorphism of
group schemes `levelBasisGroupHom : (ℤ/3ℤ)²_S ⟶ E[3]`, that isomorphism is
stable under arbitrary base change, and the Weil pairing of the marked basis is
the primitive cube root of unity encoded by `B³ = (B+C)³`.
-/

namespace VasiuICM

open LevelThreeNormalForm WeierstrassCurve

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

namespace LevelThreeNormalForm

/-! ## Base change of marked data -/

section BaseChange

variable {A A' : Type*} [CommRing A] [CommRing A'] (φ : A →+* A')

theorem normalForm_map (a1 a3 : A) :
    (normalForm a1 a3).map φ = normalForm (φ a1) (φ a3) := by
  refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_ <;>
    simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, normalForm_a₁, normalForm_a₂,
      normalForm_a₃, normalForm_a₄, normalForm_a₆, map_zero]

theorem tangentDen_map (W : WeierstrassCurve A) (x y : A) :
    tangentDen (W.map φ) (φ x) (φ y) = φ (tangentDen W x y) := by
  simp only [tangentDen, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃, map_add,
    map_mul, map_ofNat]

theorem tangentNum_map (W : WeierstrassCurve A) (x y : A) :
    tangentNum (W.map φ) (φ x) (φ y) = φ (tangentNum W x y) := by
  simp only [tangentNum, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₄, map_add, map_sub, map_mul, map_pow, map_ofNat]

theorem onCurve_map {W : WeierstrassCurve A} {x y : A} (h : OnCurve W x y) :
    OnCurve (W.map φ) (φ x) (φ y) := by
  simp only [OnCurve, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆]
  simp only [OnCurve] at h
  have h' := congrArg φ h
  simpa only [map_add, map_mul, map_pow] using! h'

theorem isOrderThree_map {W : WeierstrassCurve A} {x y : A} (h : IsOrderThree W x y) :
    IsOrderThree (W.map φ) (φ x) (φ y) := by
  simp only [IsOrderThree, tangentDen_map, tangentNum_map, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂]
  simp only [IsOrderThree] at h
  have h' := congrArg φ h
  simpa only [map_add, map_mul, map_pow, map_ofNat] using! h'

theorem vcX_map (V : VariableChange A) (x : A) :
    vcX (VariableChange.map V φ) (φ x) = φ (vcX V x) := by
  simp only [vcX, VariableChange.map, Units.coe_map_inv, MonoidHom.coe_coe, map_mul,
    map_pow, map_sub]

theorem vcY_map (V : VariableChange A) (x y : A) :
    vcY (VariableChange.map V φ) (φ x) (φ y) = φ (vcY V x y) := by
  simp only [vcY, VariableChange.map, Units.coe_map_inv, MonoidHom.coe_coe, map_mul,
    map_pow, map_sub]

namespace MarkedLevelThree

/-- Base change of marked level-three data along an arbitrary ring homomorphism. -/
def mapData (M : MarkedLevelThree A) : MarkedLevelThree A' where
  W := M.W.map φ
  x₁ := φ M.x₁
  y₁ := φ M.y₁
  x₂ := φ M.x₂
  y₂ := φ M.y₂
  three_isUnit := by simpa only [map_ofNat] using! M.three_isUnit.map φ
  delta_isUnit := by
    rw [WeierstrassCurve.map_Δ]
    exact M.delta_isUnit.map φ
  onCurve₁ := onCurve_map φ M.onCurve₁
  onCurve₂ := onCurve_map φ M.onCurve₂
  tangent₁_isUnit := by rw [tangentDen_map]; exact M.tangent₁_isUnit.map φ
  tangent₂_isUnit := by rw [tangentDen_map]; exact M.tangent₂_isUnit.map φ
  xsub_isUnit := by rw [← map_sub]; exact M.xsub_isUnit.map φ
  orderThree₁ := isOrderThree_map φ M.orderThree₁
  orderThree₂ := isOrderThree_map φ M.orderThree₂

@[simp] theorem mapData_W (M : MarkedLevelThree A) : (M.mapData φ).W = M.W.map φ := rfl
@[simp] theorem mapData_x₁ (M : MarkedLevelThree A) : (M.mapData φ).x₁ = φ M.x₁ := rfl
@[simp] theorem mapData_y₁ (M : MarkedLevelThree A) : (M.mapData φ).y₁ = φ M.y₁ := rfl
@[simp] theorem mapData_x₂ (M : MarkedLevelThree A) : (M.mapData φ).x₂ = φ M.x₂ := rfl
@[simp] theorem mapData_y₂ (M : MarkedLevelThree A) : (M.mapData φ).y₂ = φ M.y₂ := rfl

/-- **Naturality of the constructed normalization under arbitrary base change.** -/
theorem mapData_normalize (M : MarkedLevelThree A) :
    VariableChange.map M.normalize φ = (M.mapData φ).normalize ∧
      φ M.paramC = (M.mapData φ).paramC ∧ φ M.paramB = (M.mapData φ).paramB := by
  refine (M.mapData φ).normalize_unique (V := VariableChange.map M.normalize φ)
    (B := φ M.paramB) (C := φ M.paramC) ?_ ?_ ?_ ?_ ?_
  · rw [mapData_x₁, vcX_map, M.normalize_first.1, map_zero]
  · rw [mapData_x₁, mapData_y₁, vcY_map, M.normalize_first.2, map_zero]
  · rw [mapData_x₂, vcX_map, M.normalize_second.1]
  · rw [mapData_x₂, mapData_y₂, vcY_map, M.normalize_second.2, map_add]
  · rw [mapData_W, map_variableChange, M.normalize_smul, normalForm_map]
    simp only [map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one]

theorem mapData_paramC (M : MarkedLevelThree A) :
    (M.mapData φ).paramC = φ M.paramC := (M.mapData_normalize φ).2.1.symm

theorem mapData_paramB (M : MarkedLevelThree A) :
    (M.mapData φ).paramB = φ M.paramB := (M.mapData_normalize φ).2.2.symm

end MarkedLevelThree

end BaseChange

theorem vcX_one {A : Type*} [CommRing A] (x : A) : vcX 1 x = x := by
  simp [vcX, VariableChange.one_def]

theorem vcY_one {A : Type*} [CommRing A] (x y : A) : vcY 1 x y = y := by
  simp [vcY, VariableChange.one_def]

end LevelThreeNormalForm

namespace StandardModularFineLevelThreeScheme

/-! ## The universal marked family -/

theorem universalCurve_eq_normalForm :
    universalCurve = normalForm (3 * c - 1) (-3 * c ^ 2 - b - 3 * b * c) :=
  WeierstrassCurve.ext a1_formula rfl a3_formula rfl rfl

theorem universal_tangentDen_first : tangentDen universalCurve 0 0 = a3 := by
  simp [tangentDen, universalCurve]

theorem universal_tangentDen_second :
    tangentDen universalCurve c (b + c) = tangentDenominator := by
  simp only [tangentDen, universalCurve]
  exact tangent_sum_eq

theorem universal_tangentNum_second :
    tangentNum universalCurve c (b + c) = tangentDen universalCurve c (b + c) := by
  simp only [tangentNum, tangentDen, universalCurve]
  rw [a1_formula, a3_formula]
  ring

/-- **The universal marked level-three family** over the fixed fine level-three
coordinate ring: the universal Weierstrass equation together with its two
universal sections `(0,0)` and `(C, B + C)`. -/
def universalMarked : MarkedLevelThree CoordinateRing where
  W := universalCurve
  x₁ := 0
  y₁ := 0
  x₂ := c
  y₂ := b + c
  three_isUnit := three_isUnit
  delta_isUnit := by
    have h := universalCurve_isElliptic
    rwa [WeierstrassCurve.isElliptic_iff] at h
  onCurve₁ := (onCurve_iff _ _ _).mp firstLevelPoint_onCurve
  onCurve₂ := (onCurve_iff _ _ _).mp secondLevelPoint_onCurve
  tangent₁_isUnit := by rw [universal_tangentDen_first]; exact a3_isUnit
  tangent₂_isUnit := by
    rw [universal_tangentDen_second]; exact tangentDenominator_isUnit
  xsub_isUnit := by rw [sub_zero]; exact c_isUnit
  orderThree₁ := by
    simp only [IsOrderThree, tangentNum, tangentDen, universalCurve]
    ring
  orderThree₂ := by
    simp only [IsOrderThree]
    rw [universal_tangentNum_second]
    have ha : universalCurve.a₁ = 3 * c - 1 := a1_formula
    have hb2 : universalCurve.a₂ = 0 := rfl
    rw [ha, hb2]
    ring

@[simp] theorem universalMarked_W : universalMarked.W = universalCurve := rfl
@[simp] theorem universalMarked_x₁ : universalMarked.x₁ = 0 := rfl
@[simp] theorem universalMarked_y₁ : universalMarked.y₁ = 0 := rfl
@[simp] theorem universalMarked_x₂ : universalMarked.x₂ = c := rfl
@[simp] theorem universalMarked_y₂ : universalMarked.y₂ = b + c := rfl

/-- **The universal marked family is already normalized**: its constructed
parameters are the coordinates `B` and `C` of the fine level-three base, and its
constructed normalization is the identity. -/
theorem universalMarked_normalize :
    (1 : VariableChange CoordinateRing) = universalMarked.normalize ∧
      c = universalMarked.paramC ∧ b = universalMarked.paramB := by
  refine universalMarked.normalize_unique (V := 1) (B := b) (C := c) ?_ ?_ ?_ ?_ ?_
  · rw [universalMarked_x₁, vcX_one]
  · rw [universalMarked_x₁, universalMarked_y₁, vcY_one]
  · rw [universalMarked_x₂, vcX_one]
  · rw [universalMarked_x₂, universalMarked_y₂, vcY_one]
  · rw [universalMarked_W, one_smul]
    exact universalCurve_eq_normalForm

theorem universalMarked_paramC : universalMarked.paramC = c :=
  universalMarked_normalize.2.1.symm

theorem universalMarked_paramB : universalMarked.paramB = b :=
  universalMarked_normalize.2.2.symm

/-! ## The marking of the universal family is a full level-three structure -/

/-- The first marked section of the universal marked family is the first
universal section of the group scheme `E[3]`. -/
theorem universalMarked_first_section :
    (secX (0, false), secY (0, false)) = (universalMarked.x₁, universalMarked.y₁) :=
  rfl

/-- The second marked section of the universal marked family is the second
universal section of the group scheme `E[3]`. -/
theorem universalMarked_second_section :
    (secX (1, false), secY (1, false)) = (universalMarked.x₂, universalMarked.y₂) := by
  refine Prod.ext rfl ?_
  show yc 1 false = b + c
  rw [b_eq_c_mul_tParam]
  simp only [yc]
  ring

/-- **The marking of the universal family is a full level-three structure at the
scheme level.**  The two marked sections of `universalMarked` are exactly the
two universal sections `P` and `Q`; the morphism of finite group schemes
`(ℤ/3ℤ)²_S ⟶ E[3]` they induce is an isomorphism; that isomorphism is stable
under an arbitrary base change of the universal family; and the Weil pairing of
the marked basis is the primitive cube root of unity encoded by the defining
relation `B³ = (B+C)³` of the base. -/
theorem universalMarked_full_level_three :
    (secX (0, false), secY (0, false)) = (universalMarked.x₁, universalMarked.y₁) ∧
      (secX (1, false), secY (1, false)) = (universalMarked.x₂, universalMarked.y₂) ∧
      AffineGroupHopf.Hom.IsIsomorphism levelBasisGroupHom ∧
      (∀ (R' : Type) [CommRing R'] (φ : CoordinateRing →+* R'),
        AffineGroupHopf.Hom.IsIsomorphism
          (genLevelBasisGroupHom (universalTorsionData.mapData φ))) ∧
      weilPairing (Sum.inr (1, false)) * b = b + c :=
  ⟨universalMarked_first_section, universalMarked_second_section,
    levelBasisGroupHom_isIso,
    fun _ _ φ => baseChangedLevelBasisGroupHom_isIso φ,
    weilPairing_mul_b admissible_S01⟩

/-! ## Maps out of the fine level-three coordinate ring are determined by `B` and `C` -/

theorem coordinateRing_algHom_ext {A : Type*} [CommRing A] [Algebra ℚ A]
    (f g : CoordinateRing →ₐ[ℚ] A) (hb : f b = g b) (hc : f c = g c) : f = g := by
  have key : (f : CoordinateRing →+* A).comp (algebraMap AffineRing CoordinateRing)
      = (g : CoordinateRing →+* A).comp (algebraMap AffineRing CoordinateRing) := by
    refine RingHom.ext fun z => ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    induction p using MvPolynomial.induction_on with
    | C q =>
      have h : (Ideal.Quotient.mk levelIdeal) (MvPolynomial.C q)
          = algebraMap ℚ AffineRing q := rfl
      simp only [RingHom.coe_comp, Function.comp_apply, h, ← IsScalarTower.algebraMap_apply]
      show f (algebraMap ℚ CoordinateRing q) = g (algebraMap ℚ CoordinateRing q)
      rw [f.commutes, g.commutes]
    | add p q hp hq =>
      rw [RingHom.map_add (Ideal.Quotient.mk levelIdeal), RingHom.map_add, RingHom.map_add, hp, hq]
    | mul_X p n hp =>
      have hm : (Ideal.Quotient.mk levelIdeal) (p * MvPolynomial.X n)
          = (Ideal.Quotient.mk levelIdeal) p * (Ideal.Quotient.mk levelIdeal) (MvPolynomial.X n) :=
        RingHom.map_mul (Ideal.Quotient.mk levelIdeal) p (MvPolynomial.X n)
      rw [hm, RingHom.map_mul, RingHom.map_mul, hp]
      refine congrArg (HMul.hMul _) ?_
      match n with
      | 0 => exact hb
      | 1 => exact hc
  have hfg := IsLocalization.ringHom_ext (Submonoid.powers denominatorBase) key
  exact AlgHom.ext fun x => congrArg (fun h : CoordinateRing →+* A => h x) hfg

end StandardModularFineLevelThreeScheme

end

end VasiuICM
