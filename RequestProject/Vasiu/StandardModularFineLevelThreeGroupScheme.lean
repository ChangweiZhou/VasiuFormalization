import RequestProject.Vasiu.StandardModularFineLevelThreeSections
import RequestProject.Vasiu.ThreeTorsionSplitAlgebra

/-!
# The level-three group scheme of the universal family

Over the fine level-three base `S = Spec R`, `R = CoordinateRing`, the
universal Weierstrass family `E : Y² + a₁XY + a₃Y = X³` carries a three-torsion
subscheme `E[3]`, cut out inside `E` by the three-division polynomial.  Its
coordinate algebra is

`𝒪(E[3]) = R × R[X,Y]/(Y² + a₁XY + a₃Y - X³, Ψ₃)`,

the first factor being the zero section and the second the affine part.

This module constructs the morphism of `S`-schemes

`(ℤ/3ℤ)²_S ⟶ E[3]`

determined by the two universal sections `(0,0)` and `(C, B + C)` — the nine
points `mP + nQ` are all defined over `R`, and are written down explicitly in
`StandardModularFineLevelThreeSections` — and proves:

* it is an isomorphism (`levelBasisMorphism_isIso`);
* it is a morphism over the base `S` (`levelBasisOverMorphism`);
* its formation commutes with arbitrary base change; the compatibility of the
  evaluation map with an arbitrary ring map is `evalPt_baseChange_universal`
  below, and the full base-change square of schemes is
  `levelBasisMorphism_baseChange_square` in
  `RequestProject/Vasiu/StandardModularFineLevelThreeGroupSchemeBaseChange.lean`.

The cube root of unity `ζ = B / (B + C)` produced by the defining relation
`B³ = (B + C)³` is also recorded, together with the `μ₃`-valued determinant
pairing on `(ℤ/3ℤ)²` normalized by it.
-/

namespace VasiuICM
namespace StandardModularFineLevelThreeScheme

open ThreeTorsionSplitAlgebra CategoryTheory AlgebraicGeometry

noncomputable section

set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
/-! ## `3` is invertible on the fine level-three base -/

theorem three_isUnit_affine : IsUnit (3 : AffineRing) := by
  have h : IsUnit ((3 : ℚ)) := isUnit_iff_ne_zero.mpr (by norm_num)
  simpa only [map_ofNat] using! h.map (algebraMap ℚ AffineRing)

theorem three_isUnit : IsUnit (3 : CoordinateRing) := by
  simpa only [map_ofNat] using!
    three_isUnit_affine.map (algebraMap AffineRing CoordinateRing)

/-! ## The universal torsion data -/

/-- The universal family together with its eight explicit affine three-torsion
sections, packaged as split torsion data over the fine level-three base. -/
def universalTorsionData : TorsionData CoordinateRing where
  a1 := a1
  a3 := a3
  xs := xc
  ys := yc
  three_isUnit := three_isUnit
  xs_sub_isUnit h := xc_sub_isUnit h
  ys_sub_isUnit := yc_sub_isUnit
  equation k s := by
    have h := sectionEquation k s
    rw [WeierstrassCurve.Affine.equation_iff] at h
    have h' : yc k s ^ 2 + a1 * xc k * yc k s + a3 * yc k s
        = xc k ^ 3 + 0 * xc k ^ 2 + 0 * xc k + 0 := h
    linear_combination h'
  ys_sum := yc_add_yc

@[simp] theorem universalTorsionData_xs (k : Fin 4) :
    universalTorsionData.xs k = xc k := rfl

@[simp] theorem universalTorsionData_ys (k : Fin 4) (s : Bool) :
    universalTorsionData.ys k s = yc k s := rfl

/-- The affine part of the three-torsion subscheme of the universal family. -/
abbrev affineThreeTorsionAlgebra := universalTorsionData.Alg

/-- The coordinate algebra of the three-torsion group scheme `E[3]`: the zero
section together with the affine part. -/
abbrev threeTorsionAlgebra := CoordinateRing × affineThreeTorsionAlgebra

/-! ## Indexing the nine sections by `(ℤ/3ℤ)²` -/

/-- The index of `mP + nQ` among the origin and the eight affine sections. -/
def toIdx (g : ZMod 3 × ZMod 3) : Unit ⊕ (Fin 4 × Bool) :=
  if g.1 = 0 then
    (if g.2 = 0 then Sum.inl () else Sum.inr (1, decide (g.2 = 2)))
  else if g.2 = 0 then Sum.inr (0, decide (g.1 = 2))
  else if g.1 = g.2 then Sum.inr (2, decide (g.1 = 2))
  else Sum.inr (3, decide (g.1 = 2))

/-- The inverse indexing. -/
def ofIdx : Unit ⊕ (Fin 4 × Bool) → ZMod 3 × ZMod 3
  | Sum.inl _ => (0, 0)
  | Sum.inr (0, false) => (1, 0)
  | Sum.inr (0, true) => (2, 0)
  | Sum.inr (1, false) => (0, 1)
  | Sum.inr (1, true) => (0, 2)
  | Sum.inr (2, false) => (1, 1)
  | Sum.inr (2, true) => (2, 2)
  | Sum.inr (3, false) => (1, 2)
  | Sum.inr (3, true) => (2, 1)

theorem ofIdx_toIdx : ∀ g : ZMod 3 × ZMod 3, ofIdx (toIdx g) = g := by decide

theorem toIdx_ofIdx : ∀ i : Unit ⊕ (Fin 4 × Bool), toIdx (ofIdx i) = i := by
  decide

/-- `(ℤ/3ℤ)²` indexes the origin and the eight affine three-torsion sections. -/
def levelIndexEquiv : (ZMod 3 × ZMod 3) ≃ Unit ⊕ (Fin 4 × Bool) where
  toFun := toIdx
  invFun := ofIdx
  left_inv := ofIdx_toIdx
  right_inv := toIdx_ofIdx

/-! ## Evaluation at the nine universal sections -/

/-- Evaluation of a function on `E[3]` at the nine universal sections. -/
def totalPhiFun (z : threeTorsionAlgebra) :
    (ZMod 3 × ZMod 3) → CoordinateRing := fun g =>
  match toIdx g with
  | Sum.inl _ => z.1
  | Sum.inr i => universalTorsionData.evalPt i z.2

/-- Evaluation at the nine universal sections, as a ring homomorphism. -/
def totalPhi : threeTorsionAlgebra →+* ((ZMod 3 × ZMod 3) → CoordinateRing) where
  toFun := totalPhiFun
  map_one' := by
    funext g
    show totalPhiFun 1 g = 1
    simp only [totalPhiFun]
    cases toIdx g with
    | inl _ => rfl
    | inr i => show universalTorsionData.evalPt i 1 = 1; rw [map_one]
  map_mul' z w := by
    funext g
    show totalPhiFun (z * w) g = totalPhiFun z g * totalPhiFun w g
    simp only [totalPhiFun]
    cases toIdx g with
    | inl _ => rfl
    | inr i =>
      show universalTorsionData.evalPt i (z.2 * w.2)
        = universalTorsionData.evalPt i z.2 * universalTorsionData.evalPt i w.2
      rw [map_mul]
  map_zero' := by
    funext g
    show totalPhiFun 0 g = 0
    simp only [totalPhiFun]
    cases toIdx g with
    | inl _ => rfl
    | inr i => show universalTorsionData.evalPt i 0 = 0; rw [map_zero]
  map_add' z w := by
    funext g
    show totalPhiFun (z + w) g = totalPhiFun z g + totalPhiFun w g
    simp only [totalPhiFun]
    cases toIdx g with
    | inl _ => rfl
    | inr i =>
      show universalTorsionData.evalPt i (z.2 + w.2)
        = universalTorsionData.evalPt i z.2 + universalTorsionData.evalPt i w.2
      rw [map_add]

theorem totalPhi_apply_inl (z : threeTorsionAlgebra) (g : ZMod 3 × ZMod 3)
    (h : toIdx g = Sum.inl ()) : totalPhi z g = z.1 := by
  show totalPhiFun z g = z.1
  simp only [totalPhiFun, h]

theorem totalPhi_apply_inr (z : threeTorsionAlgebra) (g : ZMod 3 × ZMod 3)
    (i : Fin 4 × Bool) (h : toIdx g = Sum.inr i) :
    totalPhi z g = universalTorsionData.evalPt i z.2 := by
  show totalPhiFun z g = _
  simp only [totalPhiFun, h]

theorem totalPhi_injective : Function.Injective totalPhi := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro z hz
  have h0 : z.1 = 0 := by
    have := congrFun hz (ofIdx (Sum.inl ()))
    rw [totalPhi_apply_inl z _ (toIdx_ofIdx (Sum.inl ()))] at this
    exact this
  have h1 : z.2 = 0 := by
    refine universalTorsionData.Phi_injective ?_
    funext i
    have := congrFun hz (ofIdx (Sum.inr i))
    rw [totalPhi_apply_inr z _ i (toIdx_ofIdx (Sum.inr i))] at this
    simpa using! this
  exact Prod.ext h0 h1

theorem totalPhi_surjective : Function.Surjective totalPhi := by
  intro f
  obtain ⟨w, hw⟩ := universalTorsionData.Phi_surjective
    (fun i => f (ofIdx (Sum.inr i)))
  refine ⟨(f (ofIdx (Sum.inl ())), w), ?_⟩
  funext g
  rcases hi : toIdx g with u | i
  · rw [totalPhi_apply_inl _ g hi]
    have : ofIdx (Sum.inl ()) = g := by
      rw [← hi]
      cases u
      exact ofIdx_toIdx g
    rw [this]
  · rw [totalPhi_apply_inr _ g i hi]
    have hg : ofIdx (Sum.inr i) = g := by rw [← hi]; exact ofIdx_toIdx g
    have := congrFun hw i
    rw [← hg]
    exact this

/-- **The nine universal sections split the three-torsion algebra.** -/
def levelBasisRingEquiv :
    threeTorsionAlgebra ≃+* ((ZMod 3 × ZMod 3) → CoordinateRing) :=
  RingEquiv.ofBijective totalPhi ⟨totalPhi_injective, totalPhi_surjective⟩

/-! ## The morphism of `S`-schemes -/

/-- The constant group scheme `(ℤ/3ℤ)²_S`. -/
def constantLevelGroupScheme : Scheme :=
  Spec (CommRingCat.of ((ZMod 3 × ZMod 3) → CoordinateRing))

/-- The three-torsion subscheme `E[3]` of the universal family. -/
def threeTorsionScheme : Scheme := Spec (CommRingCat.of threeTorsionAlgebra)

/-- The morphism `(ℤ/3ℤ)²_S ⟶ E[3]` induced by the two universal level-three
sections. -/
def levelBasisMorphism : constantLevelGroupScheme ⟶ threeTorsionScheme :=
  Spec.map (CommRingCat.ofHom totalPhi)

instance totalPhi_ringCat_isIso : IsIso (CommRingCat.ofHom totalPhi) := by
  have h : CommRingCat.ofHom totalPhi
      = (RingEquiv.toCommRingCatIso levelBasisRingEquiv).hom := rfl
  rw [h]
  infer_instance

/-- **The universal basis is an isomorphism of finite group schemes.** -/
instance levelBasisMorphism_isIso : IsIso levelBasisMorphism := by
  unfold levelBasisMorphism
  infer_instance

/-- The structure morphism of `E[3]` over the fine level-three base. -/
def threeTorsionOver : threeTorsionScheme ⟶ Spec (CommRingCat.of CoordinateRing) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap CoordinateRing threeTorsionAlgebra))

/-- The structure morphism of the constant group scheme. -/
def constantLevelOver :
    constantLevelGroupScheme ⟶ Spec (CommRingCat.of CoordinateRing) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap CoordinateRing ((ZMod 3 × ZMod 3) → CoordinateRing)))

theorem totalPhi_algebraMap (r : CoordinateRing) :
    totalPhi (algebraMap CoordinateRing threeTorsionAlgebra r)
      = algebraMap CoordinateRing ((ZMod 3 × ZMod 3) → CoordinateRing) r := by
  funext g
  rcases hi : toIdx g with u | i
  · rw [totalPhi_apply_inl _ g hi]
    rfl
  · rw [totalPhi_apply_inr _ g i hi]
    show universalTorsionData.evalPt i (universalTorsionData.am r) = _
    rw [TorsionData.evalPt_am]
    rfl

/-- The universal basis morphism is a morphism over the fine level-three
base. -/
theorem levelBasisMorphism_over :
    levelBasisMorphism ≫ threeTorsionOver = constantLevelOver := by
  unfold levelBasisMorphism threeTorsionOver constantLevelOver
  rw [← Spec.map_comp]
  congr 1
  ext r
  exact congrFun (totalPhi_algebraMap r) _

/-- The universal basis, as a morphism of `S`-schemes. -/
def levelBasisOverMorphism :
    Over.mk constantLevelOver ⟶ Over.mk threeTorsionOver :=
  Over.homMk levelBasisMorphism levelBasisMorphism_over

/-! ## Arbitrary base change of the universal three-torsion basis -/

section BaseChange

variable {R' : Type*} [CommRing R'] (φ : CoordinateRing →+* R')

/-- The base-changed family has as its `x`-coordinates exactly the pullbacks of
the universal `x`-coordinates. -/
theorem mapData_universal_xs (k : Fin 4) :
    (universalTorsionData.mapData φ).xs k = φ (xc k) := rfl

/-- The base-changed family has as its `y`-coordinates exactly the pullbacks of
the universal `y`-coordinates: the marked sections pull back to the marked
sections. -/
theorem mapData_universal_ys (k : Fin 4) (s : Bool) :
    (universalTorsionData.mapData φ).ys k s = φ (yc k s) := rfl

/-- **Arbitrary base-change compatibility of the universal level-three
basis.**  Evaluating at a universal section and then pulling back along an
arbitrary ring map `φ` agrees with pulling back the family first and evaluating
at the corresponding section of the pulled-back family. -/
theorem evalPt_baseChange_universal (i : Fin 4 × Bool)
    (z : affineThreeTorsionAlgebra) :
    (universalTorsionData.mapData φ).evalPt i
        (universalTorsionData.baseChange φ z)
      = φ (universalTorsionData.evalPt i z) :=
  universalTorsionData.evalPt_baseChange φ i z

/-- The splitting isomorphism of the base-changed family is the base change of
the splitting isomorphism. -/
theorem equivPi_baseChange_universal (z : affineThreeTorsionAlgebra) :
    (universalTorsionData.mapData φ).equivPi
        (universalTorsionData.baseChange φ z)
      = fun i => φ (universalTorsionData.equivPi z i) :=
  universalTorsionData.equivPi_baseChange φ z

end BaseChange

/-! ## The primitive cube root of unity carried by the level structure -/

/-- The inverse of the unit `B + C`. -/
def bcInv : CoordinateRing := ((b_add_c_isUnit.unit)⁻¹ : CoordinateRingˣ)

theorem bc_mul_bcInv : (b + c) * bcInv = 1 :=
  b_add_c_isUnit.mul_val_inv

/-- The cube root of unity `ζ = B/(B+C)` encoded by the defining relation
`B³ = (B + C)³` of the fine level-three base. -/
def zeta : CoordinateRing := b * bcInv

theorem zeta_pow_three : zeta ^ 3 = 1 := by
  have h : ((b + c) * bcInv) ^ 3 = 1 := by rw [bc_mul_bcInv, one_pow]
  calc zeta ^ 3 = b ^ 3 * bcInv ^ 3 := by rw [zeta, mul_pow]
    _ = (b + c) ^ 3 * bcInv ^ 3 := by rw [coordinate_relation]
    _ = ((b + c) * bcInv) ^ 3 := by rw [mul_pow]
    _ = 1 := h

theorem bcInv_isUnit : IsUnit bcInv := Units.isUnit _

theorem zeta_sub_one_isUnit : IsUnit (zeta - 1) := by
  have h : zeta - 1 = -(c * bcInv) := by
    have hz : zeta - 1 = b * bcInv - (b + c) * bcInv := by
      rw [bc_mul_bcInv, zeta]
    rw [hz]; ring
  rw [h]
  exact (c_isUnit.mul bcInv_isUnit).neg

theorem zeta_ne_one : zeta ≠ 1 := by
  intro h
  have h0 : zeta - 1 = 0 := by rw [h, sub_self]
  exact (zeta_sub_one_isUnit.ne_zero) h0

/-- `ζ` is a *primitive* cube root of unity: it satisfies the cyclotomic
relation `ζ² + ζ + 1 = 0`. -/
theorem zeta_cyclotomic : zeta ^ 2 + zeta + 1 = 0 := by
  refine zeta_sub_one_isUnit.mul_right_eq_zero.mp ?_
  have h := zeta_pow_three
  linear_combination h

/-! ## The determinant pairing normalized by `ζ` -/

/-- `ζ` raised to a `ℤ/3ℤ`-exponent. -/
def zetaPow (m : ZMod 3) : CoordinateRing := zeta ^ m.val

theorem zetaPow_zero : zetaPow 0 = 1 := by
  show zeta ^ 0 = 1
  exact pow_zero zeta

theorem zetaPow_one : zetaPow 1 = zeta := by
  show zeta ^ 1 = zeta
  exact pow_one zeta

theorem zetaPow_two : zetaPow 2 = zeta ^ 2 := rfl

theorem zetaPow_add (m n : ZMod 3) :
    zetaPow (m + n) = zetaPow m * zetaPow n := by
  have hm : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have h3 := zeta_pow_three
  rcases hm m with rfl | rfl | rfl <;> rcases hm n with rfl | rfl | rfl
  · show zeta ^ 0 = zeta ^ 0 * zeta ^ 0
    ring
  · show zeta ^ 1 = zeta ^ 0 * zeta ^ 1
    ring
  · show zeta ^ 2 = zeta ^ 0 * zeta ^ 2
    ring
  · show zeta ^ 1 = zeta ^ 1 * zeta ^ 0
    ring
  · show zeta ^ 2 = zeta ^ 1 * zeta ^ 1
    ring
  · show zeta ^ 0 = zeta ^ 1 * zeta ^ 2
    linear_combination -h3
  · show zeta ^ 2 = zeta ^ 2 * zeta ^ 0
    ring
  · show zeta ^ 0 = zeta ^ 2 * zeta ^ 1
    linear_combination -h3
  · show zeta ^ 1 = zeta ^ 2 * zeta ^ 2
    linear_combination (-zeta) * h3

/-- The `μ₃`-valued alternating pairing on the constant group scheme
`(ℤ/3ℤ)²_S`, normalized so that the pairing of the universal basis is the
primitive cube root `ζ = B/(B+C)` carried by the base.

The pairing is the determinant pairing of `(ℤ/3ℤ)²` composed with the
identification of `μ₃(R)` with the powers of `ζ`; it is the pairing that the
Weil pairing of the two universal sections must induce, and its value on the
universal basis is exactly the root of `B³ = (B+C)³`. -/
def levelPairing (g h : ZMod 3 × ZMod 3) : CoordinateRing :=
  zetaPow (g.1 * h.2 - g.2 * h.1)

/-- **The pairing of the universal basis is the cube root encoded by
`B³ = (B+C)³`.** -/
theorem levelPairing_basis : levelPairing (1, 0) (0, 1) = zeta := by
  show zetaPow ((1 : ZMod 3) * 1 - 0 * 0) = zeta
  rw [show ((1 : ZMod 3) * 1 - 0 * 0) = 1 by ring]
  exact zetaPow_one

theorem levelPairing_self (g : ZMod 3 × ZMod 3) : levelPairing g g = 1 := by
  show zetaPow (g.1 * g.2 - g.2 * g.1) = 1
  rw [show g.1 * g.2 - g.2 * g.1 = 0 by ring]
  exact zetaPow_zero

theorem levelPairing_mul_swap (g h : ZMod 3 × ZMod 3) :
    levelPairing g h * levelPairing h g = 1 := by
  show zetaPow _ * zetaPow _ = 1
  rw [← zetaPow_add, show (g.1 * h.2 - g.2 * h.1) + (h.1 * g.2 - h.2 * g.1)
    = 0 by ring]
  exact zetaPow_zero

theorem levelPairing_add_left (g₁ g₂ h : ZMod 3 × ZMod 3) :
    levelPairing (g₁ + g₂) h = levelPairing g₁ h * levelPairing g₂ h := by
  show zetaPow _ = zetaPow _ * zetaPow _
  rw [← zetaPow_add]
  congr 1
  show (g₁.1 + g₂.1) * h.2 - (g₁.2 + g₂.2) * h.1
    = (g₁.1 * h.2 - g₁.2 * h.1) + (g₂.1 * h.2 - g₂.2 * h.1)
  ring

theorem levelPairing_add_right (g h₁ h₂ : ZMod 3 × ZMod 3) :
    levelPairing g (h₁ + h₂) = levelPairing g h₁ * levelPairing g h₂ := by
  show zetaPow _ = zetaPow _ * zetaPow _
  rw [← zetaPow_add]
  congr 1
  show g.1 * (h₁.2 + h₂.2) - g.2 * (h₁.1 + h₂.1)
    = (g.1 * h₁.2 - g.2 * h₁.1) + (g.1 * h₂.2 - g.2 * h₂.1)
  ring

theorem zetaPow_eq_one_iff (m : ZMod 3) : zetaPow m = 1 ↔ m = 0 := by
  constructor
  · intro h
    have hm : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases hm m with rfl | rfl | rfl
    · rfl
    · exact absurd (zetaPow_one ▸ h) zeta_ne_one
    · have h2 : zeta ^ 2 = 1 := by rw [← zetaPow_two]; exact h
      exact absurd
        (by linear_combination (-zeta) * h2 + zeta_pow_three : zeta = 1)
        zeta_ne_one
  · rintro rfl
    exact zetaPow_zero

/-- **Nondegeneracy of the normalized pairing.** -/
theorem levelPairing_nondegenerate {g : ZMod 3 × ZMod 3} (hg : g ≠ 0) :
    ∃ h : ZMod 3 × ZMod 3, levelPairing g h ≠ 1 := by
  have hne : g.1 ≠ 0 ∨ g.2 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hg (Prod.ext hcon.1 hcon.2)
  rcases hne with h1 | h2
  · refine ⟨(0, 1), ?_⟩
    intro hcon
    have : g.1 * 1 - g.2 * 0 = 0 := (zetaPow_eq_one_iff _).mp hcon
    exact h1 (by simpa using! this)
  · refine ⟨(1, 0), ?_⟩
    intro hcon
    have : g.1 * 0 - g.2 * 1 = 0 := (zetaPow_eq_one_iff _).mp hcon
    exact h2 (by simpa using! neg_eq_zero.mp (by simpa using! this))

end

end StandardModularFineLevelThreeScheme
end VasiuICM
