import RequestProject.Vasiu.UniformTrisectionStep
import RequestProject.Foundations.IndependenceLift

/-!
# The recursive tower `Y(3ⁿ)` from the uniform trisection step

Iteration 3, track B (`docs/ITERATION_03_LOG.md`).  A `TowerLevel` is a ring `S` with a scaled
level-three curve `Y² + 3αXY + (α³ - 1)Y = X³` (scaling `λ`, `λa₁ = 3α`, `λ³a₃ = α³ - 1`) and a
basis `(P, Q)` given by scaled coordinates whose `Y` and `D = 2Y + 3αX + α³ - 1` are units.
`TowerLevel.next` trisects both basis points with `UniformTrisectionStep.Tri2`.

* The unit conditions propagate: at every field point, `y(P') = 0` would force `P' = (0,0)`,
  hence `R = 3P' = 0`; `D(P') = 0` would force `2P' = 0`, hence `R = P'` and `D(R) = 0`.
* `TowerLevel.Indep k` (fibrewise independence of order `3ᵏ`) propagates to `k + 1`
  (`TowerLevel.indep_next`).
* `TowerLevel.iterate n` is the recursive tower; `next` is finite étale and surjective.
-/

set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedSectionVars false

namespace VasiuICM
namespace UniformTrisection

open PolyNormalForm TripleFormula WeierstrassCurve WeierstrassCurve.Affine

/-! ## Ring maps commute with the trisection formulas -/

section Maps

variable {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')

theorem ev1_map (a : S) (p : List Int) : f (ev1 a p) = ev1 (f a) p := by
  rw [ev1, peval_map]; congr 1; funext n; simp

theorem ev2_map (a w : S) (p : List (List Int)) : f (ev2 a w p) = ev2 (f a) (f w) p := by
  rw [ev2, peval_map]; congr 1; funext b; exact ev1_map f a b

theorem ev3_map (a w u : S) (p : List (List (List Int))) :
    f (ev3 a w u p) = ev3 (f a) (f w) (f u) p := by
  rw [ev3, peval_map]; congr 1; funext b; exact ev2_map f a w b

theorem ev4_map (a w u t : S) (p : List (List (List (List Int)))) :
    f (ev4 a w u t p) = ev4 (f a) (f w) (f u) (f t) p := by
  rw [ev4, peval_map]; congr 1; funext b; exact ev3_map f a w u b

theorem ev5_map (a w u t v : S) (p : E5) :
    f (ev5 a w u t v p) = ev5 (f a) (f w) (f u) (f t) (f v) p := by
  rw [ev5, peval_map]; congr 1; funext b; exact ev4_map f a w u t b

theorem map_xP (a w u t v : S) : f (xP a w u t v) = xP (f a) (f w) (f u) (f t) (f v) :=
  ev5_map f a w u t v Xp

theorem map_yP (a w u t v : S) : f (yP a w u t v) = yP (f a) (f w) (f u) (f t) (f v) :=
  ev5_map f a w u t v Yp

end Maps

/-! ## Field facts on `y² + a₁xy + a₃y = x³` -/

section FieldW

variable {F : Type} [Field F] [DecidableEq F] {a1 a3 : F}

theorem origin_three (ha3 : a3 ≠ 0) (h : (W a1 a3).toAffine.Nonsingular 0 0) :
    3 • Point.some _ _ h = 0 := by
  have hy : (0 : F) ≠ (W a1 a3).toAffine.negY 0 0 := by
    simp only [negY, W_a₁, W_a₃]; intro h0; exact ha3 (by linear_combination h0)
  have hslope : (W a1 a3).toAffine.slope 0 0 0 0 = 0 := by
    rw [slope_of_Y_ne rfl hy]; simp
  have h2 : Point.some _ _ h + Point.some _ _ h = -Point.some _ _ h := by
    rw [Point.add_self_of_Y_ne' hy]
    exact congrArg Neg.neg (some_eq_some' a1 a3 _ _ (by simp [hslope]) (by simp [hslope]))
  rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul, h2, neg_add_cancel]

/-- A trisection of an affine point has nonzero `y`. -/
theorem y_ne_zero_of_trisect (ha3 : a3 ≠ 0) {x y xR yR : F}
    (h : (W a1 a3).toAffine.Nonsingular x y) (hR : (W a1 a3).toAffine.Nonsingular xR yR)
    (e : 3 • Point.some _ _ h = Point.some _ _ hR) : y ≠ 0 := by
  intro hy0
  subst hy0
  have eq := h.left
  rw [equation_iff] at eq
  simp only [W_a₁, W_a₂, W_a₃, W_a₄, W_a₆] at eq
  have hx : x = 0 := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp (by linear_combination -eq)
  subst hx
  rw [origin_three ha3] at e
  exact Point.some_ne_zero hR e.symm

/-- A trisection of a point that is not `2`-torsion is not `2`-torsion. -/
theorem D_ne_zero_of_trisect {x y xR yR : F}
    (h : (W a1 a3).toAffine.Nonsingular x y) (hR : (W a1 a3).toAffine.Nonsingular xR yR)
    (e : 3 • Point.some _ _ h = Point.some _ _ hR) (hDR : 2 * yR + a1 * xR + a3 ≠ 0) :
    2 * y + a1 * x + a3 ≠ 0 := by
  intro hD
  have hy : (W a1 a3).toAffine.negY x y = y := by
    simp only [negY, W_a₁, W_a₃]; linear_combination -hD
  have hneg : -Point.some _ _ h = Point.some _ _ h := by
    rw [Point.neg_some]; exact some_eq_some' a1 a3 _ _ rfl hy
  have h3 : 3 • Point.some _ _ h = Point.some _ _ h := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul]
    nth_rewrite 2 [← hneg]; rw [add_neg_cancel, zero_add]
  rw [h3] at e
  simp only [Point.some.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact hDR hD

/-- Points given by scaled coordinates on the scaled equation are nonsingular. -/
theorem nonsingular_of_scaled {lam al X Y : F} (h3 : (3 : F) ≠ 0) (hl : lam ≠ 0)
    (hA1 : lam * a1 = 3 * al) (hA3 : lam ^ 3 * a3 = al ^ 3 - 1) (hA : al ^ 3 - 1 ≠ 0)
    (heq : Y ^ 2 + 3 * al * X * Y + (al ^ 3 - 1) * Y = X ^ 3) :
    (W a1 a3).toAffine.Nonsingular (X / lam ^ 2) (Y / lam ^ 3) := by
  have hΔ : (W a1 a3).Δ ≠ 0 := by
    rw [delta_W]; intro h0
    have h12 : lam ^ 12 * (a3 ^ 3 * (a1 ^ 3 - 27 * a3)) =
        (lam ^ 3 * a3) ^ 3 * ((lam * a1) ^ 3 - 27 * (lam ^ 3 * a3)) := by ring
    rw [h0, mul_zero, hA1, hA3] at h12
    have : 27 * (al ^ 3 - 1) ^ 3 = 0 := by linear_combination -h12
    rcases mul_eq_zero.mp this with h | h
    · exact h3 (by
        have : (27 : F) = 3 ^ 3 := by norm_num
        rw [this] at h; exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp h)
    · exact hA (pow_eq_zero_iff (n := 3) (by norm_num) |>.mp h)
  exact ((W a1 a3).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
    ((equation_scaled_iff a1 a3 hl X Y).mpr (by rw [hA1, hA3]; linear_combination heq))

end FieldW

/-! ## Tower levels -/

/-- A level of the tower: a scaled level-three curve over `S` with a marked basis whose `Y` and
`D` are units. -/
structure TowerLevel where
  S : Type
  [ring : CommRing S]
  lam : S
  a1 : S
  a3 : S
  al : S
  w : S
  XP : S
  YP : S
  XQ : S
  YQ : S
  hlam : IsUnit lam
  hA1 : lam * a1 = 3 * al
  hA3 : lam ^ 3 * a3 = al ^ 3 - 1
  h3 : IsUnit (3 : S)
  hw : w ^ 2 + w + 1 = 0
  hA : IsUnit (al ^ 3 - 1)
  eqP : YP ^ 2 + 3 * al * XP * YP + (al ^ 3 - 1) * YP = XP ^ 3
  eqQ : YQ ^ 2 + 3 * al * XQ * YQ + (al ^ 3 - 1) * YQ = XQ ^ 3
  uP : IsUnit YP
  uQ : IsUnit YQ
  dP : IsUnit (2 * YP + 3 * al * XP + (al ^ 3 - 1))
  dQ : IsUnit (2 * YQ + 3 * al * XQ + (al ^ 3 - 1))

attribute [instance] TowerLevel.ring

namespace TowerLevel

variable (L : TowerLevel)

/-- The trisection algebra of `P`. -/
abbrev T : Type := Tri L.al L.w L.XP L.YP L.uP
/-- The next level's ring: trisect `P`, then `Q`. -/
abbrev T2 : Type := Tri2 L.al L.w L.XP L.YP L.XQ L.YQ L.uP L.uQ

/-- `Q`'s trisection data over `T`, as a `Tri` over `T` (definitionally `T2`). -/
abbrev TQ : Type :=
  Tri (algebraMap L.S L.T L.al) (algebraMap L.S L.T L.w) (algebraMap L.S L.T L.XQ)
    (algebraMap L.S L.T L.YQ) (L.uQ.map (algebraMap L.S L.T))

/-- The new `P` in `T`. -/
noncomputable def xPT : L.T :=
  xP (algebraMap L.S L.T L.al) (algebraMap L.S L.T L.w) (u2 L.uP)
    (algebraMap (Tri1 L.YP) L.T (tt L.XP L.YP L.uP)) (vv L.al L.w L.XP L.YP L.uP)
noncomputable def yPT : L.T :=
  yP (algebraMap L.S L.T L.al) (algebraMap L.S L.T L.w) (u2 L.uP)
    (algebraMap (Tri1 L.YP) L.T (tt L.XP L.YP L.uP)) (vv L.al L.w L.XP L.YP L.uP)

/-- The new `Q` in `TQ`. -/
noncomputable def xQT : L.TQ :=
  xP (algebraMap L.T L.TQ (algebraMap L.S L.T L.al)) (algebraMap L.T L.TQ (algebraMap L.S L.T L.w))
    (u2 (L.uQ.map (algebraMap L.S L.T)))
    (algebraMap (Tri1 (algebraMap L.S L.T L.YQ)) L.TQ
      (tt (algebraMap L.S L.T L.XQ) (algebraMap L.S L.T L.YQ) (L.uQ.map (algebraMap L.S L.T))))
    (vv (algebraMap L.S L.T L.al) (algebraMap L.S L.T L.w) (algebraMap L.S L.T L.XQ)
      (algebraMap L.S L.T L.YQ) (L.uQ.map (algebraMap L.S L.T)))
noncomputable def yQT : L.TQ :=
  yP (algebraMap L.T L.TQ (algebraMap L.S L.T L.al)) (algebraMap L.T L.TQ (algebraMap L.S L.T L.w))
    (u2 (L.uQ.map (algebraMap L.S L.T)))
    (algebraMap (Tri1 (algebraMap L.S L.T L.YQ)) L.TQ
      (tt (algebraMap L.S L.T L.XQ) (algebraMap L.S L.T L.YQ) (L.uQ.map (algebraMap L.S L.T))))
    (vv (algebraMap L.S L.T L.al) (algebraMap L.S L.T L.w) (algebraMap L.S L.T L.XQ)
      (algebraMap L.S L.T L.YQ) (L.uQ.map (algebraMap L.S L.T)))

/-- `TQ` and `T2` are the same ring. -/
noncomputable def toT2 : L.TQ →+* L.T2 := RingHom.id _

end TowerLevel

/-! ## One trisection step, generically -/

theorem isUnit_of_fibres' {B : Type} [CommRing B] (x : B)
    (h : ∀ (F : Type) [Field F] [DecidableEq F] (ψ : B →+* F), ψ x ≠ 0) : IsUnit x := by
  by_contra hx
  obtain ⟨M, hM, hxM⟩ := exists_max_ideal_of_mem_nonunits hx
  haveI : M.IsMaximal := hM
  letI : Field (B ⧸ M) := Ideal.Quotient.field M
  classical
  exact h (B ⧸ M) (Ideal.Quotient.mk M) (Ideal.Quotient.eq_zero_iff_mem.mpr hxM)

section Generic

variable {B : Type} [CommRing B] {al w XR YR : B} (hY : IsUnit YR)

/-- The trisection parameters in `Tri`. -/
noncomputable abbrev tP : Tri al w XR YR hY := algebraMap (Tri1 YR) _ (tt XR YR hY)
/-- The new point in `Tri` (scaled coordinates). -/
noncomputable abbrev XN : Tri al w XR YR hY :=
  xP (algebraMap B _ al) (algebraMap B _ w) (u2 hY) (tP hY) (vv al w XR YR hY)
noncomputable abbrev YN : Tri al w XR YR hY :=
  yP (algebraMap B _ al) (algebraMap B _ w) (u2 hY) (tP hY) (vv al w XR YR hY)

variable (hw : w ^ 2 + w + 1 = 0) (hR : YR ^ 2 + 3 * al * XR * YR + (al ^ 3 - 1) * YR = XR ^ 3)
include hw hR

theorem tri_ring :
    (algebraMap B (Tri al w XR YR hY) w) ^ 2 + algebraMap B (Tri al w XR YR hY) w + 1 = 0 ∧
    tP hY ^ 3 = u2 hY ^ 3 + 3 * algebraMap B (Tri al w XR YR hY) al * u2 hY * tP hY +
      (algebraMap B (Tri al w XR YR hY) al ^ 3 - 1) ∧
    vv al w XR YR hY ^ 3 = rad (algebraMap B (Tri al w XR YR hY) al)
      (algebraMap B (Tri al w XR YR hY) w) (u2 hY) (tP hY) := by
  have hs : ∀ x : B, algebraMap (Tri1 YR) (Tri al w XR YR hY) (algebraMap B (Tri1 YR) x) =
      algebraMap B (Tri al w XR YR hY) x := fun x =>
    (IsScalarTower.algebraMap_apply B (Tri1 YR) (Tri al w XR YR hY) x).symm
  refine ⟨map_w _ hw, ?_, ?_⟩
  · have := congrArg (algebraMap (Tri1 YR) (Tri al w XR YR hY)) (tt_cube hY hR)
    simp only [map_add, map_mul, map_pow, map_sub, map_one, map_ofNat, hs] at this
    exact this
  · rw [vv_cube, radT, map_rad, hs, hs]; rfl

theorem tri_eq : YN hY ^ 2 + 3 * algebraMap B (Tri al w XR YR hY) al * XN hY * YN hY +
    (algebraMap B (Tri al w XR YR hY) al ^ 3 - 1) * YN hY = XN hY ^ 3 := by
  obtain ⟨h1, h2, h3⟩ := tri_ring hY hw hR
  exact onCurve h1 h2 h3

end Generic

section GenericFibre

variable {B : Type} [CommRing B] {al w XR YR : B} (hY : IsUnit YR)
variable {F : Type} [Field F] [DecidableEq F]

theorem map_tP (φ : Tri al w XR YR hY →+* F) :
    φ (u2 hY) * φ (tP hY) = φ (algebraMap B _ XR) := by
  have := congrArg (φ.comp (algebraMap (Tri1 YR) (Tri al w XR YR hY))) (ut_eq (XR := XR) hY)
  simp only [map_mul, RingHom.comp_apply] at this
  rw [← IsScalarTower.algebraMap_apply] at this
  exact this

theorem u2_cube : u2 hY ^ 3 = algebraMap B (Tri al w XR YR hY) YR := by
  rw [u2, ← map_pow, show uu YR ^ 3 = algebraMap B (Tri1 YR) YR from CubeRootExtension.root_pow YR,
    ← IsScalarTower.algebraMap_apply]

/-- **One step, fibrewise, in the level's own scaling.** -/
theorem tri_fibre (φ : Tri al w XR YR hY →+* F) {lam a1 a3 : B} (h3 : IsUnit (3 : B))
    (hlam : IsUnit lam) (hA1 : lam * a1 = 3 * al) (hA3 : lam ^ 3 * a3 = al ^ 3 - 1)
    (hA : IsUnit (al ^ 3 - 1)) (hw : w ^ 2 + w + 1 = 0)
    (hD : IsUnit (2 * YR + 3 * al * XR + (al ^ 3 - 1)))
    (hRn : (W (φ (algebraMap B _ a1)) (φ (algebraMap B _ a3))).toAffine.Nonsingular
      (φ (algebraMap B _ XR) / φ (algebraMap B _ lam) ^ 2)
      (φ (algebraMap B _ YR) / φ (algebraMap B _ lam) ^ 3)) :
    ∃ hPn : (W (φ (algebraMap B _ a1)) (φ (algebraMap B _ a3))).toAffine.Nonsingular
        (φ (XN hY) / φ (algebraMap B _ lam) ^ 2) (φ (YN hY) / φ (algebraMap B _ lam) ^ 3),
      3 • Point.some _ _ hPn = Point.some _ _ hRn := by
  set φ0 : B →+* F := φ.comp (algebraMap B (Tri al w XR YR hY)) with hφ0
  have hl : φ0 lam ≠ 0 := (hlam.map φ0).ne_zero
  have h3F : (3 : F) ≠ 0 := by have := (h3.map φ0).ne_zero; rwa [map_ofNat] at this
  have hAF : φ0 al ^ 3 - 1 ≠ 0 := by
    have := (hA.map φ0).ne_zero; simpa only [map_sub, map_pow, map_one] using! this
  have hA1F : φ0 lam * φ0 a1 = 3 * φ0 al := by
    have := congrArg φ0 hA1; simpa only [map_mul, map_ofNat] using! this
  have hA3F : φ0 lam ^ 3 * φ0 a3 = φ0 al ^ 3 - 1 := by
    have := congrArg φ0 hA3; simpa only [map_mul, map_pow, map_sub, map_one] using! this
  have hDF : 2 * (φ0 YR / φ0 lam ^ 3) + φ0 a1 * (φ0 XR / φ0 lam ^ 2) + φ0 a3 ≠ 0 := by
    have hD' := (hD.map φ0).ne_zero
    simp only [map_add, map_mul, map_pow, map_sub, map_one, map_ofNat] at hD'
    intro h0; apply hD'
    have e : 2 * φ0 YR + 3 * φ0 al * φ0 XR + (φ0 al ^ 3 - 1) =
        φ0 lam ^ 3 * (2 * (φ0 YR / φ0 lam ^ 3) + φ0 a1 * (φ0 XR / φ0 lam ^ 2) + φ0 a3) := by
      rw [← hA3F, ← hA1F]; field_simp
    rw [e, h0, mul_zero]
  have hu0 : φ (u2 hY) ≠ 0 := by
    intro h0
    have := ((hY.map (algebraMap B (Tri al w XR YR hY))).map φ).ne_zero
    rw [← u2_cube hY, map_pow, h0] at this
    exact this (by ring)
  have htP : φ (tP hY) = φ0 lam ^ 2 * (φ0 XR / φ0 lam ^ 2) / φ (u2 hY) := by
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hl), eq_div_iff hu0, mul_comm, map_tP]; rfl
  obtain ⟨hP, e⟩ := fibre_trisect hY φ h3F hl hA1F hA3F hAF hw
    (xR := φ0 XR / φ0 lam ^ 2) (yR := φ0 YR / φ0 lam ^ 3)
    (by rw [mul_div_cancel₀ _ (pow_ne_zero 2 hl)]; rfl)
    (by rw [mul_div_cancel₀ _ (pow_ne_zero 3 hl)]; rfl) hRn hDF
  have ex : φ (XN hY) = xP (φ (algebraMap B _ al)) (φ (algebraMap B _ w)) (φ (u2 hY))
      (φ0 lam ^ 2 * (φ0 XR / φ0 lam ^ 2) / φ (u2 hY)) (φ (vv al w XR YR hY)) := by
    rw [XN, map_xP, htP]
  have ey : φ (YN hY) = yP (φ (algebraMap B _ al)) (φ (algebraMap B _ w)) (φ (u2 hY))
      (φ0 lam ^ 2 * (φ0 XR / φ0 lam ^ 2) / φ (u2 hY)) (φ (vv al w XR YR hY)) := by
    rw [YN, map_yP, htP]
  have hPn : (W (φ (algebraMap B _ a1)) (φ (algebraMap B _ a3))).toAffine.Nonsingular
      (φ (XN hY) / φ (algebraMap B _ lam) ^ 2) (φ (YN hY) / φ (algebraMap B _ lam) ^ 3) := by
    rw [ex, ey]; exact hP
  refine ⟨hPn, ?_⟩
  refine Eq.trans ?_ e
  congr 1
  exact some_eq_some' _ _ _ _ (by rw [ex]; rfl) (by rw [ey]; rfl)

end GenericFibre

/-- Field-level consequences of the level data at a field point `φ₀` of the base. -/
theorem field_data {B : Type} [CommRing B] {F : Type} [Field F] (φ0 : B →+* F)
    {lam a1 a3 al XR YR : B} (h3 : IsUnit (3 : B))
    (hlam : IsUnit lam) (hA1 : lam * a1 = 3 * al) (hA3 : lam ^ 3 * a3 = al ^ 3 - 1)
    (hA : IsUnit (al ^ 3 - 1)) :
    φ0 lam ≠ 0 ∧ (3 : F) ≠ 0 ∧ φ0 al ^ 3 - 1 ≠ 0 ∧ φ0 a3 ≠ 0 ∧
      (IsUnit (2 * YR + 3 * al * XR + (al ^ 3 - 1)) →
        2 * (φ0 YR / φ0 lam ^ 3) + φ0 a1 * (φ0 XR / φ0 lam ^ 2) + φ0 a3 ≠ 0) ∧
      (2 * (φ0 YR / φ0 lam ^ 3) + φ0 a1 * (φ0 XR / φ0 lam ^ 2) + φ0 a3) * φ0 lam ^ 3 =
        φ0 (2 * YR + 3 * al * XR + (al ^ 3 - 1)) := by
  have hl : φ0 lam ≠ 0 := (hlam.map φ0).ne_zero
  have hAF : φ0 al ^ 3 - 1 ≠ 0 := by
    have := (hA.map φ0).ne_zero; simpa only [map_sub, map_pow, map_one] using! this
  have hA1F : φ0 lam * φ0 a1 = 3 * φ0 al := by
    have := congrArg φ0 hA1; simpa only [map_mul, map_ofNat] using! this
  have hA3F : φ0 lam ^ 3 * φ0 a3 = φ0 al ^ 3 - 1 := by
    have := congrArg φ0 hA3; simpa only [map_mul, map_pow, map_sub, map_one] using! this
  have e : (2 * (φ0 YR / φ0 lam ^ 3) + φ0 a1 * (φ0 XR / φ0 lam ^ 2) + φ0 a3) * φ0 lam ^ 3 =
      φ0 (2 * YR + 3 * al * XR + (al ^ 3 - 1)) := by
    simp only [map_add, map_mul, map_pow, map_sub, map_one, map_ofNat]
    rw [← hA3F, ← hA1F]; field_simp
  refine ⟨hl, ?_, hAF, ?_, fun hD h0 => (hD.map φ0).ne_zero (by rw [← e, h0, zero_mul]), e⟩
  · have := (h3.map φ0).ne_zero; rwa [map_ofNat] at this
  · intro h0; apply hAF; rw [← hA3F, h0, mul_zero]

section GenericUnits

variable {B : Type} [CommRing B] {al w XR YR : B} (hY : IsUnit YR)

/-- **The unit conditions propagate** through one trisection. -/
theorem tri_units {lam a1 a3 : B} (h3 : IsUnit (3 : B)) (hlam : IsUnit lam)
    (hA1 : lam * a1 = 3 * al) (hA3 : lam ^ 3 * a3 = al ^ 3 - 1) (hA : IsUnit (al ^ 3 - 1))
    (hw : w ^ 2 + w + 1 = 0) (hR : YR ^ 2 + 3 * al * XR * YR + (al ^ 3 - 1) * YR = XR ^ 3)
    (hD : IsUnit (2 * YR + 3 * al * XR + (al ^ 3 - 1))) :
    IsUnit (YN (al := al) (w := w) (XR := XR) hY) ∧ IsUnit (2 * YN hY + 3 * algebraMap B (Tri al w XR YR hY) al * XN hY +
      (algebraMap B (Tri al w XR YR hY) al ^ 3 - 1)) := by
  have key : ∀ (F : Type) [Field F] [DecidableEq F] (φ : Tri al w XR YR hY →+* F),
      φ (YN (al := al) (w := w) (XR := XR) hY) ≠ 0 ∧ φ (2 * YN hY + 3 * algebraMap B (Tri al w XR YR hY) al * XN hY +
        (algebraMap B (Tri al w XR YR hY) al ^ 3 - 1)) ≠ 0 := by
    intro F _ _ φ
    obtain ⟨hl, h3F, hAF, ha3, hDF, -⟩ :=
      field_data (φ.comp (algebraMap B _)) (XR := XR) (YR := YR) h3 hlam hA1 hA3 hA
    have hA1F : φ (algebraMap B _ lam) * φ (algebraMap B _ a1) = 3 * φ (algebraMap B _ al) := by
      have := congrArg (φ.comp (algebraMap B _)) hA1
      simpa only [map_mul, map_ofNat, RingHom.comp_apply] using! this
    have hA3F : φ (algebraMap B _ lam) ^ 3 * φ (algebraMap B _ a3) =
        φ (algebraMap B _ al) ^ 3 - 1 := by
      have := congrArg (φ.comp (algebraMap B _)) hA3
      simpa only [map_mul, map_pow, map_sub, map_one, RingHom.comp_apply] using! this
    have hRF : φ (algebraMap B _ YR) ^ 2 + 3 * φ (algebraMap B _ al) * φ (algebraMap B _ XR) *
        φ (algebraMap B _ YR) + (φ (algebraMap B _ al) ^ 3 - 1) * φ (algebraMap B _ YR) =
        φ (algebraMap B _ XR) ^ 3 := by
      have := congrArg (φ.comp (algebraMap B _)) hR
      simpa only [map_add, map_mul, map_pow, map_sub, map_one, map_ofNat,
        RingHom.comp_apply] using this
    have hRn := nonsingular_of_scaled h3F hl hA1F hA3F hAF hRF
    obtain ⟨hPn, e⟩ := tri_fibre hY φ h3 hlam hA1 hA3 hA hw hD hRn
    have hlF : φ (algebraMap B _ lam) ≠ 0 := hl
    constructor
    · intro h0
      exact y_ne_zero_of_trisect ha3 hPn hRn e (by rw [h0, zero_div])
    · intro h0
      have hDP := D_ne_zero_of_trisect hPn hRn e (hDF hD)
      apply hDP
      have e2 : (2 * (φ (YN hY) / φ (algebraMap B _ lam) ^ 3) +
          φ (algebraMap B _ a1) * (φ (XN hY) / φ (algebraMap B _ lam) ^ 2) +
          φ (algebraMap B _ a3)) * φ (algebraMap B _ lam) ^ 3 =
          φ (2 * YN hY + 3 * algebraMap B (Tri al w XR YR hY) al * XN hY +
            (algebraMap B (Tri al w XR YR hY) al ^ 3 - 1)) := by
        simp only [map_add, map_mul, map_pow, map_sub, map_one, map_ofNat]
        rw [← hA3F, ← hA1F]; field_simp
      exact (mul_eq_zero.mp (e2.trans h0)).resolve_right (pow_ne_zero 3 hlF)
  exact ⟨isUnit_of_fibres' _ fun F _ _ φ => (key F φ).1,
    isUnit_of_fibres' _ fun F _ _ φ => (key F φ).2⟩

end GenericUnits

namespace TowerLevel

variable (L : TowerLevel)

theorem mapT_scaled {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {lam a1 a3 al : S}
    (hA1 : lam * a1 = 3 * al) (hA3 : lam ^ 3 * a3 = al ^ 3 - 1) :
    f lam * f a1 = 3 * f al ∧ f lam ^ 3 * f a3 = f al ^ 3 - 1 := by
  constructor
  · have := congrArg f hA1; simpa only [map_mul, map_ofNat] using! this
  · have := congrArg f hA3; simpa only [map_mul, map_pow, map_sub, map_one] using! this

theorem mapT_unitA {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {al : S}
    (h : IsUnit (al ^ 3 - 1)) : IsUnit (f al ^ 3 - 1) := by
  have := h.map f; simpa only [map_sub, map_pow, map_one] using! this

theorem mapT_unitD {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {al X Y : S}
    (h : IsUnit (2 * Y + 3 * al * X + (al ^ 3 - 1))) :
    IsUnit (2 * f Y + 3 * f al * f X + (f al ^ 3 - 1)) := by
  have := h.map f; simpa only [map_add, map_mul, map_pow, map_sub, map_one, map_ofNat] using! this

/-- The `Q`-data over `T`. -/
theorem q_data :
    let f := algebraMap L.S L.T
    f L.lam * f L.a1 = 3 * f L.al ∧ f L.lam ^ 3 * f L.a3 = f L.al ^ 3 - 1 := by
  exact mapT_scaled _ L.hA1 L.hA3

/-- **The next level**: trisect `P` and `Q`. -/
noncomputable def next : TowerLevel where
  S := L.T2
  lam := algebraMap L.S L.T2 L.lam
  a1 := algebraMap L.S L.T2 L.a1
  a3 := algebraMap L.S L.T2 L.a3
  al := algebraMap L.S L.T2 L.al
  w := algebraMap L.S L.T2 L.w
  XP := algebraMap L.T L.T2 (XN L.uP)
  YP := algebraMap L.T L.T2 (YN L.uP)
  XQ := L.toT2 (XN (L.uQ.map (algebraMap L.S L.T)))
  YQ := L.toT2 (YN (L.uQ.map (algebraMap L.S L.T)))
  hlam := L.hlam.map (algebraMap L.S L.T2)
  hA1 := (mapT_scaled (algebraMap L.S L.T2) L.hA1 L.hA3).1
  hA3 := (mapT_scaled (algebraMap L.S L.T2) L.hA1 L.hA3).2
  h3 := three_map (algebraMap L.S L.T2) L.h3
  hw := map_w (algebraMap L.S L.T2) L.hw
  hA := mapT_unitA (algebraMap L.S L.T2) L.hA
  eqP := map_scaled (algebraMap L.T L.T2) (tri_eq L.uP L.hw L.eqP)
  eqQ := tri_eq (L.uQ.map (algebraMap L.S L.T)) (map_w (algebraMap L.S L.T) L.hw)
    (map_scaled (algebraMap L.S L.T) L.eqQ)
  uP := (tri_units L.uP L.h3 L.hlam L.hA1 L.hA3 L.hA L.hw L.eqP L.dP).1.map
    (algebraMap L.T L.T2)
  uQ := (tri_units (L.uQ.map (algebraMap L.S L.T)) (three_map (algebraMap L.S L.T) L.h3) (L.hlam.map (algebraMap L.S L.T))
    (mapT_scaled (algebraMap L.S L.T) L.hA1 L.hA3).1
    (mapT_scaled (algebraMap L.S L.T) L.hA1 L.hA3).2 (mapT_unitA (algebraMap L.S L.T) L.hA)
    (map_w (algebraMap L.S L.T) L.hw) (map_scaled (algebraMap L.S L.T) L.eqQ)
    (mapT_unitD (algebraMap L.S L.T) L.dQ)).1
  dP := mapT_unitD (algebraMap L.T L.T2)
    (tri_units L.uP L.h3 L.hlam L.hA1 L.hA3 L.hA L.hw L.eqP L.dP).2
  dQ := (tri_units (L.uQ.map (algebraMap L.S L.T)) (three_map (algebraMap L.S L.T) L.h3) (L.hlam.map (algebraMap L.S L.T))
    (mapT_scaled (algebraMap L.S L.T) L.hA1 L.hA3).1
    (mapT_scaled (algebraMap L.S L.T) L.hA1 L.hA3).2 (mapT_unitA (algebraMap L.S L.T) L.hA)
    (map_w (algebraMap L.S L.T) L.hw) (map_scaled (algebraMap L.S L.T) L.eqQ)
    (mapT_unitD (algebraMap L.S L.T) L.dQ)).2

theorem next_etale : Algebra.Etale L.S L.T2 := tri2_etale L.uP L.uQ L.h3 L.hw L.eqP L.eqQ
theorem next_finite : Module.Finite L.S L.T2 := tri2_finite L.uP L.uQ
theorem next_free : Module.Free L.S L.T2 := tri2_free L.uP L.uQ
theorem next_comap_surjective :
    Function.Surjective (PrimeSpectrum.comap (algebraMap L.S L.T2)) :=
  tri2_comap_surjective L.uP L.uQ

/-- **Fibrewise independence of order `3ᵏ`** of the marked basis, at every field point, in the
level's own scaling. -/
def Indep (k : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [DecidableEq F] (φ : L.S →+* F)
    (hP : (W (φ L.a1) (φ L.a3)).toAffine.Nonsingular (φ L.XP / φ L.lam ^ 2)
      (φ L.YP / φ L.lam ^ 3))
    (hQ : (W (φ L.a1) (φ L.a3)).toAffine.Nonsingular (φ L.XQ / φ L.lam ^ 2)
      (φ L.YQ / φ L.lam ^ 3)),
    IndepOfOrder (3 ^ k) (Point.some _ _ hP) (Point.some _ _ hQ)

/-- The marked points are nonsingular at every field point. -/
theorem nonsingularP {F : Type} [Field F] [DecidableEq F] (φ : L.S →+* F) :
    (W (φ L.a1) (φ L.a3)).toAffine.Nonsingular (φ L.XP / φ L.lam ^ 2) (φ L.YP / φ L.lam ^ 3) := by
  obtain ⟨hl, h3, hA, -, -, -⟩ := field_data φ (XR := L.XP) (YR := L.YP) L.h3 L.hlam L.hA1 L.hA3 L.hA
  obtain ⟨e1, e3⟩ := mapT_scaled φ L.hA1 L.hA3
  exact nonsingular_of_scaled h3 hl e1 e3 hA (map_scaled φ L.eqP)

theorem nonsingularQ {F : Type} [Field F] [DecidableEq F] (φ : L.S →+* F) :
    (W (φ L.a1) (φ L.a3)).toAffine.Nonsingular (φ L.XQ / φ L.lam ^ 2) (φ L.YQ / φ L.lam ^ 3) := by
  obtain ⟨hl, h3, hA, -, -, -⟩ := field_data φ (XR := L.XQ) (YR := L.YQ) L.h3 L.hlam L.hA1 L.hA3 L.hA
  obtain ⟨e1, e3⟩ := mapT_scaled φ L.hA1 L.hA3
  exact nonsingular_of_scaled h3 hl e1 e3 hA (map_scaled φ L.eqQ)

/-- **Fibrewise trisection**: at every field point of the next level, `3P' = P`, `3Q' = Q`. -/
theorem next_trisect {F : Type} [Field F] [DecidableEq F] (φ' : L.T2 →+* F)
    (hP' : (W (φ' (algebraMap L.S L.T2 L.a1)) (φ' (algebraMap L.S L.T2 L.a3))).toAffine.Nonsingular
      (φ' (algebraMap L.T L.T2 (XN L.uP)) / φ' (algebraMap L.S L.T2 L.lam) ^ 2)
      (φ' (algebraMap L.T L.T2 (YN L.uP)) / φ' (algebraMap L.S L.T2 L.lam) ^ 3))
    (hQ' : (W (φ' (algebraMap L.S L.T2 L.a1)) (φ' (algebraMap L.S L.T2 L.a3))).toAffine.Nonsingular
      (φ' (L.toT2 (XN (L.uQ.map (algebraMap L.S L.T)))) / φ' (algebraMap L.S L.T2 L.lam) ^ 2)
      (φ' (L.toT2 (YN (L.uQ.map (algebraMap L.S L.T)))) / φ' (algebraMap L.S L.T2 L.lam) ^ 3)) :
    3 • Point.some _ _ hP' = Point.some _ _ (L.nonsingularP (φ'.comp (algebraMap L.S L.T2))) ∧
      3 • Point.some _ _ hQ' = Point.some _ _ (L.nonsingularQ (φ'.comp (algebraMap L.S L.T2))) := by
  constructor
  · obtain ⟨hPn, e⟩ := tri_fibre L.uP (φ'.comp (algebraMap L.T L.T2)) L.h3 L.hlam L.hA1 L.hA3
      L.hA L.hw L.dP (L.nonsingularP (φ'.comp (algebraMap L.S L.T2)))
    exact e
  · obtain ⟨hQn, e⟩ := tri_fibre (L.uQ.map (algebraMap L.S L.T)) (φ'.comp L.toT2)
      (three_map (algebraMap L.S L.T) L.h3) (L.hlam.map (algebraMap L.S L.T))
      (mapT_scaled (algebraMap L.S L.T) L.hA1 L.hA3).1
      (mapT_scaled (algebraMap L.S L.T) L.hA1 L.hA3).2 (mapT_unitA (algebraMap L.S L.T) L.hA)
      (map_w (algebraMap L.S L.T) L.hw) (mapT_unitD (algebraMap L.S L.T) L.dQ)
      (L.nonsingularQ (φ'.comp (algebraMap L.S L.T2)))
    exact e

/-- **Independence propagates** up the tower. -/
theorem indep_next {k : ℕ} (h : L.Indep (k + 1)) : L.next.Indep (k + 2) := by
  intro F _ _ φ' hP' hQ'
  obtain ⟨eP, eQ⟩ := L.next_trisect φ' hP' hQ'
  exact IndepOfOrder.lift (h F (φ'.comp (algebraMap L.S L.T2)) _ _)
    (by rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, natCast_zsmul]; exact eP)
    (by rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, natCast_zsmul]; exact eQ)

/-- The tower above `L`: `iterate L n` is `n` trisection steps up. -/
noncomputable def iterate : ℕ → TowerLevel
  | 0 => L
  | n + 1 => (iterate n).next

@[simp] theorem iterate_zero : L.iterate 0 = L := rfl
@[simp] theorem iterate_succ (n : ℕ) : L.iterate (n + 1) = (L.iterate n).next := rfl

/-- **Independence up the tower**: if the base basis has order `3ᵏ⁺¹`, the `n`-th level has
order `3ᵏ⁺¹⁺ⁿ`. -/
theorem indep_iterate {k : ℕ} (h : L.Indep (k + 1)) : ∀ n, (L.iterate n).Indep (k + 1 + n)
  | 0 => h
  | n + 1 => by
    rw [iterate_succ, show k + 1 + (n + 1) = (k + n) + 2 by omega]
    exact (L.iterate n).indep_next (by rw [show k + n + 1 = k + 1 + n by omega]; exact indep_iterate h n)

end TowerLevel

end UniformTrisection
end VasiuICM
