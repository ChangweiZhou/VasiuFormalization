import TauCeti.AlgebraicGeometry.EllipticCurve.LevelThreeNormalForm
import RequestProject.Vasiu.LevelThreeParameterComparison
import RequestProject.Vasiu.StandardModularIntegralLevelThreeAlgebra
import Mathlib.RingTheory.TensorProduct.Maps

/-! # Bridge to TauCeti: the level-three coordinate ring

Roadmap step 2, ring part. For a commutative ring `R` in which `3` is a unit, this project's
level-three coordinate algebra `StandardModularIntegralLevelThree.CoordinateRing R` is isomorphic
over `R` to `R ⊗[ℤ] ℤ[1/3, ζ₃][μ, 1/(μ³ - 1)]`, the base change of the ring of TauCeti's universal
level-three normal form (`exists_coordinateRingEquiv`). Under the isomorphism the two parameter systems
satisfy the relation `LevelThreeParameter.Rel`, so the two universal
curves with their bases of the `3`-torsion differ by an explicit scaling (`exists_scaling`).

This is a bridge file: it imports a single light TauCeti file.
-/

noncomputable section

open TensorProduct WeierstrassCurve

namespace VasiuICM.TauCetiBridge

open LevelThreeParameter StandardModularIntegralLevelThree

variable (R : Type) [CommRing R]

/-- The coordinate `b` of the level-three coordinate ring. -/
def coordB : CoordinateRing R := algebraMap (AffineRing R) (CoordinateRing R) (bBase R)

/-- The coordinate `c` of the level-three coordinate ring. -/
def coordC : CoordinateRing R := algebraMap (AffineRing R) (CoordinateRing R) (cBase R)

/-- The coordinates of this project's level-three ring are Katz–Mazur parameters. -/
theorem isKatzMazur_coord : IsKatzMazur (coordB R) (coordC R) := by
  have hd : IsUnit (algebraMap (AffineRing R) (CoordinateRing R)
      (cBase R * a3Base R * smoothFactorBase R)) :=
    IsLocalization.Away.algebraMap_isUnit (denominatorBase R)
  rw [map_mul, map_mul] at hd
  have hc := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hd)
  have ha := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hd)
  have hs := isUnit_of_mul_isUnit_right hd
  have hrel : bBase R ^ 3 - (bBase R + cBase R) ^ 3 = 0 := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton (levelRelation R)) : levelRelation R ∈ levelIdeal R)
    exact h
  have hrel' : coordB R ^ 3 - (coordB R + coordC R) ^ 3 = 0 := by
    simpa [coordB, coordC] using congrArg (algebraMap (AffineRing R) (CoordinateRing R)) hrel
  refine ⟨?_, hc, ?_, ?_⟩
  · apply hc.mul_left_cancel
    change coordC R * _ = coordC R * 0
    linear_combination -hrel'
  · simpa [a3Base, coordB, coordC, map_ofNat] using ha
  · simpa [smoothFactorBase, a1Base, a3Base, coordB, coordC, map_ofNat] using hs

variable {R} {S : Type*} [CommRing S] [Algebra R S]

/-- The classifying map of a pair of Katz–Mazur parameters. -/
def liftKatzMazur {b c : S} (h : IsKatzMazur b c) : CoordinateRing R →ₐ[R] S := by
  let φ : AffineRing R →ₐ[R] S := Ideal.Quotient.liftₐ (levelIdeal R)
    (MvPolynomial.aeval ![b, c]) (by
      intro a ha
      obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp ha
      have : MvPolynomial.aeval ![b, c] (levelRelation R) = 0 := by
        simp only [levelRelation, bPolynomial, cPolynomial, map_sub, map_pow, map_add,
          MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination -c * h.conic
      rw [map_mul, this, zero_mul])
  have hb : φ (bBase R) = b := by
    change MvPolynomial.aeval ![b, c] (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) = b
    simp
  have hc : φ (cBase R) = c := by
    change MvPolynomial.aeval ![b, c] (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) = c
    simp
  refine IsLocalization.liftAlgHom (M := Submonoid.powers (denominatorBase R)) (f := φ) ?_
  rintro ⟨_, n, rfl⟩
  have hd : IsUnit (φ (denominatorBase R)) := by
    simp only [denominatorBase, smoothFactorBase, a1Base, a3Base, map_mul, map_sub, map_pow,
      map_neg, map_ofNat, map_one, hb, hc]
    exact (h.isUnit_c.mul h.isUnit_a3).mul h.isUnit_sf
  change IsUnit (φ (denominatorBase R ^ n))
  rw [map_pow]
  exact hd.pow n

theorem liftKatzMazur_coordB {b c : S} (h : IsKatzMazur b c) :
    liftKatzMazur (R := R) h (coordB R) = b := by
  change IsLocalization.liftAlgHom _ (algebraMap _ _ _) = _
  rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  change MvPolynomial.aeval ![b, c] (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) = b
  simp

theorem liftKatzMazur_coordC {b c : S} (h : IsKatzMazur b c) :
    liftKatzMazur (R := R) h (coordC R) = c := by
  change IsLocalization.liftAlgHom _ (algebraMap _ _ _) = _
  rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  change MvPolynomial.aeval ![b, c] (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) = c
  simp

/-- Algebra maps out of the level-three coordinate ring are determined by the two coordinates. -/
theorem coordinateRing_algHom_ext {f g : CoordinateRing R →ₐ[R] S}
    (hb : f (coordB R) = g (coordB R)) (hc : f (coordC R) = g (coordC R)) : f = g := by
  apply IsLocalization.algHom_ext (Submonoid.powers (denominatorBase R))
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · exact hb
  · exact hc

/-- TauCeti's universal level-three ring `ℤ[1/3, ζ₃][μ, 1/(μ³ - 1)]`, with only its commutative ring
structure visible. -/
def UniversalRing : Type := UniversalLevelThree.Ring

instance : CommRing UniversalRing := inferInstanceAs (CommRing UniversalLevelThree.Ring)

/-- The universal parameter `μ`. -/
def univMu : UniversalRing := UniversalLevelThree.parameter

/-- The universal primitive cube root of unity `ζ`. -/
def univZeta : UniversalRing := UniversalLevelThree.rootOfUnity

theorem univRing_hom_ext {T : Type*} [CommRing T] {f g : UniversalRing →+* T}
    (h₁ : f univMu = g univMu) (h₂ : f univZeta = g univZeta) : f = g :=
  UniversalLevelThree.Ring.ringHom_ext h₁ h₂

/-- The classifying map of a pair of normal form parameters, from TauCeti's universal ring. -/
theorem exists_liftNormalForm {μ ζ : S} (h : IsNormalForm μ ζ) (h3 : IsUnit (3 : S)) :
    ∃ g : UniversalRing →+* S, g univMu = μ ∧ g univZeta = ζ := by
  have hΔ : IsUnit (levelThreeNormalForm μ).Δ := by
    rw [levelThreeNormalForm_Δ]
    have h27 : IsUnit (27 : S) := by
      have : (27 : S) = 3 ^ 3 := by norm_num
      exact this ▸ h3.pow 3
    exact h27.mul (h.isUnit_mu.pow 3)
  exact ⟨UniversalLevelThree.lift hΔ h.zeta, UniversalLevelThree.lift_parameter hΔ h.zeta,
    UniversalLevelThree.lift_rootOfUnity hΔ h.zeta⟩

theorem isUnit_universal : IsUnit (27 * (univMu ^ 3 - 1) ^ 3 : UniversalRing) := by
  have h : IsUnit UniversalLevelThree.curve.Δ := UniversalLevelThree.curve.isUnit_Δ
  have e : UniversalLevelThree.curve.Δ = 27 * (UniversalLevelThree.parameter ^ 3 - 1) ^ 3 :=
    (congrArg WeierstrassCurve.Δ UniversalLevelThree.curve_eq).trans (levelThreeNormalForm_Δ _)
  exact e ▸ h

/-- The universal parameters are normal form parameters, and `3` is a unit. -/
theorem isNormalForm_universal :
    IsNormalForm univMu univZeta ∧ IsUnit (3 : UniversalRing) := by
  have h := isUnit_universal
  have h27 : IsUnit ((3 : UniversalRing) ^ 3) := by
    have : (3 : UniversalRing) ^ 3 = 27 := by norm_num
    exact this ▸ isUnit_of_mul_isUnit_left h
  exact ⟨⟨UniversalLevelThree.rootOfUnity_sq_add_rootOfUnity_add_one,
    (isUnit_pow_iff three_ne_zero).mp (isUnit_of_mul_isUnit_right h)⟩,
    (isUnit_pow_iff three_ne_zero).mp h27⟩

/-- Extension of scalars of a ring homomorphism to an `R`-algebra. -/
theorem exists_tensor_lift {U A : Type*} [CommRing U] [CommRing A] [Algebra R A] (g₀ : U →+* A) :
    ∃ g : R ⊗[ℤ] U →ₐ[R] A, ∀ x, g (1 ⊗ₜ x) = g₀ x :=
  ⟨Algebra.TensorProduct.lift (Algebra.ofId R A) g₀.toIntAlgHom fun _ _ => Commute.all _ _,
    fun x => by simp⟩

variable (R)

/-- The parameters `μ`, `ζ` in `R ⊗ ℤ[1/3, ζ₃][μ, 1/(μ³ - 1)]`. -/
theorem isNormalForm_tensor :
    IsNormalForm (1 ⊗ₜ univMu : R ⊗[ℤ] UniversalRing)
      (1 ⊗ₜ univZeta) :=
  isNormalForm_universal.1.map
    (Algebra.TensorProduct.includeRight :
      UniversalRing →ₐ[ℤ] R ⊗[ℤ] UniversalRing).toRingHom

/-- **This project's level-three coordinate ring is the base change of TauCeti's universal
level-three ring**, over every ring in which `3` is a unit; the coordinates correspond under
`LevelThreeParameter.Rel`. -/
theorem exists_coordinateRingEquiv (h3 : IsUnit (3 : R)) :
    ∃ e : CoordinateRing R ≃ₐ[R] R ⊗[ℤ] UniversalRing,
      Rel (e (coordB R)) (e (coordC R)) (1 ⊗ₜ univMu)
        (1 ⊗ₜ univZeta) := by
  have h3T : IsUnit (3 : R ⊗[ℤ] UniversalRing) := by
    simpa [map_ofNat] using h3.map (algebraMap R (R ⊗[ℤ] UniversalRing))
  have h3C : IsUnit (3 : CoordinateRing R) := by
    simpa [map_ofNat] using h3.map (algebraMap R (CoordinateRing R))
  -- the map to the tensor product
  obtain ⟨b, c, hbc, hrel⟩ := (isNormalForm_tensor R).exists_left h3T
  let f : CoordinateRing R →ₐ[R] R ⊗[ℤ] UniversalRing := liftKatzMazur hbc
  have hfb : f (coordB R) = b := liftKatzMazur_coordB hbc
  have hfc : f (coordC R) = c := liftKatzMazur_coordC hbc
  -- the map back
  obtain ⟨μ, ζ, hμζ, hrel'⟩ := (isKatzMazur_coord R).exists_right h3C
  obtain ⟨g₀, hg₁, hg₂⟩ := exists_liftNormalForm hμζ h3C
  obtain ⟨g, hg⟩ := exists_tensor_lift (R := R) g₀
  have hgμ : g (1 ⊗ₜ univMu) = μ := (hg _).trans hg₁
  have hgζ : g (1 ⊗ₜ univZeta) = ζ := (hg _).trans hg₂
  have hgf : g.comp f = AlgHom.id R _ := by
    have h := hrel.map g.toRingHom
    change Rel (g b) (g c) (g _) (g _) at h
    rw [hgμ, hgζ] at h
    obtain ⟨h₁, h₂⟩ := hμζ.eq_left h3C h hrel'
    apply coordinateRing_algHom_ext
    · change g (f (coordB R)) = coordB R
      rw [hfb, h₁]
    · change g (f (coordC R)) = coordC R
      rw [hfc, h₂]
  have hfg : f.comp g = AlgHom.id R _ := by
    have h := hrel'.map f.toRingHom
    change Rel (f _) (f _) (f μ) (f ζ) at h
    rw [hfb, hfc] at h
    obtain ⟨h₁, h₂⟩ := hbc.eq_right h hrel
    apply Algebra.TensorProduct.ext
    · ext
    · apply AlgHom.toRingHom_injective
      apply univRing_hom_ext
      · change f (g (1 ⊗ₜ univMu)) = 1 ⊗ₜ univMu
        rw [hgμ, h₁]
      · change f (g (1 ⊗ₜ univZeta)) = 1 ⊗ₜ univZeta
        rw [hgζ, h₂]
  refine ⟨AlgEquiv.ofAlgHom f g hfg hgf, ?_⟩
  change Rel (f (coordB R)) (f (coordC R)) _ _
  rw [hfb, hfc]
  exact hrel

/-- The scaling between the Katz–Mazur curve and the level-three normal form with related
parameters: it carries `(0,0)` to `(0,0)` and the second basis point `(c, b + c)` to
`(-(μ² + μ + 1), (μ² + μ + 1)(μ - ζ))`. -/
theorem exists_scaling {S : Type*} [CommRing S] {b c μ ζ : S} (h : Rel b c μ ζ)
    (hn : IsNormalForm μ ζ) (h3 : IsUnit (3 : S)) :
    ∃ u : Sˣ, (u : S) * ((ζ - 1) * (μ - ζ)) = 1 ∧
      (⟨u, 0, 0, 0⟩ : VariableChange S) •
        (⟨3 * c - 1, 0, -3 * c ^ 2 - b - 3 * b * c, 0, 0⟩ : WeierstrassCurve S) =
          levelThreeNormalForm μ ∧
      c = (u : S) ^ 2 * -(μ ^ 2 + μ + 1) ∧
      b + c = (u : S) ^ 3 * ((μ ^ 2 + μ + 1) * (μ - ζ)) := by
  obtain ⟨u, hu⟩ : IsUnit ((ζ - 1) * (μ - ζ)) := by
    have h₁ := (isUnit_zeta_mul h.zeta h3).2
    exact (by simpa using h₁.neg : IsUnit (ζ - 1)).mul (isUnit_sub_of_isNormalForm hn).1
  have hu1 : ((u⁻¹ : Sˣ) : S) * ((ζ - 1) * (μ - ζ)) = 1 := by rw [← hu]; exact u.inv_mul
  refine ⟨u⁻¹, hu1, ?_, ?_, ?_⟩
  · rw [WeierstrassCurve.variableChange_def]
    ext
    · simp only [inv_inv, levelThreeNormalForm_a₁]
      linear_combination h.a1_scaled h3 + (3 * c - 1) * hu
    · simp
    · simp only [inv_inv, levelThreeNormalForm_a₃, hu]
      linear_combination h.a3_eq h3
    · simp
    · simp
  · linear_combination (-c * (((u⁻¹ : Sˣ) : S) * ((ζ - 1) * (μ - ζ)) + 1)) * hu1 +
      ((u⁻¹ : Sˣ) : S) ^ 2 * h.c_scaled h3
  · linear_combination (-(b + c) * ((((u⁻¹ : Sˣ) : S) * ((ζ - 1) * (μ - ζ))) ^ 2 +
      ((u⁻¹ : Sˣ) : S) * ((ζ - 1) * (μ - ζ)) + 1)) * hu1 +
      ((u⁻¹ : Sˣ) : S) ^ 3 * h.add_scaled h3

end VasiuICM.TauCetiBridge
#print axioms VasiuICM.TauCetiBridge.exists_coordinateRingEquiv
#print axioms VasiuICM.TauCetiBridge.exists_scaling
