import RequestProject.Vasiu.ModularCanonicalModel
import RequestProject.Vasiu.StandardModularFullLevelLattice
import RequestProject.Vasiu.StandardModularHodgePeriod
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

/-!
# The main theorem of complex multiplication, with level, in Weierstrass form

For a Hodge point `J` let `φ_J : ℚ² → ℂ`, `x ↦ x₀ + x₁ z_J`, where `z_J = period J`. It is
`J`-complex linear (`hodgeVec_hodge`). For `G ∈ GL₂(𝔸_f)` the lattice `G Ẑ² ∩ ℚ²` is `q ℤ²` with
`q = rationalAdelicLatticeBasisChange G`, and `latticePair J G` is the period pair
`(φ_J(q e₀), φ_J(q e₁))`, whose lattice is `φ_J(G Ẑ² ∩ ℚ²)`. A rational vector `r` represents
`G v`, for `v ∈ ℚ²`, if `r ∈ G (v + Ẑ²)`.

`CMMainTheorem` is the main theorem of complex multiplication in the geometric normalisation of
the Artin map: if `σ ∈ Aut(ℂ)` restricts on `E^ab` to `art_E(s)`, then `σ` carries the Weierstrass
data of `ℂ / φ_J(G Ẑ² ∩ ℚ²)` and its torsion point `φ_J(r)` to those of
`ℂ / φ_J(s G Ẑ² ∩ ℚ²)` and `φ_J(r')`, up to one scaling `c`, where `s` acts through the reflex norm
`ModularCMPoint.adelicAction` and `r'` represents `s G v`.
(Shimura, *Introduction to the arithmetic theory of automorphic functions*, Theorem 5.4, read with
`art_E(s) = [s⁻¹, E]`.)
-/
noncomputable section
open IsDedekindDomain TensorProduct
namespace VasiuICM.CanonicalShimuraModel
open ModularCurveShimura StandardModularHodgePeriod StandardModularFullLevelReduction

/-- `φ_J(x) = x₀ + x₁ z_J` on real vectors. -/
def hodgeVecR (J : HodgeDomain) (x : Fin 2 → ℝ) : ℂ := (x 0 : ℂ) + (x 1 : ℂ) * period J

/-- `φ_J(x) = x₀ + x₁ z_J` on rational vectors. -/
def hodgeVec (J : HodgeDomain) (x : Fin 2 → ℚ) : ℂ := hodgeVecR J (fun i => (x i : ℝ))

theorem hodgeVecR_eq_zero {J : HodgeDomain} {x : Fin 2 → ℝ} (h : hodgeVecR J x = 0) : x = 0 := by
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp only [hodgeVecR, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    zero_mul, zero_add, Complex.zero_im, Complex.add_re, Complex.mul_re, Complex.zero_re] at him hre
  have h1 : x 1 = 0 := (mul_eq_zero.mp (by simpa using him)).resolve_right (period_im_ne_zero J)
  rw [h1] at hre
  simp at hre
  ext i; fin_cases i
  · exact hre
  · exact h1

theorem hodgeVecR_add (J : HodgeDomain) (x y : Fin 2 → ℝ) :
    hodgeVecR J (x + y) = hodgeVecR J x + hodgeVecR J y := by
  simp only [hodgeVecR, Pi.add_apply, Complex.ofReal_add]; ring

theorem hodgeVecR_smul (J : HodgeDomain) (a : ℝ) (x : Fin 2 → ℝ) :
    hodgeVecR J (a • x) = a * hodgeVecR J x := by
  simp only [hodgeVecR, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring

/-- The `j`-th column of a rational matrix, as a rational vector. -/
def col (q : Matrix (Fin 2) (Fin 2) ℚ) (j : Fin 2) : Fin 2 → ℚ := fun i => q i j

theorem hodgeVec_col_linearIndependent (J : HodgeDomain) (q : RationalMatrixGL2) :
    LinearIndependent ℝ ![hodgeVec J (col (q : Matrix (Fin 2) (Fin 2) ℚ) 0),
      hodgeVec J (col (q : Matrix (Fin 2) (Fin 2) ℚ) 1)] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have hx : hodgeVecR J (a • (fun i => ((q : Matrix (Fin 2) (Fin 2) ℚ) i 0 : ℝ)) +
      b • (fun i => ((q : Matrix (Fin 2) (Fin 2) ℚ) i 1 : ℝ))) = 0 := by
    rw [hodgeVecR_add, hodgeVecR_smul, hodgeVecR_smul]
    simpa [hodgeVec, col] using hab
  have h0 := hodgeVecR_eq_zero hx
  have hv : ((q : Matrix (Fin 2) (Fin 2) ℚ).map (algebraMap ℚ ℝ)).mulVec ![a, b] = 0 := by
    ext i
    have := congrFun h0 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.zero_apply, eq_ratCast]
    linarith
  have hdet : IsUnit ((q : Matrix (Fin 2) (Fin 2) ℚ).map (algebraMap ℚ ℝ)).det := by
    have : ((q : Matrix (Fin 2) (Fin 2) ℚ).map (algebraMap ℚ ℝ)).det =
        algebraMap ℚ ℝ (q : Matrix (Fin 2) (Fin 2) ℚ).det := (RingHom.map_det _ _).symm
    rw [this]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp q.isUnit).map _
  have := Matrix.eq_zero_of_mulVec_eq_zero hdet.ne_zero hv
  exact ⟨by simpa using congrFun this 0, by simpa using congrFun this 1⟩

/-- The period pair `(φ_J(q e₀), φ_J(q e₁))`. -/
def hodgePair (J : HodgeDomain) (q : RationalMatrixGL2) : PeriodPair where
  ω₁ := hodgeVec J (col (q : Matrix (Fin 2) (Fin 2) ℚ) 0)
  ω₂ := hodgeVec J (col (q : Matrix (Fin 2) (Fin 2) ℚ) 1)
  indep := hodgeVec_col_linearIndependent J q

/-- The period pair of `φ_J(G Ẑ² ∩ ℚ²)`. -/
def latticePair (J : HodgeDomain) (G : FiniteAdeleMatrixGL2) : PeriodPair :=
  hodgePair J (rationalAdelicLatticeBasisChange G)

/-- `r ∈ G (v + Ẑ²)`. -/
def IsLatticeRep (G : FiniteAdeleMatrixGL2) (v r : Fin 2 → ℚ) : Prop :=
  ∃ w : Fin 2 → RationalFiniteAdeleRing, (∀ i, w i ∈ VasiuICM.rationalFiniteAdeleIntegralSet) ∧
    (fun i => algebraMap ℚ RationalFiniteAdeleRing (r i)) =
      (G : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing).mulVec
        ((fun i => algebraMap ℚ RationalFiniteAdeleRing (v i)) + w)

/-- **The main theorem of complex multiplication with level**, Weierstrass form, geometric
normalisation of the Artin map. -/
def CMMainTheorem : Prop :=
  ∀ (P : ModularCMPoint) (j : AlgebraicClosure P.E →+* ℂ),
    (∀ e : P.E, j (algebraMap P.E (AlgebraicClosure P.E) e) = P.embedding e) →
    ∀ (τ : AlgebraicClosure P.E ≃ₐ[P.E] AlgebraicClosure P.E) (σ : ComplexGalois),
      (∀ x, σ (j x) = j (τ x)) →
    ∀ s : (FiniteAdeles ⊗[ℚ] P.E)ˣ,
      (QuotientGroup.mk (τ : Field.absoluteGaloisGroup P.E) :
        Field.absoluteGaloisGroupAbelianization P.E) = TauCetiBridge.finiteArtinMap P.E s →
    ∀ G : FiniteAdeleMatrixGL2,
      let G' := GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
        (P.adelicAction s) * G
      ∃ c : ℂ, c ≠ 0 ∧
        σ (latticePair P.J G).g₂ = c ^ 4 * (latticePair P.J G').g₂ ∧
        σ (latticePair P.J G).g₃ = c ^ 6 * (latticePair P.J G').g₃ ∧
        ∀ v r r' : Fin 2 → ℚ, IsLatticeRep G v r → IsLatticeRep G' v r' →
          hodgeVec P.J r ∉ (latticePair P.J G).lattice →
          σ ((latticePair P.J G).weierstrassP (hodgeVec P.J r)) =
              c ^ 2 * (latticePair P.J G').weierstrassP (hodgeVec P.J r') ∧
            σ ((latticePair P.J G).derivWeierstrassP (hodgeVec P.J r)) =
              c ^ 3 * (latticePair P.J G').derivWeierstrassP (hodgeVec P.J r')

end VasiuICM.CanonicalShimuraModel
