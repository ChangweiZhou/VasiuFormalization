import RequestProject.Bridge.CMQuadraticPowerBasis
import RequestProject.Bridge.CMFrobeniusPlace
import RequestProject.Bridge.CMConjugateLattice
import RequestProject.Bridge.CMNumberFieldDescent
import RequestProject.Bridge.CMLevelConstant
import RequestProject.Bridge.TauCetiCMLattice
import RequestProject.Bridge.TauCetiTorsionAlgebraic
import RequestProject.Vasiu.CMLatticeScaling
import RequestProject.Vasiu.CMLatticeUnits

/-!
# The main theorem of complex multiplication for the principal `𝓞 E`-lattice

Steps B and D of the assembly of `CMMainTheorem`:
* **Step B** (`adelicOrbit_principal_mem_integral_iff`): for the rational basis matrix `q₀` whose
  columns are the `ℚ`-orbit of `{1, θ₀}` (`pb : PowerBasis ℤ (𝓞 P.E)`), integrality of
  `G₀⁻¹ (adelicOrbit P v₀ t)` in `Ẑ²` (`G₀ = rationalMatrixToFiniteAdeles q₀`) is equivalent to
  `finiteAdeleTensorHom P.E t ∈ FiniteAdeleRing.integralAdeles (𝓞 P.E) P.E`.
* **Step D** (`cmMainTheorem_principal`, `cmMainTheorem_scaledPrincipal`): combining
  `CMFrobeniusPlace.frobenius_exists_with_place` and `CMFrobeniusPlace.rayClass_idele_decomposition`
  at each level `N₁ = N * d₀` with `CMLevelConstant.exists_forall_level` proves `CMMainTheorem` for
  `G₀` and for every positive integer scalar multiple `G₁ = rationalMatrixToFiniteAdeles (f • q₀)`.
-/

set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

noncomputable section

open IsDedekindDomain NumberField TensorProduct Polynomial WeierstrassCurve
open TauCeti TauCeti.Isogeny TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField Pointwise AdicCompletionExtension ValuativeRel WithZero

namespace VasiuICM.CanonicalShimuraModel

open ModularCurveShimura StandardModularHodgePeriod StandardModularFullLevelReduction
open VasiuICM.TauCetiBridge

/-! ### Implicit-argument lattice and GL₂ helpers -/

theorem cm_mem_lattice_smul_iff {L : PeriodPair} {c : ℂˣ} {z : ℂ} :
    z ∈ (c • L).lattice ↔ ∃ w ∈ L.lattice, (c : ℂ) * w = z :=
  L.mem_lattice_smul_iff c

theorem cm_mul_mem_lattice_smul_iff {L : PeriodPair} {c : ℂˣ} {x : ℂ} :
    (c : ℂ) * x ∈ (c • L).lattice ↔ x ∈ L.lattice :=
  L.mul_mem_lattice_smul_iff c

theorem cm_rationalAdelicLattice_mem_iff (g : FiniteAdeleMatrixGL2) (x : Fin 2 → ℚ) :
    x ∈ rationalAdelicLattice g ↔
      ∀ i, (((g⁻¹ : FiniteAdeleMatrixGL2) :
        Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing).mulVec
          (rationalVectorToFiniteAdeles x)) i ∈
        VasiuICM.rationalFiniteAdeleIntegralSet := by
  rw [rationalAdelicLattice_mem_iff, ← Matrix.coe_units_inv]

theorem cm_latticeAction_apply (g : FiniteAdeleMatrixGL2) (x : Fin 2 → ℚ) :
    latticeAction g x =
      ((g⁻¹ : FiniteAdeleMatrixGL2) :
        Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing).mulVec
          (rationalVectorToFiniteAdeles x) := by
  rw [latticeAction_apply, ← Matrix.coe_units_inv]

/-! ### Step B: Principal `𝓞 E`-lattice and semilocal integral dictionary -/

/-- Standard nonzero rational base vector `v₀ = (1, 0)`. -/
def baseVec₀ : Fin 2 → ℚ := ![1, 0]

theorem baseVec₀_ne_zero : baseVec₀ ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [baseVec₀] at this

theorem hodgeVec_baseVec₀ (J : HodgeDomain) : hodgeVec J baseVec₀ = 1 := by
  simp [hodgeVec, hodgeVecR, baseVec₀]

/-- `rationalFiniteAdeleIntegralSet` is `FiniteAdeleRing.integralAdeles ℤ ℚ`. -/
theorem mem_rationalFiniteAdeleIntegralSet_iff_mem_integralAdeles (a : RationalFiniteAdeleRing) :
    a ∈ VasiuICM.rationalFiniteAdeleIntegralSet ↔ a ∈ FiniteAdeleRing.integralAdeles ℤ ℚ := by
  rw [VasiuICM.RationalFiniteAdeleIntegralSet.mem_iff, FiniteAdeleRing.mem_integralAdeles]

private theorem quadraticRatBasis_linearIndependent (P : ModularCMPoint)
    (pb : PowerBasis ℤ (𝓞 P.E)) (hdim : pb.dim = 2) :
    LinearIndependent ℚ ![(1 : P.E), algebraMap (𝓞 P.E) P.E pb.gen] := by
  let B_int : Module.Basis (Fin 2) ℤ (𝓞 P.E) := pb.basis.reindex (finCongr hdim)
  have hB0 : B_int 0 = 1 := by simp [B_int]
  have hB1 : B_int 1 = pb.gen := by simp [B_int]
  let θ₀ : P.E := algebraMap (𝓞 P.E) P.E pb.gen
  rw [LinearIndependent.pair_iff]
  intro q₀ q₁ hq
  set d : ℕ := q₀.den * q₁.den
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero q₀.den_ne_zero q₁.den_ne_zero)
  obtain ⟨z₀, hz₀⟩ := exists_int_eq_mul_of_den_dvd q₀ (m := d) (dvd_mul_right _ _)
  obtain ⟨z₁, hz₁⟩ := exists_int_eq_mul_of_den_dvd q₁ (m := d) (dvd_mul_left _ _)
  have hint : z₀ • B_int 0 + z₁ • B_int 1 = 0 := by
    apply IsFractionRing.injective (𝓞 P.E) P.E
    rw [map_add, hB0, hB1, map_zero, zsmul_eq_mul, zsmul_eq_mul, map_mul, map_mul,
      map_one, map_intCast, map_intCast]
    have hmul : (d : ℚ) • (q₀ • (1 : P.E) + q₁ • θ₀) = 0 := by rw [hq, smul_zero]
    rw [smul_add, smul_smul, smul_smul, mul_comm (d : ℚ) q₀, mul_comm (d : ℚ) q₁,
      ← hz₀, ← hz₁] at hmul
    simpa [Algebra.smul_def] using hmul
  have hrepr0 := congrArg B_int.repr hint
  rw [map_add, map_smul, map_smul, B_int.repr_self, B_int.repr_self, map_zero] at hrepr0
  have hz₀0 : z₀ = 0 := by simpa using congrArg (fun f => f 0) hrepr0
  have hz₁0 : z₁ = 0 := by simpa using congrArg (fun f => f 1) hrepr0
  have hq₀0 : q₀ * (d : ℚ) = 0 := by rw [← hz₀, hz₀0, Int.cast_zero]
  have hq₁0 : q₁ * (d : ℚ) = 0 := by rw [← hz₁, hz₁0, Int.cast_zero]
  exact ⟨(mul_eq_zero.mp hq₀0).resolve_right hd_ne, (mul_eq_zero.mp hq₁0).resolve_right hd_ne⟩

/-- The `ℚ`-basis `{1, θ₀}` of `P.E` attached to a degree-2 `ℤ`-power basis `pb` of `𝓞 P.E`. -/
def quadraticRatBasis (P : ModularCMPoint) (pb : PowerBasis ℤ (𝓞 P.E)) (hdim : pb.dim = 2) :
    Module.Basis (Fin 2) ℚ P.E :=
  basisOfLinearIndependentOfCardEqFinrank
    (quadraticRatBasis_linearIndependent P pb hdim)
    (by rw [P.finrank_eq, Fintype.card_fin])

@[simp]
theorem quadraticRatBasis_zero (P : ModularCMPoint) (pb : PowerBasis ℤ (𝓞 P.E))
    (hdim : pb.dim = 2) : quadraticRatBasis P pb hdim 0 = 1 := by
  simp [quadraticRatBasis]

@[simp]
theorem quadraticRatBasis_one (P : ModularCMPoint) (pb : PowerBasis ℤ (𝓞 P.E))
    (hdim : pb.dim = 2) :
    quadraticRatBasis P pb hdim 1 = algebraMap (𝓞 P.E) P.E pb.gen := by
  simp [quadraticRatBasis]

/-- The rational `GL₂(ℚ)` matrix whose columns are `orbitMap P baseVec₀ 1` and
`orbitMap P baseVec₀ θ₀`. -/
def principalQMatrix (P : ModularCMPoint) (pb : PowerBasis ℤ (𝓞 P.E)) (hdim : pb.dim = 2) :
    RationalMatrixGL2 :=
  let B_vec := (quadraticRatBasis P pb hdim).map (orbitEquiv P baseVec₀_ne_zero)
  Matrix.GeneralLinearGroup.mk''
    (LinearMap.toMatrix B_vec (Pi.basisFun ℚ (Fin 2)) LinearMap.id)
    (LinearEquiv.isUnit_det (LinearEquiv.refl ℚ (Fin 2 → ℚ)) B_vec (Pi.basisFun ℚ (Fin 2)))

theorem principalQMatrix_apply (P : ModularCMPoint) (pb : PowerBasis ℤ (𝓞 P.E))
    (hdim : pb.dim = 2) (i j : Fin 2) :
    (principalQMatrix P pb hdim : Matrix (Fin 2) (Fin 2) ℚ) i j =
      orbitMap P baseVec₀ (quadraticRatBasis P pb hdim j) i := by
  change (LinearMap.toMatrix
    ((quadraticRatBasis P pb hdim).map (orbitEquiv P baseVec₀_ne_zero))
    (Pi.basisFun ℚ (Fin 2)) LinearMap.id) i j = _
  simp [LinearMap.toMatrix_apply, orbitEquiv_apply, orbitMap_apply]

theorem principalQMatrix_mulVec (P : ModularCMPoint) (pb : PowerBasis ℤ (𝓞 P.E))
    (hdim : pb.dim = 2) (q : Fin 2 → ℚ) :
    (principalQMatrix P pb hdim : Matrix (Fin 2) (Fin 2) ℚ).mulVec q =
      orbitMap P baseVec₀ (q 0 • (1 : P.E) + q 1 • algebraMap (𝓞 P.E) P.E pb.gen) := by
  funext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, principalQMatrix_apply, principalQMatrix_apply,
    quadraticRatBasis_zero, quadraticRatBasis_one, map_add, map_smul, map_smul]
  simp [mul_comm]

/-- The principal finite-adelic matrix `G₀ = rationalMatrixToFiniteAdeles q₀`. -/
def principalAdeleMatrix (P : ModularCMPoint) (pb : PowerBasis ℤ (𝓞 P.E)) (hdim : pb.dim = 2) :
    FiniteAdeleMatrixGL2 :=
  rationalMatrixToFiniteAdeles (principalQMatrix P pb hdim)

theorem adelicOrbit_tmul_eq (P : ModularCMPoint) (v : Fin 2 → ℚ) (a : FiniteAdeles) (e : P.E) :
    adelicOrbit P v (a ⊗ₜ[ℚ] e) =
      fun i => a * algebraMap ℚ FiniteAdeles (orbitMap P v e i) := by
  have hmul : (a ⊗ₜ[ℚ] e : FiniteAdeles ⊗[ℚ] P.E) = (a ⊗ₜ[ℚ] (1 : P.E)) * (1 ⊗ₜ[ℚ] e) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hmul, ← adelicOrbit_mul, adelicOrbit_one_tmul]
  have ha : P.adelicActionHom (a ⊗ₜ[ℚ] (1 : P.E)) =
      algebraMap FiniteAdeles (Matrix (Fin 2) (Fin 2) FiniteAdeles) a := by
    rw [ModularCMPoint.adelicActionHom]
    erw [Algebra.TensorProduct.lift_tmul]
    rw [map_one, mul_one]
    rfl
  rw [ha]
  funext i
  rw [Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal]
  rfl

theorem principalAdeleMatrix_inv_mulVec_adelicOrbit_coords (P : ModularCMPoint)
    (pb : PowerBasis ℤ (𝓞 P.E)) (hdim : pb.dim = 2) (a₀ a₁ : FiniteAdeles) :
    (((principalAdeleMatrix P pb hdim)⁻¹ : FiniteAdeleMatrixGL2) :
        Matrix (Fin 2) (Fin 2) FiniteAdeles).mulVec
      (adelicOrbit P baseVec₀
        (a₀ ⊗ₜ[ℚ] (1 : P.E) + a₁ ⊗ₜ[ℚ] algebraMap (𝓞 P.E) P.E pb.gen)) = ![a₀, a₁] := by
  set G₀ := principalAdeleMatrix P pb hdim
  have horb : adelicOrbit P baseVec₀
      (a₀ ⊗ₜ[ℚ] (1 : P.E) + a₁ ⊗ₜ[ℚ] algebraMap (𝓞 P.E) P.E pb.gen) =
      (G₀ : Matrix (Fin 2) (Fin 2) FiniteAdeles).mulVec ![a₀, a₁] := by
    rw [adelicOrbit, map_add, Matrix.add_mulVec, ← adelicOrbit, ← adelicOrbit,
      adelicOrbit_tmul_eq, adelicOrbit_tmul_eq]
    funext i
    simp only [Pi.add_apply, G₀, principalAdeleMatrix, rationalMatrixToFiniteAdeles,
      Matrix.GeneralLinearGroup.map_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      principalQMatrix_apply, quadraticRatBasis_zero, quadraticRatBasis_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [horb, Matrix.mulVec_mulVec]
  have hinv : ((G₀⁻¹ : FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) FiniteAdeles) *
      (G₀ : Matrix (Fin 2) (Fin 2) FiniteAdeles) = 1 := by
    rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
  rw [hinv, Matrix.one_mulVec]

section SemilocalIntegral

local notation "𝒪N" => _root_.NumberField.RingOfIntegers

private noncomputable local instance algebraRatInt' : Algebra (𝒪N ℚ) ℤ :=
  (Rat.ringOfIntegersEquiv : 𝒪N ℚ →+* ℤ).toAlgebra

private theorem algebraMap_ratInt' (x : 𝒪N ℚ) :
    algebraMap (𝒪N ℚ) ℤ x = Rat.ringOfIntegersEquiv x := rfl

private local instance : IsScalarTower (𝒪N ℚ) ℤ ℚ := IsScalarTower.of_algebraMap_eq fun x ↦ by
  rw [algebraMap_ratInt', eq_intCast, Rat.ringOfIntegersEquiv_apply_coe]

private local instance : Algebra.IsIntegral (𝒪N ℚ) ℤ :=
  ⟨fun x ↦ ⟨Polynomial.X - Polynomial.C (Rat.ringOfIntegersEquiv.symm x),
    Polynomial.monic_X_sub_C _, by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, algebraMap_ratInt',
        RingEquiv.apply_symm_apply, sub_self]⟩⟩

private local instance : IsScalarTower ℤ (𝒪N ℚ) ℤ :=
  IsScalarTower.of_algebraMap_eq fun x ↦ by simp

private local instance : IsScalarTower (𝒪N ℚ) ℤ (𝒪N ℚ) :=
  IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [algebraMap_ratInt']
    exact (Rat.ringOfIntegersEquiv.symm_apply_apply x).symm.trans (by simp)

private theorem finiteAdeleBaseChangeHom_coords_mem_integralAdeles_of_span
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (B_int : Fin 2 → 𝓞 L)
    (hspan_int : Submodule.span (𝓞 K) (Set.range B_int) = ⊤)
    (B_K : Module.Basis (Fin 2) K L)
    (hB : ∀ i, B_K i = algebraMap (𝓞 L) L (B_int i))
    (a₀' a₁' : FiniteAdeleRing (𝓞 K) K)
    (hy : finiteAdeleBaseChangeHom K L (a₀' ⊗ₜ[K] B_K 0 + a₁' ⊗ₜ[K] B_K 1) ∈
      FiniteAdeleRing.integralAdeles (𝓞 L) L) :
    a₀' ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K ∧
      a₁' ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K := by
  rw [FiniteAdeleRing.mem_integralAdeles] at hy
  rw [FiniteAdeleRing.mem_integralAdeles, FiniteAdeleRing.mem_integralAdeles]
  have hcheck : ∀ v : HeightOneSpectrum (𝓞 K),
      a₀' v ∈ v.adicCompletionIntegers K ∧ a₁' v ∈ v.adicCompletionIntegers K := by
    intro v
    set y := finiteAdeleBaseChangeHom K L (a₀' ⊗ₜ[K] B_K 0 + a₁' ⊗ₜ[K] B_K 1)
    obtain ⟨ζ, hζ⟩ :=
      (v.adicCompletionIntegersSemilocalEquiv K (𝓞 L) L).surjective
        fun w ↦ ⟨y w.val, hy w.val⟩
    have hspan : Submodule.span (v.adicCompletionIntegers K)
        (Set.range fun i : Fin 2 ↦ (1 : v.adicCompletionIntegers K) ⊗ₜ[𝓞 K] B_int i) = ⊤ := by
      have h := Submodule.baseChange_span (R := 𝓞 K) (v.adicCompletionIntegers K)
        (Set.range B_int)
      rw [hspan_int, Submodule.baseChange_top, ← Set.range_comp] at h
      exact h.symm
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp
      (hspan ▸ Submodule.mem_top : ζ ∈ Submodule.span _ _)
    have hcomp :=
      v.adicCompletionIntegersSemilocalEquiv_fieldCompatibility (K := K) (B := 𝓞 L) (L := L) ζ
    rw [hζ, ← hc, map_sum] at hcomp
    simp_rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      HeightOneSpectrum.adicCompletionIntegersSemilocalToField_tmul,
      v.coe_adicCompletionSemilocalEquiv] at hcomp
    have hsemi_eq :
        v.adicCompletionSemilocalHom K (𝓞 L) L
          (∑ i : Fin 2, (c i : v.adicCompletion K) ⊗ₜ[K] algebraMap (𝓞 L) L (B_int i)) =
        v.adicCompletionSemilocalHom K (𝓞 L) L
          (a₀' v ⊗ₜ[K] B_K 0 + a₁' v ⊗ₜ[K] B_K 1) := by
      rw [hcomp]
      funext w
      change y w.val = _
      rw [finiteAdeleBaseChangeHom_apply K L _ v w]
      congr 1
    have htensor := v.adicCompletionSemilocalHom_injective (K := K) (B := 𝓞 L) (L := L) hsemi_eq
    rw [Fin.sum_univ_two, ← hB 0, ← hB 1] at htensor
    let B_v := B_K.baseChange (v.adicCompletion K)
    have h0 : B_v.repr ((c 0 : v.adicCompletion K) ⊗ₜ[K] B_K 0 +
        (c 1 : v.adicCompletion K) ⊗ₜ[K] B_K 1) 0 =
        B_v.repr (a₀' v ⊗ₜ[K] B_K 0 + a₁' v ⊗ₜ[K] B_K 1) 0 := by rw [htensor]
    have h1 : B_v.repr ((c 0 : v.adicCompletion K) ⊗ₜ[K] B_K 0 +
        (c 1 : v.adicCompletion K) ⊗ₜ[K] B_K 1) 1 =
        B_v.repr (a₀' v ⊗ₜ[K] B_K 0 + a₁' v ⊗ₜ[K] B_K 1) 1 := by rw [htensor]
    simp only [B_v, map_add, Module.Basis.baseChange_repr_tmul, Module.Basis.repr_self,
      Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.coe_add, Pi.add_apply] at h0 h1
    have hc0 : (c 0 : v.adicCompletion K) = a₀' v := by simpa using h0
    have hc1 : (c 1 : v.adicCompletion K) = a₁' v := by simpa using h1
    exact ⟨hc0 ▸ (c 0).property, hc1 ▸ (c 1).property⟩
  exact ⟨fun v ↦ (hcheck v).1, fun v ↦ (hcheck v).2⟩

private theorem finiteAdeleTensorHom_coords_mem_integralAdeles_iff (P : ModularCMPoint)
    (pb : PowerBasis ℤ (𝓞 P.E)) (hdim : pb.dim = 2) (a₀ a₁ : FiniteAdeles) :
    (a₀ ∈ FiniteAdeleRing.integralAdeles ℤ ℚ ∧ a₁ ∈ FiniteAdeleRing.integralAdeles ℤ ℚ) ↔
      finiteAdeleTensorHom P.E
          (a₀ ⊗ₜ[ℚ] (1 : P.E) + a₁ ⊗ₜ[ℚ] algebraMap (𝓞 P.E) P.E pb.gen) ∈
        FiniteAdeleRing.integralAdeles (𝓞 P.E) P.E := by
  set θ₀ : P.E := algebraMap (𝓞 P.E) P.E pb.gen
  constructor
  · rintro ⟨h0, h1⟩
    rw [map_add]
    have ht0 : finiteAdeleTensorHom P.E (a₀ ⊗ₜ[ℚ] (1 : P.E)) =
        finiteAdeleExtension ℤ ℚ (𝓞 P.E) P.E a₀ := by
      change finiteAdeleExtension ℤ ℚ (𝓞 P.E) P.E a₀ * algebraMap P.E _ 1 = _
      rw [map_one, mul_one]
    have ht1 : finiteAdeleTensorHom P.E (a₁ ⊗ₜ[ℚ] θ₀) =
        finiteAdeleExtension ℤ ℚ (𝓞 P.E) P.E a₁ * algebraMap P.E _ θ₀ := rfl
    rw [ht0, ht1]
    have h0' : finiteAdeleExtension ℤ ℚ (𝓞 P.E) P.E a₀ ∈
        FiniteAdeleRing.integralAdeles (𝓞 P.E) P.E :=
      finiteAdeleExtension_mem_integralAdeles_iff.mpr h0
    have h1' : finiteAdeleExtension ℤ ℚ (𝓞 P.E) P.E a₁ ∈
        FiniteAdeleRing.integralAdeles (𝓞 P.E) P.E :=
      finiteAdeleExtension_mem_integralAdeles_iff.mpr h1
    have hθ_int : algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E) θ₀ ∈
        FiniteAdeleRing.integralAdeles (𝓞 P.E) P.E := by
      rw [FiniteAdeleRing.mem_integralAdeles]
      intro w
      rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      change Valued.v (algebraMap P.E (w.adicCompletion P.E) (algebraMap (𝓞 P.E) P.E pb.gen)) ≤ 1
      simp only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
        Algebra.algebraMap_self_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
        w.valuation_of_algebraMap]
      exact w.intValuation_le_one pb.gen
    exact add_mem h0' (mul_mem h1' hθ_int)
  · intro hy
    set a₀' : FiniteAdeleRing (𝒪N ℚ) ℚ := finiteAdeleExtension ℤ ℚ (𝒪N ℚ) ℚ a₀
    set a₁' : FiniteAdeleRing (𝒪N ℚ) ℚ := finiteAdeleExtension ℤ ℚ (𝒪N ℚ) ℚ a₁
    suffices h' : a₀' ∈ FiniteAdeleRing.integralAdeles (𝒪N ℚ) ℚ ∧
        a₁' ∈ FiniteAdeleRing.integralAdeles (𝒪N ℚ) ℚ by
      exact ⟨finiteAdeleExtension_mem_integralAdeles_iff.mp h'.1,
        finiteAdeleExtension_mem_integralAdeles_iff.mp h'.2⟩
    let B_int : Module.Basis (Fin 2) ℤ (𝓞 P.E) := pb.basis.reindex (finCongr hdim)
    let B_Q := quadraticRatBasis P pb hdim
    have hB : ∀ i, B_Q i = algebraMap (𝓞 P.E) P.E (B_int i) := by
      intro i
      fin_cases i
      · exact (quadraticRatBasis_zero P pb hdim).trans (by simp [B_int])
      · exact (quadraticRatBasis_one P pb hdim).trans (by simp [B_int])
    have hy_eq : finiteAdeleTensorHom P.E (a₀ ⊗ₜ[ℚ] (1 : P.E) + a₁ ⊗ₜ[ℚ] θ₀) =
        finiteAdeleBaseChangeHom ℚ P.E (a₀' ⊗ₜ[ℚ] B_Q 0 + a₁' ⊗ₜ[ℚ] B_Q 1) := by
      have hB0 : B_Q 0 = (1 : P.E) := quadraticRatBasis_zero P pb hdim
      have hB1 : B_Q 1 = θ₀ := quadraticRatBasis_one P pb hdim
      rw [map_add, map_add, finiteAdeleBaseChangeHom_tmul, finiteAdeleBaseChangeHom_tmul,
        hB0, hB1]
      refine congrArg₂ (· + ·) ?_ ?_
      · change finiteAdeleExtension ℤ ℚ (𝓞 P.E) P.E a₀ * algebraMap P.E _ (1 : P.E) =
          finiteAdeleExtension (𝒪N ℚ) ℚ (𝓞 P.E) P.E a₀' * algebraMap P.E _ (1 : P.E)
        refine congrArg (· * algebraMap P.E _ (1 : P.E)) ?_
        dsimp only [a₀']
        rw [← RingHom.comp_apply, finiteAdeleExtension_comp]
      · change finiteAdeleExtension ℤ ℚ (𝓞 P.E) P.E a₁ * algebraMap P.E _ θ₀ =
          finiteAdeleExtension (𝒪N ℚ) ℚ (𝓞 P.E) P.E a₁' * algebraMap P.E _ θ₀
        refine congrArg (· * algebraMap P.E _ θ₀) ?_
        dsimp only [a₁']
        rw [← RingHom.comp_apply, finiteAdeleExtension_comp]
    rw [hy_eq] at hy
    exact finiteAdeleBaseChangeHom_coords_mem_integralAdeles_of_span ℚ P.E B_int
      (Submodule.span_eq_top_of_span_eq_top ℤ (𝒪N ℚ) _ B_int.span_eq) B_Q hB a₀' a₁' hy

/-- **Step B.** Integrality of `G₀⁻¹ (adelicOrbit P baseVec₀ t)` in `Ẑ²` is equivalent to
integrality of `finiteAdeleTensorHom P.E t` in `𝔸_{E, f}`. -/
theorem adelicOrbit_principal_mem_integral_iff (P : ModularCMPoint) (pb : PowerBasis ℤ (𝓞 P.E))
    (hdim : pb.dim = 2) (t : FiniteAdeles ⊗[ℚ] P.E) :
    (∀ i, (((principalAdeleMatrix P pb hdim)⁻¹ : FiniteAdeleMatrixGL2) :
        Matrix (Fin 2) (Fin 2) FiniteAdeles).mulVec (adelicOrbit P baseVec₀ t) i ∈
        VasiuICM.rationalFiniteAdeleIntegralSet) ↔
      finiteAdeleTensorHom P.E t ∈ FiniteAdeleRing.integralAdeles (𝓞 P.E) P.E := by
  let B_Q := quadraticRatBasis P pb hdim
  let B_ad := B_Q.baseChange FiniteAdeles
  set a₀ : FiniteAdeles := B_ad.repr t 0
  set a₁ : FiniteAdeles := B_ad.repr t 1
  have ht : t = a₀ ⊗ₜ[ℚ] (1 : P.E) + a₁ ⊗ₜ[ℚ] algebraMap (𝓞 P.E) P.E pb.gen := by
    have hs := B_ad.sum_repr t
    rw [Fin.sum_univ_two] at hs
    have hB0 : B_ad 0 = 1 ⊗ₜ[ℚ] (1 : P.E) := by
      simp [B_ad, B_Q, Module.Basis.baseChange_apply]
    have hB1 : B_ad 1 = 1 ⊗ₜ[ℚ] algebraMap (𝓞 P.E) P.E pb.gen := by
      simp [B_ad, B_Q, Module.Basis.baseChange_apply]
    rw [hB0, hB1, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
      mul_one, mul_one] at hs
    exact hs.symm
  rw [ht, principalAdeleMatrix_inv_mulVec_adelicOrbit_coords,
    ← finiteAdeleTensorHom_coords_mem_integralAdeles_iff P pb hdim a₀ a₁]
  simp only [← mem_rationalFiniteAdeleIntegralSet_iff_mem_integralAdeles]
  constructor
  · intro h; exact ⟨by simpa using h 0, by simpa using h 1⟩
  · rintro ⟨h0, h1⟩ i; fin_cases i <;> simpa

end SemilocalIntegral

/-! ### Principal lattice and torsion representative lemmas -/

theorem mem_principalLattice_iff (P : ModularCMPoint) (pb : PowerBasis ℤ (𝓞 P.E))
    (hdim : pb.dim = 2) (z : ℂ) :
    z ∈ (latticePair P.J (principalAdeleMatrix P pb hdim)).lattice ↔
      ∃ e : P.E,
        algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E) e ∈
          FiniteAdeleRing.integralAdeles (𝓞 P.E) P.E ∧
        z = P.embedding e := by
  rw [mem_latticePair_iff_ideal P baseVec₀_ne_zero, hodgeVec_baseVec₀]
  refine exists_congr fun e ↦ and_congr ?_ (by simp)
  rw [adelicOrbit_principal_mem_integral_iff P pb hdim]
  have h1 : finiteAdeleTensorHom P.E (1 ⊗ₜ[ℚ] e) =
      algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E) e := by
    change finiteAdeleExtension ℤ ℚ (𝓞 P.E) P.E 1 * algebraMap P.E _ e = _
    rw [map_one, one_mul]
  rw [h1]

theorem mem_principalAdelicActionLattice_iff (P : ModularCMPoint) (pb : PowerBasis ℤ (𝓞 P.E))
    (hdim : pb.dim = 2) (s : (FiniteAdeles ⊗[ℚ] P.E)ˣ) (z : ℂ) :
    z ∈ (latticePair P.J
        (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ (P.adelicAction s) *
          principalAdeleMatrix P pb hdim)).lattice ↔
      ∃ e : P.E,
        (((Units.map (finiteAdeleTensorHom P.E).toRingHom.toMonoidHom s)⁻¹ :
            (FiniteAdeleRing (𝓞 P.E) P.E)ˣ) : FiniteAdeleRing (𝓞 P.E) P.E) *
          algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E) e ∈
            FiniteAdeleRing.integralAdeles (𝓞 P.E) P.E ∧
        z = P.embedding e := by
  rw [mem_latticePair_adelicAction_iff_ideal P baseVec₀_ne_zero, hodgeVec_baseVec₀]
  refine exists_congr fun e ↦ and_congr ?_ (by simp)
  rw [adelicOrbit_principal_mem_integral_iff P pb hdim, map_mul]
  have h1 : finiteAdeleTensorHom P.E (1 ⊗ₜ[ℚ] e) =
      algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E) e := by
    change finiteAdeleExtension ℤ ℚ (𝓞 P.E) P.E 1 * algebraMap P.E _ e = _
    rw [map_one, one_mul]
  have hs_inv : finiteAdeleTensorHom P.E
      (((s⁻¹ : (FiniteAdeles ⊗[ℚ] P.E)ˣ) : FiniteAdeles ⊗[ℚ] P.E)) =
      (((Units.map (finiteAdeleTensorHom P.E).toRingHom.toMonoidHom s)⁻¹ :
        (FiniteAdeleRing (𝓞 P.E) P.E)ˣ) : FiniteAdeleRing (𝓞 P.E) P.E) := by
    rw [← map_inv]; rfl
  rw [h1, hs_inv]

theorem isLatticeRep_principal_sub_mem (P : ModularCMPoint) (pb : PowerBasis ℤ (𝓞 P.E))
    (hdim : pb.dim = 2) {v_vec r_vec : Fin 2 → ℚ}
    (hr : IsLatticeRep (principalAdeleMatrix P pb hdim) v_vec r_vec) :
    algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E)
        ((orbitEquiv P baseVec₀_ne_zero).symm r_vec -
          (v_vec 0 • (1 : P.E) + v_vec 1 • algebraMap (𝓞 P.E) P.E pb.gen)) ∈
      FiniteAdeleRing.integralAdeles (𝓞 P.E) P.E := by
  set G₀ := principalAdeleMatrix P pb hdim
  set e_r : P.E := (orbitEquiv P baseVec₀_ne_zero).symm r_vec
  set e_v : P.E := v_vec 0 • (1 : P.E) + v_vec 1 • algebraMap (𝓞 P.E) P.E pb.gen
  have h1 : finiteAdeleTensorHom P.E (1 ⊗ₜ[ℚ] (e_r - e_v)) =
      algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E) (e_r - e_v) := by
    change finiteAdeleExtension ℤ ℚ (𝓞 P.E) P.E 1 * algebraMap P.E _ (e_r - e_v) = _
    rw [map_one, one_mul]
  rw [← h1, ← adelicOrbit_principal_mem_integral_iff P pb hdim]
  obtain ⟨w, hw_int, hr_eq⟩ := hr
  have horb_r : adelicOrbit P baseVec₀ (1 ⊗ₜ[ℚ] e_r) =
      fun i => algebraMap ℚ FiniteAdeles (r_vec i) := by
    rw [adelicOrbit_one_tmul]
    have : orbitMap P baseVec₀ e_r = r_vec := (orbitEquiv P baseVec₀_ne_zero).apply_symm_apply r_vec
    rw [this]
  have horb_v : adelicOrbit P baseVec₀ (1 ⊗ₜ[ℚ] e_v) =
      (G₀ : Matrix (Fin 2) (Fin 2) FiniteAdeles).mulVec
        (fun i => algebraMap ℚ FiniteAdeles (v_vec i)) := by
    rw [adelicOrbit_one_tmul, ← principalQMatrix_mulVec P pb hdim v_vec]
    funext i
    exact RingHom.map_mulVec (algebraMap ℚ FiniteAdeles)
      (principalQMatrix P pb hdim : Matrix (Fin 2) (Fin 2) ℚ) v_vec i
  have hdiff : adelicOrbit P baseVec₀ (1 ⊗ₜ[ℚ] (e_r - e_v)) =
      (G₀ : Matrix (Fin 2) (Fin 2) FiniteAdeles).mulVec w := by
    have hsub : adelicOrbit P baseVec₀ (1 ⊗ₜ[ℚ] (e_r - e_v)) =
        adelicOrbit P baseVec₀ (1 ⊗ₜ[ℚ] e_r) - adelicOrbit P baseVec₀ (1 ⊗ₜ[ℚ] e_v) := by
      rw [TensorProduct.tmul_sub]
      dsimp only [adelicOrbit]
      rw [map_sub, Matrix.sub_mulVec]
    rw [hsub, horb_r, horb_v, hr_eq, Matrix.mulVec_add, add_sub_cancel_left]
  rw [hdiff, Matrix.mulVec_mulVec]
  have hinv : ((G₀⁻¹ : FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) FiniteAdeles) *
      (G₀ : Matrix (Fin 2) (Fin 2) FiniteAdeles) = 1 := by
    rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
  rw [hinv, Matrix.one_mulVec]
  exact hw_int

theorem isLatticeRep_principal_adelicAction_sub_mem (P : ModularCMPoint)
    (pb : PowerBasis ℤ (𝓞 P.E)) (hdim : pb.dim = 2) (s : (FiniteAdeles ⊗[ℚ] P.E)ˣ)
    {v_vec r_vec r'_vec : Fin 2 → ℚ}
    (hr : IsLatticeRep (principalAdeleMatrix P pb hdim) v_vec r_vec)
    (hr' : IsLatticeRep
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ (P.adelicAction s) *
        principalAdeleMatrix P pb hdim) v_vec r'_vec) :
    (((Units.map (finiteAdeleTensorHom P.E).toRingHom.toMonoidHom s)⁻¹ :
        (FiniteAdeleRing (𝓞 P.E) P.E)ˣ) : FiniteAdeleRing (𝓞 P.E) P.E) *
      algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E)
        ((orbitEquiv P baseVec₀_ne_zero).symm r'_vec) -
      algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E)
        ((orbitEquiv P baseVec₀_ne_zero).symm r_vec) ∈
      FiniteAdeleRing.integralAdeles (𝓞 P.E) P.E := by
  set G₀ := principalAdeleMatrix P pb hdim
  set hs_mat := GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ (P.adelicAction s)
  set e_r : P.E := (orbitEquiv P baseVec₀_ne_zero).symm r_vec
  set e_r' : P.E := (orbitEquiv P baseVec₀_ne_zero).symm r'_vec
  set t : FiniteAdeles ⊗[ℚ] P.E :=
    ((s⁻¹ : (FiniteAdeles ⊗[ℚ] P.E)ˣ) : FiniteAdeles ⊗[ℚ] P.E) * (1 ⊗ₜ[ℚ] e_r') - (1 ⊗ₜ[ℚ] e_r)
  have ht_img : finiteAdeleTensorHom P.E t =
      (((Units.map (finiteAdeleTensorHom P.E).toRingHom.toMonoidHom s)⁻¹ :
          (FiniteAdeleRing (𝓞 P.E) P.E)ˣ) : FiniteAdeleRing (𝓞 P.E) P.E) *
        algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E) e_r' -
        algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E) e_r := by
    simp only [t, map_sub, map_mul]
    have h1 : ∀ x : P.E, finiteAdeleTensorHom P.E (1 ⊗ₜ[ℚ] x) = algebraMap P.E _ x := fun x ↦ by
      change finiteAdeleExtension ℤ ℚ (𝓞 P.E) P.E 1 * algebraMap P.E _ x = _
      rw [map_one, one_mul]
    rw [h1, h1, ← map_inv]
    rfl
  rw [← ht_img, ← adelicOrbit_principal_mem_integral_iff P pb hdim]
  obtain ⟨w, hw_int, hr_eq⟩ := hr
  obtain ⟨w', hw'_int, hr'_eq⟩ := hr'
  have horb_r : adelicOrbit P baseVec₀ (1 ⊗ₜ[ℚ] e_r) =
      fun i => algebraMap ℚ FiniteAdeles (r_vec i) := by
    rw [adelicOrbit_one_tmul]
    have : orbitMap P baseVec₀ e_r = r_vec := (orbitEquiv P baseVec₀_ne_zero).apply_symm_apply r_vec
    rw [this]
  have horb_r' : adelicOrbit P baseVec₀ (1 ⊗ₜ[ℚ] e_r') =
      fun i => algebraMap ℚ FiniteAdeles (r'_vec i) := by
    rw [adelicOrbit_one_tmul]
    have : orbitMap P baseVec₀ e_r' = r'_vec := (orbitEquiv P baseVec₀_ne_zero).apply_symm_apply r'_vec
    rw [this]
  have horb_t : adelicOrbit P baseVec₀ t =
      (G₀ : Matrix (Fin 2) (Fin 2) FiniteAdeles).mulVec (w' - w) := by
    have ht_sub : adelicOrbit P baseVec₀ t =
        adelicOrbit P baseVec₀
          (((s⁻¹ : (FiniteAdeles ⊗[ℚ] P.E)ˣ) : FiniteAdeles ⊗[ℚ] P.E) * (1 ⊗ₜ[ℚ] e_r')) -
        adelicOrbit P baseVec₀ (1 ⊗ₜ[ℚ] e_r) := by
      dsimp only [t, adelicOrbit]
      rw [map_sub, Matrix.sub_mulVec]
    rw [ht_sub, ← adelicOrbit_mul, horb_r', horb_r]
    erw [← adelicAction_inv_val P s]
    rw [hr'_eq, hr_eq, Matrix.GeneralLinearGroup.coe_mul, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
    have hhs : ((hs_mat⁻¹ : FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) FiniteAdeles) *
        (hs_mat : Matrix (Fin 2) (Fin 2) FiniteAdeles) = 1 := by
      rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
    rw [hhs, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_sub]
    abel
  rw [horb_t, Matrix.mulVec_mulVec]
  have hinv : ((G₀⁻¹ : FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) FiniteAdeles) *
      (G₀ : Matrix (Fin 2) (Fin 2) FiniteAdeles) = 1 := by
    rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
  rw [hinv, Matrix.one_mulVec]
  intro i
  rw [Pi.sub_apply, sub_eq_add_neg]
  have hneg : -w i = (-1 : ℤ) • w i := by simp
  rw [hneg]
  exact VasiuICM.RationalFiniteAdeleIntegralSet.add_mem (hw'_int i)
    (integralAdeleVectorSubmodule.smul_mem (-1 : ℤ) hw_int i)

/-! ### Galois number field `F ⊆ ℂ` for Chebotarev and the ray class field -/

private theorem exists_galois_numberField_for_level (P : ModularCMPoint)
    (pb : PowerBasis ℤ (𝓞 P.E)) (hdim : pb.dim = 2)
    (j : AlgebraicClosure P.E →+* ℂ)
    (hj : ∀ e : P.E, j (algebraMap P.E (AlgebraicClosure P.E) e) = P.embedding e)
    (τ : AlgebraicClosure P.E ≃ₐ[P.E] AlgebraicClosure P.E) (σ : ComplexGalois)
    (hσ : ∀ x, σ (j x) = j (τ x))
    (N₁ : ℕ) [NeZero N₁]
    (T : Finset ℂ) (hT_alg : ∀ z ∈ T, IsAlgebraic ℚ z) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (_ : IsGalois ℚ F) (_ : Algebra P.E F)
      (σF : F ≃ₐ[P.E] F)
      (f_RF : rayClassField (Modulus.spanNat P.E N₁) →ₐ[P.E] F),
      (∀ z ∈ T, z ∈ F) ∧
      (∀ e : P.E, ((algebraMap P.E F e : F) : ℂ) = P.embedding e) ∧
      (∀ y : F, ((σF y : F) : ℂ) = σ y) ∧
      (∀ y : rayClassField (Modulus.spanNat P.E N₁),
        f_RF ((rayClassField (Modulus.spanNat P.E N₁)).val.restrictNormalHom
          (absoluteGaloisGroupRestrictEquiv P.E τ) y) = σF (f_RF y)) := by
  classical
  set θ₀ : P.E := algebraMap (𝓞 P.E) P.E pb.gen
  set 𝔪 := Modulus.spanNat P.E N₁
  set K_ray := rayClassField 𝔪
  haveI : FiniteDimensional ℚ K_ray := Module.Finite.trans P.E K_ray
  let B_ray := Module.finBasis ℚ K_ray
  let j_Q : AlgebraicClosure P.E →ₐ[ℚ] ℂ := j.toRatAlgHom
  haveI : Algebra.IsIntegral ℚ (AlgebraicClosure P.E) :=
    Algebra.IsIntegral.trans P.E
  let x_ray : Fin (Module.finrank ℚ K_ray) → AlgebraicClosure P.E :=
    fun i => ((K_ray.val (B_ray i) : SeparableClosure P.E) : AlgebraicClosure P.E)
  set T_ray : Finset ℂ := Finset.univ.image (fun i => j_Q (x_ray i))
  set T_all : Finset ℂ := insert (P.embedding θ₀) (T ∪ T_ray)
  have hT_all_int : ∀ z ∈ (T_all : Set ℂ), IsIntegral ℚ z := by
    intro z hz
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_union] at hz
    rcases hz with rfl | hz | hz
    · exact ((Algebra.IsIntegral.isIntegral θ₀).map P.embedding.toRatAlgHom)
    · exact (hT_alg z hz).isIntegral
    · rw [Finset.mem_image] at hz
      obtain ⟨i, -, rfl⟩ := hz
      exact (Algebra.IsIntegral.isIntegral (x_ray i)).map j_Q
  set F₀ : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (T_all : Set ℂ)
  haveI : FiniteDimensional ℚ F₀ :=
    IntermediateField.finiteDimensional_adjoin hT_all_int
  set F : IntermediateField ℚ ℂ := IntermediateField.normalClosure ℚ F₀ ℂ
  haveI : Algebra.IsAlgebraic ℚ F₀ := Algebra.IsAlgebraic.of_finite ℚ F₀
  haveI : IsNormalClosure ℚ F₀ F :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (L := ℂ) (fun _ ↦ IsAlgClosed.splits _)
  haveI : Normal ℚ F := IsNormalClosure.normal (F := ℚ) (K := F₀) (L := F)
  haveI : FiniteDimensional ℚ F := normalClosure.is_finiteDimensional ℚ F₀ ℂ
  haveI : IsGalois ℚ F := IsGalois.mk
  haveI : NumberField F := ⟨⟩
  have hF₀_le : F₀ ≤ F := IntermediateField.le_normalClosure F₀
  have hmem_F : ∀ z ∈ T_all, z ∈ F := fun z hz ↦
    hF₀_le (IntermediateField.subset_adjoin ℚ (T_all : Set ℂ) hz)
  have hT_in_F : ∀ z ∈ T, z ∈ F := fun z hz ↦
    hmem_F z (Finset.mem_insert_of_mem (Finset.mem_union_left _ hz))
  have hθ_in_F : P.embedding θ₀ ∈ F := hmem_F _ (Finset.mem_insert_self _ _)
  have hE_in_F : ∀ e : P.E, P.embedding e ∈ F := by
    intro e
    let B_Q := quadraticRatBasis P pb hdim
    have he := B_Q.sum_repr e
    rw [Fin.sum_univ_two, quadraticRatBasis_zero, quadraticRatBasis_one] at he
    rw [← he, map_add, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_one, mul_one]
    have hq : ∀ q : ℚ, P.embedding (algebraMap ℚ P.E q) ∈ F := fun q ↦ by
      rw [eq_ratCast, map_ratCast]; exact F.algebraMap_mem q
    exact F.add_mem (hq _) (F.mul_mem (hq _) hθ_in_F)
  let ι_EF : P.E →+* F := P.embedding.codRestrict F.toSubring hE_in_F
  letI : Algebra P.E F := ι_EF.toAlgebra
  have h_alg_EF : ∀ e : P.E, ((algebraMap P.E F e : F) : ℂ) = P.embedding e := fun _ ↦ rfl
  have hF_range : F ≤ j_Q.fieldRange := by
    refine le_trans ?_ (AlgHom.separableClosure_le_fieldRange j_Q)
    intro z hz
    rw [mem_separableClosure_iff]
    haveI : Algebra.IsIntegral ℚ F := Algebra.IsIntegral.of_finite ℚ F
    have hz_int : IsIntegral ℚ z :=
      (Algebra.IsIntegral.isIntegral (R := ℚ) (⟨z, hz⟩ : F)).map F.val
    exact (minpoly.irreducible hz_int).separable
  let σQ : F ≃ₐ[ℚ] F := j_Q.restrictNormalHomOfLE hF_range (τ.restrictScalars ℚ)
  have hσQ_coe : ∀ y : F, ((σQ y : F) : ℂ) = σ y := by
    intro y
    obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.mp (hF_range y.property)
    have h1 := AlgHom.coe_restrictNormalHomOfLE_apply j_Q hF_range (τ.restrictScalars ℚ) hx
    change ((σQ y : F) : ℂ) = j (τ x) at h1
    rw [h1, ← hσ x]
    exact congrArg σ hx
  let σF : F ≃ₐ[P.E] F :=
    AlgEquiv.ofCommutes σQ.toRingEquiv fun e ↦ by
      apply Subtype.ext
      change ((σQ (algebraMap P.E F e) : F) : ℂ) = ((algebraMap P.E F e : F) : ℂ)
      rw [hσQ_coe, h_alg_EF, ← hj e, hσ, AlgEquiv.commutes, hj]
  have hσF_coe : ∀ y : F, ((σF y : F) : ℂ) = σ y := hσQ_coe
  have hK_ray_in_F : ∀ z : K_ray,
      j (((K_ray.val z : SeparableClosure P.E) : AlgebraicClosure P.E)) ∈ F := by
    intro z
    have hz := B_ray.sum_repr z
    have hval : (((K_ray.val z : SeparableClosure P.E) : AlgebraicClosure P.E)) =
        ∑ i, (B_ray.repr z i) • x_ray i := by
      conv_lhs => rw [← hz]
      simp only [map_sum, Algebra.smul_def, map_mul, eq_ratCast, map_ratCast,
        IntermediateField.coe_sum, IntermediateField.coe_mul, x_ray]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg (· * x_ray i) ?_
      exact map_ratCast (separableClosure P.E (AlgebraicClosure P.E)).val (B_ray.repr z i)
    rw [hval, map_sum]
    refine Subring.sum_mem F.toSubring fun i _ ↦ ?_
    change j ((B_ray.repr z i) • x_ray i) ∈ F
    rw [Algebra.smul_def, map_mul, eq_ratCast, map_ratCast]
    refine F.mul_mem (F.algebraMap_mem _) (hmem_F _ ?_)
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  let f_RF_ring : K_ray →+* F :=
    (j.comp ((separableClosure P.E (AlgebraicClosure P.E)).val.toRingHom.comp
      K_ray.val.toRingHom)).codRestrict F.toSubring hK_ray_in_F
  let f_RF : K_ray →ₐ[P.E] F :=
    { f_RF_ring with
      commutes' := fun e ↦ by
        apply Subtype.ext
        change j (algebraMap P.E (AlgebraicClosure P.E) e) = P.embedding e
        exact hj e }
  have hf_RF : ∀ y : K_ray,
      f_RF (K_ray.val.restrictNormalHom (absoluteGaloisGroupRestrictEquiv P.E τ) y) =
        σF (f_RF y) := by
    intro y
    apply Subtype.ext
    change j (((K_ray.val (K_ray.val.restrictNormalHom (absoluteGaloisGroupRestrictEquiv P.E τ) y) :
        SeparableClosure P.E) : AlgebraicClosure P.E)) = ((σF (f_RF y) : F) : ℂ)
    rw [AlgHom.restrictNormalHom_commutes, coe_absoluteGaloisGroupRestrictEquiv_apply, ← hσ]
    exact (hσF_coe (f_RF y)).symm
  exact ⟨F, ‹_›, ‹_›, ‹_›, σF, f_RF, hT_in_F, h_alg_EF, hσF_coe, hf_RF⟩

/-! ### Finite set of torsion coordinates of level `M` -/

private theorem exists_finset_torsion_coords (L : PeriodPair) (hg2 : IsAlgebraic ℚ L.g₂)
    (hg3 : IsAlgebraic ℚ L.g₃) (M : ℕ) (hM0 : M ≠ 0) :
    ∃ T_tor : Finset ℂ, (∀ z ∈ T_tor, IsAlgebraic ℚ z) ∧
      ∀ (F : IntermediateField ℚ ℂ), (∀ s ∈ T_tor, s ∈ F) →
        ∀ z : ℂ, (M : ℂ) * z ∈ L.lattice →
          z ∈ L.lattice ∨ (L.weierstrassP z ∈ F ∧ L.derivWeierstrassP z / 2 ∈ F) := by
  classical
  haveI : NeZero M := ⟨hM0⟩
  set F_inv : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({L.g₂, L.g₃} : Set ℂ)
  have h2_inv : L.g₂ ∈ F_inv :=
    IntermediateField.subset_adjoin ℚ ({L.g₂, L.g₃} : Set ℂ) (by simp)
  have h3_inv : L.g₃ ∈ F_inv :=
    IntermediateField.subset_adjoin ℚ ({L.g₂, L.g₃} : Set ℂ) (by simp)
  haveI : FiniteDimensional ℚ F_inv := by
    refine IntermediateField.finiteDimensional_adjoin ?_
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hg2.isIntegral
    · rw [Set.mem_singleton_iff.mp hx]; exact hg3.isIntegral
  let z_rep : Fin M × Fin M → ℂ :=
    fun p => ((p.1.val : ℂ) * L.ω₁ + (p.2.val : ℂ) * L.ω₂) / (M : ℂ)
  set S_idx : Finset (Fin M × Fin M) :=
    Finset.univ.filter (fun p => z_rep p ∉ L.lattice)
  set T_tor : Finset ℂ :=
    S_idx.image (fun p => L.weierstrassP (z_rep p)) ∪
      S_idx.image (fun p => L.derivWeierstrassP (z_rep p) / 2)
  have hMz_rep : ∀ p : Fin M × Fin M, (M : ℂ) * z_rep p ∈ L.lattice := by
    intro p
    have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM0
    have heq : (M : ℂ) * z_rep p = (p.1.val : ℤ) * L.ω₁ + (p.2.val : ℤ) * L.ω₂ := by
      dsimp only [z_rep]
      rw [mul_div_cancel₀ _ hM_ne]
      push_cast; rfl
    rw [heq]
    exact PeriodPair.mem_lattice.mpr ⟨p.1.val, p.2.val, rfl⟩
  refine ⟨T_tor, ?_, ?_⟩
  · intro w hw
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hw
    have halg_of_int : ∀ x : ℂ, IsIntegral F_inv x → IsAlgebraic ℚ x := fun x hx ↦ by
      haveI : Algebra.IsIntegral ℚ F_inv := Algebra.IsIntegral.of_finite ℚ F_inv
      have hintQ : IsIntegral ℚ x := isIntegral_trans x hx
      exact hintQ.isAlgebraic
    rcases hw with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · have hp' : z_rep p ∉ L.lattice := (Finset.mem_filter.mp hp).2
      exact halg_of_int _
        (isIntegral_weierstrassP_of_torsion L F_inv h2_inv h3_inv hM0 (hMz_rep p) hp').1
    · have hp' : z_rep p ∉ L.lattice := (Finset.mem_filter.mp hp).2
      exact halg_of_int _
        (isIntegral_weierstrassP_of_torsion L F_inv h2_inv h3_inv hM0 (hMz_rep p) hp').2
  · intro F hTF z hz
    by_cases hzL : z ∈ L.lattice
    · exact Or.inl hzL
    refine Or.inr ?_
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hz
    have hM_pos : (0 : ℤ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
    have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM0
    let i_m : Fin M := ⟨(m % (M : ℤ)).toNat, by
      have h1 := Int.emod_nonneg m hM_pos.ne'
      have h2 := Int.emod_lt_of_pos m hM_pos
      omega⟩
    let i_n : Fin M := ⟨(n % (M : ℤ)).toNat, by
      have h1 := Int.emod_nonneg n hM_pos.ne'
      have h2 := Int.emod_lt_of_pos n hM_pos
      omega⟩
    have hm_cast : ((i_m.val : ℕ) : ℤ) = m % (M : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg m hM_pos.ne')
    have hn_cast : ((i_n.val : ℕ) : ℤ) = n % (M : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg n hM_pos.ne')
    have hsub_mem : z - z_rep (i_m, i_n) ∈ L.lattice := by
      refine PeriodPair.mem_lattice.mpr ⟨m / (M : ℤ), n / (M : ℤ), ?_⟩
      have hm_div : (M : ℤ) * (m / (M : ℤ)) + ((i_m.val : ℕ) : ℤ) = m := by
        rw [hm_cast]; exact Int.mul_ediv_add_emod m (M : ℤ)
      have hn_div : (M : ℤ) * (n / (M : ℤ)) + ((i_n.val : ℕ) : ℤ) = n := by
        rw [hn_cast]; exact Int.mul_ediv_add_emod n (M : ℤ)
      apply mul_left_cancel₀ hM_ne
      have hlhs : (M : ℂ) * (((m / (M : ℤ) : ℤ) : ℂ) * L.ω₁ + ((n / (M : ℤ) : ℤ) : ℂ) * L.ω₂) =
          (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ -
            ((i_m.val : ℂ) * L.ω₁ + (i_n.val : ℂ) * L.ω₂) := by
        have hmC : (M : ℂ) * ((m / (M : ℤ) : ℤ) : ℂ) + (i_m.val : ℂ) = (m : ℂ) := by
          exact_mod_cast hm_div
        have hnC : (M : ℂ) * ((n / (M : ℤ) : ℤ) : ℂ) + (i_n.val : ℂ) = (n : ℂ) := by
          exact_mod_cast hn_div
        linear_combination hmC * L.ω₁ + hnC * L.ω₂
      rw [hlhs, hmn, mul_sub, mul_div_cancel₀ _ hM_ne]
    have hrep_notMem : z_rep (i_m, i_n) ∉ L.lattice := fun hmem ↦
      hzL (by simpa using L.lattice.add_mem hsub_mem hmem)
    have hpt_eq : L.weierstrassPoint z = L.weierstrassPoint (z_rep (i_m, i_n)) :=
      L.weierstrassPoint_eq_weierstrassPoint_iff.mpr hsub_mem
    rw [L.weierstrassPoint_of_notMem hzL, L.weierstrassPoint_of_notMem hrep_notMem] at hpt_eq
    injection hpt_eq with hx_eq hy_eq
    have hp_mem : (i_m, i_n) ∈ S_idx :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrep_notMem⟩
    rw [hx_eq, hy_eq]
    exact ⟨hTF _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp_mem)),
      hTF _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp_mem))⟩

/-! ### Step D: `CMMainTheorem` for `G₀` and its positive integer multiples -/

/-- **Step D (principal lattice).** `CMMainTheorem` holds at `G₀ = principalAdeleMatrix P pb hdim`. -/
theorem cmMainTheorem_principal (P : ModularCMPoint) (pb : PowerBasis ℤ (𝓞 P.E))
    (hdim : pb.dim = 2) {b c_int : ℤ} (hb0 : b ≠ 0) (hdisc : b ^ 2 - 4 * c_int < 0)
    (hθgen : pb.gen ^ 2 - b * pb.gen + c_int = 0)
    (j : AlgebraicClosure P.E →+* ℂ)
    (hj : ∀ e : P.E, j (algebraMap P.E (AlgebraicClosure P.E) e) = P.embedding e)
    (τ : AlgebraicClosure P.E ≃ₐ[P.E] AlgebraicClosure P.E) (σ : ComplexGalois)
    (hσ : ∀ x, σ (j x) = j (τ x)) (s : (FiniteAdeles ⊗[ℚ] P.E)ˣ)
    (hs : (QuotientGroup.mk (τ : Field.absoluteGaloisGroup P.E) :
        Field.absoluteGaloisGroupAbelianization P.E) = finiteArtinMap P.E s) :
    let G₀ := principalAdeleMatrix P pb hdim
    let G₀' := GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ (P.adelicAction s) * G₀
    ∃ c : ℂ, c ≠ 0 ∧
      σ (latticePair P.J G₀).g₂ = c ^ 4 * (latticePair P.J G₀').g₂ ∧
      σ (latticePair P.J G₀).g₃ = c ^ 6 * (latticePair P.J G₀').g₃ ∧
      ∀ v_vec r_vec r'_vec : Fin 2 → ℚ,
        IsLatticeRep G₀ v_vec r_vec → IsLatticeRep G₀' v_vec r'_vec →
        hodgeVec P.J r_vec ∉ (latticePair P.J G₀).lattice →
        σ ((latticePair P.J G₀).weierstrassP (hodgeVec P.J r_vec)) =
            c ^ 2 * (latticePair P.J G₀').weierstrassP (hodgeVec P.J r'_vec) ∧
          σ ((latticePair P.J G₀).derivWeierstrassP (hodgeVec P.J r_vec)) =
            c ^ 3 * (latticePair P.J G₀').derivWeierstrassP (hodgeVec P.J r'_vec) := by
  classical
  intro G₀ G₀'
  set L₀ := latticePair P.J G₀
  set L₀' := latticePair P.J G₀'
  -- Rescale `L₀` to a model `L = α • L₀` with algebraic invariants `g₂, g₃`.
  obtain ⟨hFD_j, ⟨α, hL2_j, hL3_j⟩⟩ := exists_numberField_model_latticePair P G₀
  set L : PeriodPair := α • L₀
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {L₀.weierstrassCurve.j}) := hFD_j
  haveI : Algebra.IsIntegral ℚ (IntermediateField.adjoin ℚ {L₀.weierstrassCurve.j}) :=
    Algebra.IsIntegral.of_finite ℚ _
  have hL2_alg : IsAlgebraic ℚ L.g₂ :=
    ((Algebra.IsIntegral.isIntegral (R := ℚ)
      (⟨L.g₂, hL2_j⟩ : IntermediateField.adjoin ℚ {L₀.weierstrassCurve.j})).map
      (IntermediateField.val _)).isAlgebraic
  have hL3_alg : IsAlgebraic ℚ L.g₃ :=
    ((Algebra.IsIntegral.isIntegral (R := ℚ)
      (⟨L.g₃, hL3_j⟩ : IntermediateField.adjoin ℚ {L₀.weierstrassCurve.j})).map
      (IntermediateField.val _)).isAlgebraic
  -- Conjugate lattice `L'` with `L.weierstrassCurve.map σ = L'.weierstrassCurve`.
  obtain ⟨L', hcurve⟩ := CMConjugate.exists_map_eq L (σ : ℂ →+* ℂ)
  have hL'2_eq : L'.g₂ = σ L.g₂ := by
    have ha4 := congrArg WeierstrassCurve.a₄ hcurve
    simp only [WeierstrassCurve.map_a₄, PeriodPair.weierstrassCurve_a₄, map_neg, map_div₀,
      map_ofNat, RingHom.coe_coe] at ha4
    linear_combination 4 * ha4
  have hL'3_eq : L'.g₃ = σ L.g₃ := by
    have ha6 := congrArg WeierstrassCurve.a₆ hcurve
    simp only [WeierstrassCurve.map_a₆, PeriodPair.weierstrassCurve_a₆, map_neg, map_div₀,
      map_ofNat, RingHom.coe_coe] at ha6
    linear_combination 4 * ha6
  have hL'2_alg : IsAlgebraic ℚ L'.g₂ := by
    rw [hL'2_eq]; exact (hL2_alg.isIntegral.map σ.toAlgHom).isAlgebraic
  have hL'3_alg : IsAlgebraic ℚ L'.g₃ := by
    rw [hL'3_eq]; exact (hL3_alg.isIntegral.map σ.toAlgHom).isAlgebraic
  -- Quadratic multiplier `θ` on `L` and commensurability isogeny `m : L' → L`.
  set θ₀ : P.E := algebraMap (𝓞 P.E) P.E pb.gen
  have hθq_val : (P.embedding θ₀) ^ 2 - b * (P.embedding θ₀) + c_int = 0 := by
    have h1 := congrArg (P.embedding.comp (algebraMap (𝓞 P.E) P.E)) hθgen
    simpa [θ₀] using h1
  have hθ_im : (P.embedding θ₀).im ≠ 0 := CMConjugate.im_ne_zero_of_quadratic hdisc hθq_val
  have hθ_ne : P.embedding θ₀ ≠ 0 := fun h0 ↦ hθ_im (by rw [h0]; simp)
  set θ : ℂˣ := Units.mk0 (P.embedding θ₀) hθ_ne
  have hθq : (θ : ℂ) ^ 2 - b * (θ : ℂ) + c_int = 0 := by simpa [θ] using hθq_val
  have hθ_L₀ : ∀ w ∈ L₀.lattice, (θ : ℂ) * w ∈ L₀.lattice := by
    intro w hw
    obtain ⟨e, he_int, rfl⟩ := (mem_principalLattice_iff P pb hdim w).mp hw
    refine (mem_principalLattice_iff P pb hdim _).mpr ⟨θ₀ * e, ?_, by simp [θ]⟩
    rw [map_mul]
    have hθ_int : algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E) θ₀ ∈
        FiniteAdeleRing.integralAdeles (𝓞 P.E) P.E := by
      rw [FiniteAdeleRing.mem_integralAdeles]
      intro w'
      rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      change Valued.v (algebraMap P.E (w'.adicCompletion P.E) (algebraMap (𝓞 P.E) P.E pb.gen)) ≤ 1
      simp only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
        Algebra.algebraMap_self_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
        w'.valuation_of_algebraMap]
      exact w'.intValuation_le_one pb.gen
    exact mul_mem hθ_int he_int
  have hθ_L : ∀ z ∈ L.lattice, (θ : ℂ) * z ∈ L.lattice := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := cm_mem_lattice_smul_iff.mp hz
    exact cm_mem_lattice_smul_iff.mpr ⟨(θ : ℂ) * w, hθ_L₀ w hw, by ring⟩
  obtain ⟨m, hm⟩ := CMConjugate.exists_mul_subset_of_map_eq L hdisc
    ⟨(θ : ℂ), Submodule.mem_leftOrder_iff.mpr hθ_L⟩ hθq (σ : ℂ →+* ℂ) L' hcurve
  obtain ⟨S_φ, hS_φ_alg, hS_φ_desc⟩ :=
    AnalyticCM.exists_finset_descent_scalarIsogeny hL2_alg hL3_alg θ hθ_L
  obtain ⟨S_μ, hS_μ_alg, hS_μ_desc⟩ :=
    AnalyticCM.exists_finset_descent_scalarIsogeny₂ hL'2_alg hL'3_alg hL2_alg hL3_alg m hm
  set d₀ : ℕ := (AnalyticCM.scalarIsogeny m hm).degree
  have hd₀_ne : d₀ ≠ 0 := (AnalyticCM.scalarIsogeny m hm).degree_ne_zero
  -- Define the level-`N` admissible constant set `C N`.
  let C : ℕ → Set ℂ := fun N =>
    {c : ℂ | c ≠ 0 ∧
      σ L₀.g₂ = c ^ 4 * L₀'.g₂ ∧
      σ L₀.g₃ = c ^ 6 * L₀'.g₃ ∧
      ∀ v_vec r_vec r'_vec : Fin 2 → ℚ,
        (∀ i, ∃ z_i : ℤ, (z_i : ℚ) = (N : ℚ) * v_vec i) →
        IsLatticeRep G₀ v_vec r_vec → IsLatticeRep G₀' v_vec r'_vec →
        hodgeVec P.J r_vec ∉ L₀.lattice →
        σ (L₀.weierstrassP (hodgeVec P.J r_vec)) =
            c ^ 2 * L₀'.weierstrassP (hodgeVec P.J r'_vec) ∧
          σ (L₀.derivWeierstrassP (hodgeVec P.J r_vec)) =
            c ^ 3 * L₀'.derivWeierstrassP (hodgeVec P.J r'_vec)}
  -- `C N` is finite for every `N`, as `c ^ 12 = σ Δ₀ / Δ₀'`.
  have hfin : ∀ N, (C N).Finite := by
    intro N
    have hΔ₀' : L₀'.g₂ ^ 3 - 27 * L₀'.g₃ ^ 2 ≠ 0 := by
      rw [← PeriodPair.weierstrassCurve_Δ]
      exact L₀'.weierstrassCurve_Δ_ne_zero
    set ratio : ℂ := σ (L₀.g₂ ^ 3 - 27 * L₀.g₃ ^ 2) / (L₀'.g₂ ^ 3 - 27 * L₀'.g₃ ^ 2)
    set P_poly : ℂ[X] := X ^ 12 - Polynomial.C ratio
    have hP_ne : P_poly ≠ 0 := by
      have hmon : P_poly.Monic := Polynomial.monic_X_pow_sub_C ratio (by norm_num)
      exact hmon.ne_zero
    refine (P_poly.roots.toFinset.finite_toSet).subset fun c hc ↦ ?_
    rcases hc with ⟨-, hg2, hg3, -⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    have hnum : σ (L₀.g₂ ^ 3 - 27 * L₀.g₃ ^ 2) = c ^ 12 * (L₀'.g₂ ^ 3 - 27 * L₀'.g₃ ^ 2) := by
      rw [map_sub, map_mul, map_pow, map_pow, map_ofNat, hg2, hg3]
      ring
    simp only [ratio, hnum, mul_div_cancel_right₀ _ hΔ₀', sub_self]
  -- `C N' ⊆ C N` whenever `N ∣ N'`.
  have hdvd : ∀ N N', N ∣ N' → C N' ⊆ C N := by
    rintro N N' ⟨k, rfl⟩ c ⟨hc0, hg2, hg3, hval⟩
    refine ⟨hc0, hg2, hg3, fun v_vec r_vec r'_vec hNv hr hr' hnot ↦ hval v_vec r_vec r'_vec ?_ hr hr' hnot⟩
    intro i
    obtain ⟨z_i, hz_i⟩ := hNv i
    refine ⟨z_i * (k : ℤ), ?_⟩
    push_cast
    rw [hz_i]; ring
  -- `C N` is nonempty for every `N > 0`.
  have hne : ∀ N, 0 < N → (C N).Nonempty := by
    intro N hN_pos
    have hN0 : N ≠ 0 := hN_pos.ne'
    set N₁ : ℕ := N * d₀
    have hN₁0 : N₁ ≠ 0 := Nat.mul_ne_zero hN0 hd₀_ne
    haveI : NeZero N₁ := ⟨hN₁0⟩
    set M : ℕ := N₁ * d₀
    have hM0 : M ≠ 0 := Nat.mul_ne_zero hN₁0 hd₀_ne
    obtain ⟨T_tor, hT_tor_alg, hT_tor_mem⟩ :=
      exists_finset_torsion_coords L hL2_alg hL3_alg M hM0
    set T_base : Finset ℂ := {L.g₂, L.g₃, L'.g₂, L'.g₃} ∪ S_φ ∪ S_μ ∪ T_tor
    have hT_base_alg : ∀ z ∈ T_base, IsAlgebraic ℚ z := by
      intro z hz
      simp only [T_base, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with (((rfl | rfl | rfl | rfl) | hz) | hz) | hz
      · exact hL2_alg
      · exact hL3_alg
      · exact hL'2_alg
      · exact hL'3_alg
      · exact hS_φ_alg z hz
      · exact hS_μ_alg z hz
      · exact hT_tor_alg z hz
    obtain ⟨F, hNF_F, hGal_F, hAlg_EF, σF, f_RF, hTF, h_alg_EF, hσF_coe, hf_RF⟩ :=
      exists_galois_numberField_for_level P pb hdim j hj τ σ hσ N₁ T_base hT_base_alg
    letI : NumberField F := hNF_F
    letI : IsGalois ℚ F := hGal_F
    letI : Algebra P.E F := hAlg_EF
    have h2 : L.g₂ ∈ F := hTF _ (by simp [T_base])
    have h3 : L.g₃ ∈ F := hTF _ (by simp [T_base])
    have h2' : L'.g₂ ∈ F := hTF _ (by simp [T_base])
    have h3' : L'.g₃ ∈ F := hTF _ (by simp [T_base])
    obtain ⟨φd, hφd⟩ := hS_φ_desc F h2 h3 fun z hz ↦ hTF z (by simp [T_base, hz])
    obtain ⟨μd, hμd⟩ := hS_μ_desc F h2' h3' h2 h3 fun z hz ↦ hTF z (by simp [T_base, hz])
    have hμd_deg : μd.degree = d₀ :=
      (μd.degree_map (algebraMap F ℂ)).symm.trans (congrArg (fun ψ => ψ.degree) hμd)
    have hdN₁ : μd.degree ∣ N₁ := by
      rw [hμd_deg]; exact dvd_mul_left d₀ N
    have htor : ∀ z : ℂ, ((N₁ * μd.degree : ℕ) : ℂ) * z ∈ L.lattice →
        z ∈ L.lattice ∨ (L.weierstrassP z ∈ F ∧ L.derivWeierstrassP z / 2 ∈ F) := by
      rw [hμd_deg]
      exact hT_tor_mem F fun z hz ↦ hTF z (by simp [T_base, hz])
    obtain ⟨p, v, w, hp, hpM, hlo, hfr, hpv, r, a, e_int, hrv, hr_mod, hnorm, hβ_mod, hsz, hlat⟩ :=
      FrobeniusPlace.frobenius_exists_with_place F h2 h3 h2' h3' σ.toRingEquiv σF hσF_coe hcurve
        P.finrank_eq pb hdisc hθgen hb0 hm hθ_L hθq μd hμd φd hφd (h_alg_EF θ₀) N₁ hN₁0 hdN₁ htor
    letI : w.asIdeal.LiesOver v.asIdeal := hlo
    have hpN₁ : ¬ p ∣ N₁ := fun hdiv ↦ hpM <|
      (Int.natCast_dvd_natCast.mpr hdiv).trans
        ⟨2 * b * c_int * (b ^ 2 - 4 * c_int) * μd.degree, by ring⟩
    obtain ⟨π_v, k, x_u, hπ_v, hx_u, hdecomp⟩ :=
      FrobeniusPlace.rayClass_idele_decomposition F N₁ τ s hs σF f_RF hf_RF v w hfr hp hpv hpN₁
    have hv_span : v.asIdeal = Ideal.span {(p : 𝓞 P.E), pb.gen - (r : 𝓞 P.E)} :=
      FrobeniusPlace.v_asIdeal_eq_span pb hdim hp v hpv hrv
    -- Construct the nonzero scaling unit `η = γ * α * (P.embedding k)⁻¹`.
    have hβ_ne : (a : ℂ) + (e_int : ℂ) * (θ : ℂ) ≠ 0 := by
      intro h0
      have him0 := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.intCast_im, zero_add, add_zero, Complex.mul_im,
        Complex.intCast_re, zero_mul, Complex.zero_im, θ, Units.val_mk0] at him0
      have he0 : e_int = 0 := by
        have : (e_int : ℝ) = 0 := (mul_eq_zero.mp him0).resolve_right hθ_im
        exact_mod_cast this
      have ha0 : a = 0 := by
        rw [he0, Int.cast_zero, zero_mul, add_zero] at h0
        exact_mod_cast h0
      rw [ha0, he0] at hnorm
      have hp_pos : (0 : ℤ) < (p : ℤ) * (μd.degree : ℤ) :=
        mul_pos (Nat.cast_pos.mpr hp.pos) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero μd.degree_ne_zero))
      omega
    set γ : ℂˣ := m⁻¹ * Units.mk0 ((a : ℂ) + (e_int : ℂ) * (θ : ℂ)) hβ_ne
    have hγ_val : (γ : ℂ) = (m : ℂ)⁻¹ * ((a : ℂ) + (e_int : ℂ) * (θ : ℂ)) := by simp [γ]
    have hk_ne : P.embedding (k : P.E) ≠ 0 :=
      (map_ne_zero P.embedding).mpr k.ne_zero
    set k_unit : ℂˣ := Units.mk0 (P.embedding (k : P.E)) hk_ne
    set η : ℂˣ := γ * α * k_unit⁻¹
    -- Key valuation equivalence relating `a_s⁻¹ * y` and `π_v * (k⁻¹ * y)`.
    set a_s : (FiniteAdeleRing (𝓞 P.E) P.E)ˣ :=
      Units.map (finiteAdeleTensorHom P.E).toRingHom.toMonoidHom s
    set u_fin : (FiniteAdeleRing (𝓞 P.E) P.E)ˣ := IdeleGroup.toFiniteIdele (𝓞 P.E) P.E x_u
    have hu_int : u_fin ∈ FiniteAdeleRing.integralUnits (𝓞 P.E) P.E :=
      ideleCongruenceSubgroup.toFiniteIdele_mem_integralUnits hx_u
    have hu_val_mem : (u_fin : FiniteAdeleRing (𝓞 P.E) P.E) ∈
        FiniteAdeleRing.integralAdeles (𝓞 P.E) P.E :=
      (FiniteAdeleRing.mem_integralUnits_iff_val_mem_and_inv_mem.mp hu_int).1
    have hu_inv_mem : ((u_fin⁻¹ : (FiniteAdeleRing (𝓞 P.E) P.E)ˣ) :
        FiniteAdeleRing (𝓞 P.E) P.E) ∈ FiniteAdeleRing.integralAdeles (𝓞 P.E) P.E :=
      (FiniteAdeleRing.mem_integralUnits_iff_val_mem_and_inv_mem.mp hu_int).2
    have ha_s_inv_eq : ((a_s⁻¹ : (FiniteAdeleRing (𝓞 P.E) P.E)ˣ) :
        FiniteAdeleRing (𝓞 P.E) P.E) =
        ((u_fin⁻¹ : (FiniteAdeleRing (𝓞 P.E) P.E)ˣ) : FiniteAdeleRing (𝓞 P.E) P.E) *
          ((FiniteAdeleRing.unitsOfAdicCompletion P.E v π_v :
              (FiniteAdeleRing (𝓞 P.E) P.E)ˣ) : FiniteAdeleRing (𝓞 P.E) P.E) *
          (((FiniteAdeleRing.unitEmbedding (𝓞 P.E) P.E k)⁻¹ :
              (FiniteAdeleRing (𝓞 P.E) P.E)ˣ) : FiniteAdeleRing (𝓞 P.E) P.E) := by
      have h1 : a_s⁻¹ = u_fin⁻¹ * FiniteAdeleRing.unitsOfAdicCompletion P.E v π_v *
          (FiniteAdeleRing.unitEmbedding (𝓞 P.E) P.E k)⁻¹ := by
        apply mul_left_cancel (a := a_s)
        have hd : a_s * FiniteAdeleRing.unitsOfAdicCompletion P.E v π_v =
            FiniteAdeleRing.unitEmbedding (𝓞 P.E) P.E k * u_fin := hdecomp
        calc a_s * a_s⁻¹
            = 1 := mul_inv_cancel a_s
          _ = FiniteAdeleRing.unitEmbedding (𝓞 P.E) P.E k *
                (FiniteAdeleRing.unitEmbedding (𝓞 P.E) P.E k)⁻¹ :=
              (mul_inv_cancel _).symm
          _ = FiniteAdeleRing.unitEmbedding (𝓞 P.E) P.E k *
                ((u_fin * u_fin⁻¹) * (FiniteAdeleRing.unitEmbedding (𝓞 P.E) P.E k)⁻¹) := by
              rw [mul_inv_cancel u_fin, one_mul]
          _ = (FiniteAdeleRing.unitEmbedding (𝓞 P.E) P.E k * u_fin) *
                (u_fin⁻¹ * (FiniteAdeleRing.unitEmbedding (𝓞 P.E) P.E k)⁻¹) := by
              simp only [mul_assoc]
          _ = (a_s * FiniteAdeleRing.unitsOfAdicCompletion P.E v π_v) *
                (u_fin⁻¹ * (FiniteAdeleRing.unitEmbedding (𝓞 P.E) P.E k)⁻¹) := by
              rw [← hd]
          _ = a_s * (u_fin⁻¹ * FiniteAdeleRing.unitsOfAdicCompletion P.E v π_v *
                (FiniteAdeleRing.unitEmbedding (𝓞 P.E) P.E k)⁻¹) := by
              simp only [mul_assoc,
                mul_left_comm (FiniteAdeleRing.unitsOfAdicCompletion P.E v π_v) u_fin⁻¹]
      exact congrArg Units.val h1
    -- Identify `((γ * α) : ℂ) * P.embedding y ∈ L'.lattice` with `π_v * y ∈ integralAdeles`.
    have hL'_mem_iff : ∀ y : P.E,
        ((γ * α : ℂˣ) : ℂ) * P.embedding y ∈ L'.lattice ↔
          (FiniteAdeleRing.unitsOfAdicCompletion P.E v π_v : FiniteAdeleRing (𝓞 P.E) P.E) *
            algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E) y ∈
            FiniteAdeleRing.integralAdeles (𝓞 P.E) P.E := by
      intro y
      rw [Units.val_mul, hγ_val, mul_assoc, hlat,
        FrobeniusPlace.unitsOfAdicCompletion_mul_mem_integralAdeles_iff pb v hv_span hπ_v y]
      have h_emb_iff : ∀ x : P.E,
          (α : ℂ) * P.embedding x ∈ L.lattice ↔
            algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E) x ∈
              FiniteAdeleRing.integralAdeles (𝓞 P.E) P.E := by
        intro x
        rw [show L = α • L₀ from rfl, cm_mul_mem_lattice_smul_iff,
          mem_principalLattice_iff P pb hdim]
        exact ⟨fun ⟨e, he, hxe⟩ ↦ P.embedding.injective hxe.symm ▸ he, fun hx ↦ ⟨x, hx, rfl⟩⟩
      have hp_eq : (p : ℂ) * ((α : ℂ) * P.embedding y) =
          (α : ℂ) * P.embedding ((p : P.E) * y) := by
        rw [map_mul, map_natCast]; ring
      have hr_eq : ((θ : ℂ) - (r : ℂ)) * ((α : ℂ) * P.embedding y) =
          (α : ℂ) * P.embedding ((θ₀ - (r : P.E)) * y) := by
        simp only [θ, Units.val_mk0, map_mul, map_sub, map_intCast]; ring
      rw [hp_eq, hr_eq, h_emb_iff, h_emb_iff]
    -- Prove `L'.lattice = (η • L₀').lattice`.
    have hL'_lat_eq : L'.lattice = (η • L₀').lattice := by
      ext u
      rw [cm_mem_lattice_smul_iff]
      constructor
      · intro hu
        set w_c : ℂ := (((γ * α)⁻¹ : ℂˣ) : ℂ) * u
        have hu_eq : u = (γ : ℂ) * ((α : ℂ) * w_c) := by
          simp only [w_c, Units.val_inv_eq_inv_val, Units.val_mul]
          field_simp [γ.ne_zero, α.ne_zero]
        have hlat_w := (hlat ((α : ℂ) * w_c)).mp (by rw [← hγ_val, ← hu_eq]; exact hu)
        have hpw : (p : ℂ) * w_c ∈ L₀.lattice := by
          have : (α : ℂ) * ((p : ℂ) * w_c) ∈ (α • L₀).lattice := by
            rw [← mul_left_comm]; exact hlat_w.1
          exact cm_mul_mem_lattice_smul_iff.mp this
        obtain ⟨y₀, -, hy₀⟩ := (mem_principalLattice_iff P pb hdim _).mp hpw
        have hp_ne_E : (p : P.E) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hp_ne_C : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        set y : P.E := (p : P.E)⁻¹ * y₀
        have hy_emb : P.embedding y = w_c := by
          simp only [y, map_mul, map_inv₀, map_natCast, ← hy₀, inv_mul_cancel_left₀ hp_ne_C]
        have hu_y : ((γ * α : ℂˣ) : ℂ) * P.embedding y ∈ L'.lattice := by
          rw [hy_emb]
          have hwc : ((γ * α : ℂˣ) : ℂ) * w_c = u := by
            dsimp only [w_c]
            rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
          rwa [hwc]
        have hπy := (hL'_mem_iff y).mp hu_y
        refine ⟨P.embedding ((k : P.E) * y), ?_, ?_⟩
        · refine (mem_principalAdelicActionLattice_iff P pb hdim s _).mpr ⟨(k : P.E) * y, ?_, rfl⟩
          rw [ha_s_inv_eq]
          have hky : (((FiniteAdeleRing.unitEmbedding (𝓞 P.E) P.E k)⁻¹ :
              (FiniteAdeleRing (𝓞 P.E) P.E)ˣ) : FiniteAdeleRing (𝓞 P.E) P.E) *
              algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E) ((k : P.E) * y) =
              algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E) y := by
            rw [← map_inv]
            change algebraMap P.E _ ((k⁻¹ : P.Eˣ) : P.E) * algebraMap P.E _ ((k : P.E) * y) = _
            rw [← map_mul, ← mul_assoc, Units.inv_mul, one_mul]
          rw [mul_assoc _ _ (algebraMap P.E _ ((k : P.E) * y)), hky, mul_assoc]
          exact mul_mem hu_inv_mem hπy
        · simp only [η, k_unit, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0,
            map_mul, hy_emb]
          rw [hu_eq]
          field_simp [hk_ne]
      · rintro ⟨z', hz', rfl⟩
        obtain ⟨e, he_int, rfl⟩ := (mem_principalAdelicActionLattice_iff P pb hdim s z').mp hz'
        set y : P.E := ((k⁻¹ : P.Eˣ) : P.E) * e
        have hηe : (η : ℂ) * P.embedding e = ((γ * α : ℂˣ) : ℂ) * P.embedding y := by
          simp only [η, y, k_unit, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0,
            map_mul, map_inv₀]
          ring
        rw [hηe, hL'_mem_iff]
        rw [ha_s_inv_eq] at he_int
        have hke : (((FiniteAdeleRing.unitEmbedding (𝓞 P.E) P.E k)⁻¹ :
            (FiniteAdeleRing (𝓞 P.E) P.E)ˣ) : FiniteAdeleRing (𝓞 P.E) P.E) *
            algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E) e =
            algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E) y := by
          rw [← map_inv]
          change algebraMap P.E _ ((k⁻¹ : P.Eˣ) : P.E) * algebraMap P.E _ e = _
          rw [← map_mul]
        rw [mul_assoc _ _ (algebraMap P.E _ e), hke] at he_int
        have hmul := mul_mem hu_val_mem he_int
        rwa [← mul_assoc, ← mul_assoc, ← Units.val_mul u_fin u_fin⁻¹, mul_inv_cancel, Units.val_one, one_mul] at hmul
    -- Set `c_N := σ (α : ℂ) / (η : ℂ)` and verify `c_N ∈ C N`.
    set c_N : ℂ := σ (α : ℂ) / (η : ℂ)
    have hσα_ne : σ (α : ℂ) ≠ 0 := (map_ne_zero σ).mpr α.ne_zero
    have hc_N_ne : c_N ≠ 0 := div_ne_zero hσα_ne η.ne_zero
    refine ⟨c_N, hc_N_ne, ?_, ?_, ?_⟩
    · -- `g₂` scaling
      have hL2_smul : L.g₂ = L₀.g₂ / (α : ℂ) ^ 4 := PeriodPair.g₂_smul L₀ α
      have hL'2_smul : L'.g₂ = L₀'.g₂ / (η : ℂ) ^ 4 :=
        (PeriodPair.g₂_eq_and_g₃_eq_of_lattice_eq hL'_lat_eq).1.trans (PeriodPair.g₂_smul L₀' η)
      have hL₀2 : L₀.g₂ = (α : ℂ) ^ 4 * L.g₂ := by
        rw [hL2_smul]; field_simp [α.ne_zero]
      rw [hL₀2, map_mul, map_pow, ← hL'2_eq, hL'2_smul]
      dsimp only [c_N]
      field_simp [η.ne_zero]
    · -- `g₃` scaling
      have hL3_smul : L.g₃ = L₀.g₃ / (α : ℂ) ^ 6 := PeriodPair.g₃_smul L₀ α
      have hL'3_smul : L'.g₃ = L₀'.g₃ / (η : ℂ) ^ 6 :=
        (PeriodPair.g₂_eq_and_g₃_eq_of_lattice_eq hL'_lat_eq).2.trans (PeriodPair.g₃_smul L₀' η)
      have hL₀3 : L₀.g₃ = (α : ℂ) ^ 6 * L.g₃ := by
        rw [hL3_smul]; field_simp [α.ne_zero]
      rw [hL₀3, map_mul, map_pow, ← hL'3_eq, hL'3_smul]
      dsimp only [c_N]
      field_simp [η.ne_zero]
    · -- Torsion `(℘, ℘')` scaling at level `N`
      intro v_vec r_vec r'_vec hNv hr hr' hnot
      set e_r : P.E := (orbitEquiv P baseVec₀_ne_zero).symm r_vec
      set e_r' : P.E := (orbitEquiv P baseVec₀_ne_zero).symm r'_vec
      set e_v : P.E := v_vec 0 • (1 : P.E) + v_vec 1 • θ₀
      have hr_emb : hodgeVec P.J r_vec = P.embedding e_r := by
        rw [hodgeVec_eq_embedding_mul P baseVec₀_ne_zero, hodgeVec_baseVec₀, mul_one]
      have hr'_emb : hodgeVec P.J r'_vec = P.embedding e_r' := by
        rw [hodgeVec_eq_embedding_mul P baseVec₀_ne_zero, hodgeVec_baseVec₀, mul_one]
      -- `(N₁ : P.E) * e_v` lies in `𝓞 P.E`, hence `(N₁ : P.E) * e_r` is everywhere integral.
      obtain ⟨z₀, hz₀⟩ := hNv 0
      obtain ⟨z₁, hz₁⟩ := hNv 1
      set o_v : 𝓞 P.E := (d₀ : 𝓞 P.E) * ((z₀ : 𝓞 P.E) + (z₁ : 𝓞 P.E) * pb.gen)
      have hN₁_ev : (N₁ : P.E) * e_v = algebraMap (𝓞 P.E) P.E o_v := by
        dsimp only [N₁, e_v, o_v, θ₀]
        simp only [Algebra.smul_def, eq_ratCast, map_mul, map_add, map_natCast, map_intCast,
          Nat.cast_mul]
        have h0 : (N : ℚ) * v_vec 0 = (z₀ : ℚ) := hz₀.symm
        have h1 : (N : ℚ) * v_vec 1 = (z₁ : ℚ) := hz₁.symm
        have h0E : (N : P.E) * (v_vec 0 : P.E) = (z₀ : P.E) := by exact_mod_cast h0
        have h1E : (N : P.E) * (v_vec 1 : P.E) = (z₁ : P.E) := by exact_mod_cast h1
        linear_combination (d₀ : P.E) * h0E + (d₀ : P.E) * algebraMap (𝓞 P.E) P.E pb.gen * h1E
      have h_er_sub_ev := isLatticeRep_principal_sub_mem P pb hdim hr
      have hN₁_er_int : algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E) ((N₁ : P.E) * e_r) ∈
          FiniteAdeleRing.integralAdeles (𝓞 P.E) P.E := by
        have hsplit : (N₁ : P.E) * e_r = (N₁ : P.E) * (e_r - e_v) + (N₁ : P.E) * e_v := by ring
        rw [hsplit, map_add, map_mul, map_natCast, hN₁_ev]
        have ho_int : algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E) (algebraMap (𝓞 P.E) P.E o_v) ∈
            FiniteAdeleRing.integralAdeles (𝓞 P.E) P.E := by
          rw [FiniteAdeleRing.mem_integralAdeles]
          intro w'
          rw [HeightOneSpectrum.mem_adicCompletionIntegers]
          change Valued.v (algebraMap P.E (w'.adicCompletion P.E) (algebraMap (𝓞 P.E) P.E o_v)) ≤ 1
          simp only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
            Algebra.algebraMap_self_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
            w'.valuation_of_algebraMap]
          exact w'.intValuation_le_one o_v
        exact add_mem (mul_mem (natCast_mem (FiniteAdeleRing.integralAdeles (𝓞 P.E) P.E) N₁) h_er_sub_ev) ho_int
      -- `(u_fin - 1) * e_r ∈ integralAdeles (𝓞 P.E) P.E`.
      have hu_sub_one_er :
          ((u_fin : FiniteAdeleRing (𝓞 P.E) P.E) - 1) *
            algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E) e_r ∈
            FiniteAdeleRing.integralAdeles (𝓞 P.E) P.E := by
        rw [FiniteAdeleRing.mem_integralAdeles]
        intro w'
        rw [HeightOneSpectrum.mem_adicCompletionIntegers]
        change Valued.v ((((u_fin : FiniteAdeleRing (𝓞 P.E) P.E) - 1) *
          algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E) e_r) w') ≤ 1
        rw [FiniteAdeleRing.mul_apply, FiniteAdeleRing.sub_apply, FiniteAdeleRing.one_apply, map_mul]
        have hu_coord : (u_fin : FiniteAdeleRing (𝓞 P.E) P.E) w' - 1 =
            (w'.ideleFiniteCoord x_u : w'.adicCompletion P.E) - 1 := by
          simp [u_fin, IdeleGroup.coe_toFiniteIdele, ← HeightOneSpectrum.coe_ideleFiniteCoord]
        have hval_er : Valued.v ((algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E) e_r) w') =
            w'.valuation P.E e_r := by
          change Valued.v (algebraMap P.E (w'.adicCompletion P.E) e_r) = _
          simp only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
            Algebra.algebraMap_self_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
        rw [hu_coord, hval_er]
        calc Valued.v ((w'.ideleFiniteCoord x_u : w'.adicCompletion P.E) - 1) * w'.valuation P.E e_r
            ≤ WithZero.exp (-((Modulus.spanNat P.E N₁).exponent w' : ℤ)) * w'.valuation P.E e_r :=
              mul_le_mul_of_nonneg_right
                (ideleCongruenceSubgroup.valued_ideleFiniteCoord_sub_one_le hx_u) zero_le
          _ = w'.valuation P.E (N₁ : P.E) * w'.valuation P.E e_r := by
              rw [Modulus.valuation_natCast_eq_exp_neg_exponent_spanNat]
          _ = w'.valuation P.E ((N₁ : P.E) * e_r) := (map_mul _ _ _).symm
          _ ≤ 1 := by
              have hw' := FiniteAdeleRing.mem_integralAdeles.mp hN₁_er_int w'
              rw [HeightOneSpectrum.mem_adicCompletionIntegers] at hw'
              change Valued.v (algebraMap P.E (w'.adicCompletion P.E) ((N₁ : P.E) * e_r)) ≤ 1 at hw'
              simpa only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
                Algebra.algebraMap_self_apply,
                HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] using hw'
      -- `(1 - π_v) * e_r ∈ integralAdeles (𝓞 P.E) P.E`.
      have hπ_sub_er :
          (1 - (FiniteAdeleRing.unitsOfAdicCompletion P.E v π_v :
              FiniteAdeleRing (𝓞 P.E) P.E)) *
            algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E) e_r ∈
            FiniteAdeleRing.integralAdeles (𝓞 P.E) P.E := by
        rw [FiniteAdeleRing.mem_integralAdeles]
        intro w'
        rw [HeightOneSpectrum.mem_adicCompletionIntegers]
        change Valued.v (((1 - (FiniteAdeleRing.unitsOfAdicCompletion P.E v π_v :
          FiniteAdeleRing (𝓞 P.E) P.E)) *
            algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E) e_r) w') ≤ 1
        rw [FiniteAdeleRing.mul_apply, FiniteAdeleRing.sub_apply, FiniteAdeleRing.one_apply, map_mul]
        rcases eq_or_ne v w' with rfl | hw'
        · rw [FiniteAdeleRing.coe_unitsOfAdicCompletion_apply,
            FiniteAdeleRing.ofAdicCompletion_apply_self]
          have h1_π : Valued.v ((1 : v.adicCompletion P.E) - (π_v : v.adicCompletion P.E)) ≤ 1 := by
            have hπ_le : Valued.v (π_v : v.adicCompletion P.E) ≤ 1 := by
              rw [v.isUniformizer_iff_valued_eq_exp_neg_one.mp hπ_v]
              exact (WithZero.exp_lt_one_iff.mpr (by omega)).le
            exact (Valuation.map_sub _ _ _).trans (max_le (Valuation.map_one _).le hπ_le)
          have hN₁_val_v : v.valuation P.E (N₁ : P.E) = 1 := by
            rw [← map_natCast (algebraMap (𝓞 P.E) P.E), v.valuation_of_algebraMap]
            refine v.intValuation_eq_one_iff.mpr fun hNv_mem ↦ ?_
            have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
            have hcop : IsCoprime (p : ℤ) (N₁ : ℤ) :=
              (Irreducible.coprime_iff_not_dvd hpz.irreducible).mpr (by exact_mod_cast hpN₁)
            obtain ⟨u_z, w_z, huw⟩ := hcop
            have h1_mem : (1 : 𝓞 P.E) ∈ v.asIdeal := by
              have huw' : (u_z : 𝓞 P.E) * (p : 𝓞 P.E) + (w_z : 𝓞 P.E) * (N₁ : 𝓞 P.E) = 1 := by
                exact_mod_cast huw
              rw [← huw']
              exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hpv)
                (v.asIdeal.mul_mem_left _ hNv_mem)
            exact v.isPrime.ne_top (v.asIdeal.eq_top_iff_one.mpr h1_mem)
          have her_val_v : Valued.v ((algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E) e_r) v) ≤ 1 := by
            have hv_N₁ := FiniteAdeleRing.mem_integralAdeles.mp hN₁_er_int v
            rw [HeightOneSpectrum.mem_adicCompletionIntegers] at hv_N₁
            change Valued.v (algebraMap P.E (v.adicCompletion P.E) ((N₁ : P.E) * e_r)) ≤ 1 at hv_N₁
            simp only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
              Algebra.algebraMap_self_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
              map_mul, hN₁_val_v, one_mul] at hv_N₁
            change Valued.v (algebraMap P.E (v.adicCompletion P.E) e_r) ≤ 1
            simpa only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
              Algebra.algebraMap_self_apply,
              HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] using hv_N₁
          exact (mul_le_mul' h1_π her_val_v).trans (by simp)
        · rw [FiniteAdeleRing.coe_unitsOfAdicCompletion_apply,
            FiniteAdeleRing.ofAdicCompletion_apply_of_ne P.E hw'.symm]
          simp
      -- Combine to get `π_v * ((k⁻¹ * e_r') - e_r) ∈ integralAdeles`.
      set y' : P.E := ((k⁻¹ : P.Eˣ) : P.E) * e_r'
      have h_sub_rep := isLatticeRep_principal_adelicAction_sub_mem P pb hdim s hr hr'
      have hπ_diff_int :
          (FiniteAdeleRing.unitsOfAdicCompletion P.E v π_v : FiniteAdeleRing (𝓞 P.E) P.E) *
            algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E) (y' - e_r) ∈
            FiniteAdeleRing.integralAdeles (𝓞 P.E) P.E := by
        have h1 := mul_mem hu_val_mem h_sub_rep
        rw [mul_sub, ha_s_inv_eq] at h1
        have hcancel : (u_fin : FiniteAdeleRing (𝓞 P.E) P.E) *
            ((((u_fin⁻¹ : _) : _) *
              (FiniteAdeleRing.unitsOfAdicCompletion P.E v π_v : FiniteAdeleRing (𝓞 P.E) P.E) *
              (((FiniteAdeleRing.unitEmbedding (𝓞 P.E) P.E k)⁻¹ : _) : _)) *
              algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E) e_r') =
            (FiniteAdeleRing.unitsOfAdicCompletion P.E v π_v : FiniteAdeleRing (𝓞 P.E) P.E) *
              algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E) y' := by
          have hke : (((FiniteAdeleRing.unitEmbedding (𝓞 P.E) P.E k)⁻¹ :
              (FiniteAdeleRing (𝓞 P.E) P.E)ˣ) : FiniteAdeleRing (𝓞 P.E) P.E) *
              algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E) e_r' =
              algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E) y' := by
            rw [← map_inv]
            change algebraMap P.E _ ((k⁻¹ : P.Eˣ) : P.E) * algebraMap P.E _ e_r' = _
            rw [← map_mul]
          rw [mul_assoc _ _ (algebraMap P.E _ e_r'), hke,
            ← mul_assoc, ← mul_assoc, ← Units.val_mul u_fin u_fin⁻¹, mul_inv_cancel, Units.val_one, one_mul]
        rw [hcancel] at h1
        have h2 := add_mem (add_mem h1 hu_sub_one_er) hπ_sub_er
        have halg : ((FiniteAdeleRing.unitsOfAdicCompletion P.E v π_v :
              FiniteAdeleRing (𝓞 P.E) P.E) *
              algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E) y' -
            (u_fin : FiniteAdeleRing (𝓞 P.E) P.E) *
              algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E) e_r) +
            (((u_fin : FiniteAdeleRing (𝓞 P.E) P.E) - 1) *
              algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E) e_r) +
            ((1 - (FiniteAdeleRing.unitsOfAdicCompletion P.E v π_v :
                FiniteAdeleRing (𝓞 P.E) P.E)) *
              algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E) e_r) =
            (FiniteAdeleRing.unitsOfAdicCompletion P.E v π_v : FiniteAdeleRing (𝓞 P.E) P.E) *
              algebraMap P.E (FiniteAdeleRing (𝓞 P.E) P.E) (y' - e_r) := by
          rw [map_sub]; ring
        rwa [halg] at h2
      -- Hence `η * hodgeVec r'_vec - γ * (α * hodgeVec r_vec) ∈ L'.lattice`!
      have hdiff_L' :
          (η : ℂ) * hodgeVec P.J r'_vec - (γ : ℂ) * ((α : ℂ) * hodgeVec P.J r_vec) ∈ L'.lattice := by
        have hrew : (η : ℂ) * hodgeVec P.J r'_vec - (γ : ℂ) * ((α : ℂ) * hodgeVec P.J r_vec) =
            ((γ * α : ℂˣ) : ℂ) * P.embedding (y' - e_r) := by
          rw [hr_emb, hr'_emb, map_sub]
          simp only [η, y', k_unit, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0,
            map_mul, map_inv₀]
          ring
        rw [hrew, hL'_mem_iff]
        exact hπ_diff_int
      -- Apply `hsz` at `z_L := (α : ℂ) * hodgeVec P.J r_vec`.
      set z_L : ℂ := (α : ℂ) * hodgeVec P.J r_vec
      have hz_L_notMem : z_L ∉ L.lattice := by
        dsimp only [z_L, L]
        rw [cm_mul_mem_lattice_smul_iff]
        exact hnot
      have hN₁_zL : (N₁ : ℂ) * z_L ∈ L.lattice := by
        dsimp only [z_L, L]
        rw [← mul_left_comm, cm_mul_mem_lattice_smul_iff, hr_emb]
        refine (mem_principalLattice_iff P pb hdim _).mpr ⟨(N₁ : P.E) * e_r, hN₁_er_int, ?_⟩
        rw [map_mul, map_natCast]
      have hsC := hsz z_L hN₁_zL
      rw [← hγ_val] at hsC
      have hquot_eq : (((γ : ℂ) * z_L : ℂ) : ℂ ⧸ L'.lattice.toAddSubgroup) =
          (((η : ℂ) * hodgeVec P.J r'_vec : ℂ) : ℂ ⧸ L'.lattice.toAddSubgroup) := by
        rw [QuotientAddGroup.eq_iff_sub_mem]
        have : (γ : ℂ) * z_L - (η : ℂ) * hodgeVec P.J r'_vec =
            -((η : ℂ) * hodgeVec P.J r'_vec - (γ : ℂ) * ((α : ℂ) * hodgeVec P.J r_vec)) := by
          dsimp only [z_L]; ring
        rw [this]
        exact L'.lattice.toAddSubgroup.neg_mem hdiff_L'
      rw [hquot_eq] at hsC
      have hpt := congrArg L'.weierstrassPointEquiv hsC
      erw [SigmaComplex.weierstrassPoint_sC σ.toRingEquiv hcurve z_L,
        PeriodPair.weierstrassPointEquiv_mk] at hpt
      rw [L.weierstrassPoint_of_notMem hz_L_notMem, Affine.Point.mapAlong_some] at hpt
      erw [AddEquiv.cast_apply, Affine.Point.cast_some hcurve] at hpt
      have hηr'_notMem : (η : ℂ) * hodgeVec P.J r'_vec ∉ L'.lattice := by
        intro hmem
        rw [L'.weierstrassPoint_of_mem hmem] at hpt
        nomatch hpt
      rw [L'.weierstrassPoint_of_notMem hηr'_notMem] at hpt
      injection hpt with hx_eq hy_eq
      change σ (L.weierstrassP z_L) = _ at hx_eq
      change σ (L.derivWeierstrassP z_L / 2) = _ at hy_eq
      -- Rescale `(℘, ℘')` from `(L, L')` back to `(L₀, L₀')`.
      have hwp_L : L.weierstrassP z_L = L₀.weierstrassP (hodgeVec P.J r_vec) / (α : ℂ) ^ 2 :=
        PeriodPair.weierstrassP_smul L₀ α (hodgeVec P.J r_vec)
      have hdwp_L : L.derivWeierstrassP z_L =
          L₀.derivWeierstrassP (hodgeVec P.J r_vec) / (α : ℂ) ^ 3 :=
        PeriodPair.derivWeierstrassP_smul L₀ α (hodgeVec P.J r_vec)
      have hwp_L' : L'.weierstrassP ((η : ℂ) * hodgeVec P.J r'_vec) =
          L₀'.weierstrassP (hodgeVec P.J r'_vec) / (η : ℂ) ^ 2 := by
        rw [congrFun (PeriodPair.weierstrassP_eq_of_lattice_eq hL'_lat_eq) _]
        exact PeriodPair.weierstrassP_smul L₀' η (hodgeVec P.J r'_vec)
      have hdwp_L' : L'.derivWeierstrassP ((η : ℂ) * hodgeVec P.J r'_vec) =
          L₀'.derivWeierstrassP (hodgeVec P.J r'_vec) / (η : ℂ) ^ 3 := by
        rw [congrFun (PeriodPair.derivWeierstrassP_eq_of_lattice_eq hL'_lat_eq) _]
        exact PeriodPair.derivWeierstrassP_smul L₀' η (hodgeVec P.J r'_vec)
      refine ⟨?_, ?_⟩
      · have hL₀_wp : L₀.weierstrassP (hodgeVec P.J r_vec) = (α : ℂ) ^ 2 * L.weierstrassP z_L := by
          rw [hwp_L]; field_simp [α.ne_zero]
        rw [hL₀_wp, map_mul, map_pow, hx_eq, hwp_L']
        dsimp only [c_N]
        field_simp [η.ne_zero]
      · have hL₀_dwp : L₀.derivWeierstrassP (hodgeVec P.J r_vec) =
            (α : ℂ) ^ 3 * L.derivWeierstrassP z_L := by
          rw [hdwp_L]; field_simp [α.ne_zero]
        have hy_eq' : σ (L.derivWeierstrassP z_L) =
            L'.derivWeierstrassP ((η : ℂ) * hodgeVec P.J r'_vec) := by
          rw [map_div₀, map_ofNat] at hy_eq
          linear_combination 2 * hy_eq
        rw [hL₀_dwp, map_mul, map_pow, hy_eq', hdwp_L']
        dsimp only [c_N]
        field_simp [η.ne_zero]
  -- Pigeonhole over all levels `N` yields one universal constant `c₀`.
  obtain ⟨c₀, hc₀_all⟩ := LevelConstant.exists_forall_level C hfin hne hdvd
  obtain ⟨hc₀_ne, hg2_0, hg3_0, -⟩ := hc₀_all 1 Nat.one_pos
  refine ⟨c₀, hc₀_ne, hg2_0, hg3_0, fun v_vec r_vec r'_vec hr hr' hnot ↦ ?_⟩
  set N : ℕ := (v_vec 0).den * (v_vec 1).den
  have hN_pos : 0 < N := Nat.mul_pos (v_vec 0).den_pos (v_vec 1).den_pos
  refine (hc₀_all N hN_pos).2.2.2 v_vec r_vec r'_vec ?_ hr hr' hnot
  intro i
  fin_cases i
  · obtain ⟨z₀, hz₀⟩ := exists_int_eq_mul_of_den_dvd (v_vec 0) (m := N) (dvd_mul_right _ _)
    exact ⟨z₀, by dsimp; rw [hz₀]; ring⟩
  · obtain ⟨z₁, hz₁⟩ := exists_int_eq_mul_of_den_dvd (v_vec 1) (m := N) (dvd_mul_left _ _)
    exact ⟨z₁, by dsimp; rw [hz₁]; ring⟩

/-- Scalar matrix `f • I₂` in `GL₂(ℚ)` for `f : ℚˣ`. -/
def rationalScalarGL2 (f : ℚˣ) : RationalMatrixGL2 :=
  Units.map (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ)).toMonoidHom f

@[simp]
theorem rationalScalarGL2_val (f : ℚˣ) :
    (rationalScalarGL2 f : Matrix (Fin 2) (Fin 2) ℚ) =
      algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) (f : ℚ) := rfl

@[simp]
theorem rationalScalarGL2_inv_val (f : ℚˣ) :
    (((rationalScalarGL2 f)⁻¹ : RationalMatrixGL2) : Matrix (Fin 2) (Fin 2) ℚ) =
      algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) ((f⁻¹ : ℚˣ) : ℚ) := rfl

/-- **Step D (scaled principal lattice).** `CMMainTheorem` holds for every positive integer scalar
multiple `G₁ = rationalMatrixToFiniteAdeles (rationalScalarGL2 f * q₀)` of `G₀`. -/
theorem cmMainTheorem_scaledPrincipal (P : ModularCMPoint) (pb : PowerBasis ℤ (𝓞 P.E))
    (hdim : pb.dim = 2) {b c_int : ℤ} (hb0 : b ≠ 0) (hdisc : b ^ 2 - 4 * c_int < 0)
    (hθgen : pb.gen ^ 2 - b * pb.gen + c_int = 0)
    (j : AlgebraicClosure P.E →+* ℂ)
    (hj : ∀ e : P.E, j (algebraMap P.E (AlgebraicClosure P.E) e) = P.embedding e)
    (τ : AlgebraicClosure P.E ≃ₐ[P.E] AlgebraicClosure P.E) (σ : ComplexGalois)
    (hσ : ∀ x, σ (j x) = j (τ x)) (s : (FiniteAdeles ⊗[ℚ] P.E)ˣ)
    (hs : (QuotientGroup.mk (τ : Field.absoluteGaloisGroup P.E) :
        Field.absoluteGaloisGroupAbelianization P.E) = finiteArtinMap P.E s)
    (f : ℕ) (hf : f ≠ 0) :
    let f_Q : ℚˣ := Units.mk0 (f : ℚ) (Nat.cast_ne_zero.mpr hf)
    let G₁ := rationalMatrixToFiniteAdeles (rationalScalarGL2 f_Q * principalQMatrix P pb hdim)
    let G₁' := GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ (P.adelicAction s) * G₁
    ∃ c : ℂ, c ≠ 0 ∧
      σ (latticePair P.J G₁).g₂ = c ^ 4 * (latticePair P.J G₁').g₂ ∧
      σ (latticePair P.J G₁).g₃ = c ^ 6 * (latticePair P.J G₁').g₃ ∧
      ∀ v_vec r_vec r'_vec : Fin 2 → ℚ,
        IsLatticeRep G₁ v_vec r_vec → IsLatticeRep G₁' v_vec r'_vec →
        hodgeVec P.J r_vec ∉ (latticePair P.J G₁).lattice →
        σ ((latticePair P.J G₁).weierstrassP (hodgeVec P.J r_vec)) =
            c ^ 2 * (latticePair P.J G₁').weierstrassP (hodgeVec P.J r'_vec) ∧
          σ ((latticePair P.J G₁).derivWeierstrassP (hodgeVec P.J r_vec)) =
            c ^ 3 * (latticePair P.J G₁').derivWeierstrassP (hodgeVec P.J r'_vec) := by
  intro f_Q G₁ G₁'
  set G₀ := principalAdeleMatrix P pb hdim
  set G₀' := GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ (P.adelicAction s) * G₀
  obtain ⟨c₀, hc₀_ne, hg2_0, hg3_0, htor_0⟩ :=
    cmMainTheorem_principal P pb hdim hb0 hdisc hθgen j hj τ σ hσ s hs
  change σ (latticePair P.J G₀).g₂ = c₀ ^ 4 * (latticePair P.J G₀').g₂ at hg2_0
  change σ (latticePair P.J G₀).g₃ = c₀ ^ 6 * (latticePair P.J G₀').g₃ at hg3_0
  set f_A : FiniteAdeleMatrixGL2 := rationalMatrixToFiniteAdeles (rationalScalarGL2 f_Q)
  have hf_A_val : (f_A : Matrix (Fin 2) (Fin 2) FiniteAdeles) =
      algebraMap FiniteAdeles (Matrix (Fin 2) (Fin 2) FiniteAdeles)
        (algebraMap ℚ FiniteAdeles (f : ℚ)) := by
    apply Matrix.ext; intro i l
    simp only [f_A, rationalMatrixToFiniteAdeles, Matrix.GeneralLinearGroup.map_apply,
      rationalScalarGL2_val, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
    split_ifs <;> simp [f_Q]
  have hf_A_inv_val : ((f_A⁻¹ : FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) FiniteAdeles) =
      algebraMap FiniteAdeles (Matrix (Fin 2) (Fin 2) FiniteAdeles)
        (algebraMap ℚ FiniteAdeles (f : ℚ)⁻¹) := by
    have : f_A⁻¹ = rationalMatrixToFiniteAdeles (rationalScalarGL2 f_Q⁻¹) := by
      rw [← map_inv]; congr 1
    rw [this]
    apply Matrix.ext; intro i l
    simp only [rationalMatrixToFiniteAdeles, Matrix.GeneralLinearGroup.map_apply,
      rationalScalarGL2_val, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
    split_ifs <;> simp [f_Q]
  have hG₁_eq : G₁ = f_A * G₀ := by
    dsimp only [G₁, f_A, G₀, principalAdeleMatrix]
    rw [map_mul]
  have hG₁'_eq : G₁' = f_A * G₀' := by
    dsimp only [G₁', G₀']
    rw [hG₁_eq, ← mul_assoc, ← mul_assoc]
    congr 1
    apply Matrix.GeneralLinearGroup.ext
    intro i l
    have hcomm : (f_A : Matrix (Fin 2) (Fin 2) FiniteAdeles) *
        ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ (P.adelicAction s) :
            FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) FiniteAdeles) =
        ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ (P.adelicAction s) :
            FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) FiniteAdeles) *
          (f_A : Matrix (Fin 2) (Fin 2) FiniteAdeles) := by
      rw [hf_A_val]
      exact (Algebra.commute_algebraMap_left _ _).eq
    exact congrFun (congrFun hcomm.symm i) l
  set f_C : ℂˣ := Units.mk0 (f : ℂ) (Nat.cast_ne_zero.mpr hf)
  have hf_Q_ne : (f : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hf
  have hf_C_ne : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hf
  have hhodge_scale : ∀ x : Fin 2 → ℚ,
      hodgeVec P.J ((f : ℚ)⁻¹ • x) = (f : ℂ)⁻¹ * hodgeVec P.J x := by
    intro x
    simp only [hodgeVec, hodgeVecR, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_inv,
      Rat.cast_natCast, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
    ring
  -- Scaling of lattices under `f_A * H`.
  have hlat_scale : ∀ H : FiniteAdeleMatrixGL2,
      (latticePair P.J (f_A * H)).lattice = (f_C • latticePair P.J H).lattice := by
    intro H
    ext z
    rw [cm_mem_lattice_smul_iff]
    constructor
    · intro hz
      obtain ⟨x, rfl⟩ := exists_hodgeVec_of_mem_latticePair P.J (f_A * H) hz
      have hx_lat : x ∈ rationalAdelicLattice (f_A * H) :=
        (hodgeVec_mem_latticePair_iff P.J (f_A * H) x).mp hz
      have hx_H : (f : ℚ)⁻¹ • x ∈ rationalAdelicLattice H := by
        rw [cm_rationalAdelicLattice_mem_iff] at hx_lat ⊢
        have hvec : rationalVectorToFiniteAdeles ((f : ℚ)⁻¹ • x) =
            ((f_A⁻¹ : FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) FiniteAdeles).mulVec
              (rationalVectorToFiniteAdeles x) := by
          funext i
          rw [hf_A_inv_val, Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal]
          change algebraMap ℚ FiniteAdeles ((f : ℚ)⁻¹ * x i) = _
          rw [map_mul]
          rfl
        rw [hvec, Matrix.mulVec_mulVec]
        have hmul_inv : ((H⁻¹ : FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) FiniteAdeles) *
            ((f_A⁻¹ : FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) FiniteAdeles) =
            (((f_A * H)⁻¹ : FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) FiniteAdeles) := by
          rw [mul_inv_rev, Matrix.GeneralLinearGroup.coe_mul]
        rwa [hmul_inv]
      refine ⟨hodgeVec P.J ((f : ℚ)⁻¹ • x),
        (hodgeVec_mem_latticePair_iff P.J H _).mpr hx_H, ?_⟩
      rw [hhodge_scale]
      simp only [f_C, Units.val_mk0, mul_inv_cancel_left₀ hf_C_ne]
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨y, rfl⟩ := exists_hodgeVec_of_mem_latticePair P.J H hw
      have hy_H : y ∈ rationalAdelicLattice H :=
        (hodgeVec_mem_latticePair_iff P.J H y).mp hw
      have hfy_eq : (f_C : ℂ) * hodgeVec P.J y = hodgeVec P.J ((f : ℚ) • y) := by
        have := hhodge_scale ((f : ℚ) • y)
        rw [smul_smul, inv_mul_cancel₀ hf_Q_ne, one_smul] at this
        rw [this]
        simp [f_C, mul_inv_cancel_left₀ hf_C_ne]
      rw [hfy_eq, hodgeVec_mem_latticePair_iff, cm_rationalAdelicLattice_mem_iff]
      rw [cm_rationalAdelicLattice_mem_iff] at hy_H
      have hvec : (((f_A * H)⁻¹ : FiniteAdeleMatrixGL2) :
          Matrix (Fin 2) (Fin 2) FiniteAdeles).mulVec
            (rationalVectorToFiniteAdeles ((f : ℚ) • y)) =
          ((H⁻¹ : FiniteAdeleMatrixGL2) : Matrix (Fin 2) (Fin 2) FiniteAdeles).mulVec
            (rationalVectorToFiniteAdeles y) := by
        rw [mul_inv_rev, Matrix.GeneralLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hf_A_inv_val,
          Matrix.algebraMap_eq_diagonal]
        congr 1
        funext i
        rw [Matrix.mulVec_diagonal]
        change algebraMap ℚ FiniteAdeles ((f : ℚ)⁻¹) * algebraMap ℚ FiniteAdeles ((f : ℚ) * y i) =
          algebraMap ℚ FiniteAdeles (y i)
        rw [← map_mul, inv_mul_cancel_left₀ hf_Q_ne]
      rw [hvec]
      exact hy_H
  -- Scaling of `IsLatticeRep` under `f_A * H`.
  have hrep_scale : ∀ (H : FiniteAdeleMatrixGL2) (v_vec r_vec : Fin 2 → ℚ),
      IsLatticeRep (f_A * H) v_vec r_vec → IsLatticeRep H v_vec ((f : ℚ)⁻¹ • r_vec) := by
    rintro H v_vec r_vec ⟨w, hw, hr_eq⟩
    refine ⟨w, hw, ?_⟩
    funext i
    have hi := congrFun hr_eq i
    simp only [Matrix.GeneralLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hf_A_val,
      Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal] at hi
    have hi' : algebraMap ℚ RationalFiniteAdeleRing (r_vec i) =
        algebraMap ℚ RationalFiniteAdeleRing (f : ℚ) *
          (H : Matrix (Fin 2) (Fin 2) RationalFiniteAdeleRing).mulVec
            ((fun i => algebraMap ℚ RationalFiniteAdeleRing (v_vec i)) + w) i := hi
    change algebraMap ℚ RationalFiniteAdeleRing ((f : ℚ)⁻¹ * r_vec i) = _
    rw [map_mul, hi', ← mul_assoc, ← map_mul, inv_mul_cancel₀ hf_Q_ne, map_one, one_mul]
  have hL₁_lat := hlat_scale G₀
  rw [← hG₁_eq] at hL₁_lat
  have hL₁'_lat := hlat_scale G₀'
  rw [← hG₁'_eq] at hL₁'_lat
  have hσ_f : σ (f : ℂ) = (f : ℂ) := map_natCast σ f
  refine ⟨c₀, hc₀_ne, ?_, ?_, ?_⟩
  · rw [(PeriodPair.g₂_eq_and_g₃_eq_of_lattice_eq hL₁_lat).1,
      (PeriodPair.g₂_eq_and_g₃_eq_of_lattice_eq hL₁'_lat).1,
      PeriodPair.g₂_smul, PeriodPair.g₂_smul]
    simp only [f_C, Units.val_mk0, map_div₀, map_pow, hσ_f]
    rw [hg2_0, mul_div_assoc]
  · rw [(PeriodPair.g₂_eq_and_g₃_eq_of_lattice_eq hL₁_lat).2,
      (PeriodPair.g₂_eq_and_g₃_eq_of_lattice_eq hL₁'_lat).2,
      PeriodPair.g₃_smul, PeriodPair.g₃_smul]
    simp only [f_C, Units.val_mk0, map_div₀, map_pow, hσ_f]
    rw [hg3_0, mul_div_assoc]
  · intro v_vec r_vec r'_vec hr₁ hr₁' hnot₁
    have hr₀ : IsLatticeRep G₀ v_vec ((f : ℚ)⁻¹ • r_vec) :=
      hrep_scale G₀ v_vec r_vec (hG₁_eq ▸ hr₁)
    have hr₀' : IsLatticeRep G₀' v_vec ((f : ℚ)⁻¹ • r'_vec) :=
      hrep_scale G₀' v_vec r'_vec (hG₁'_eq ▸ hr₁')
    have hnot₀ : hodgeVec P.J ((f : ℚ)⁻¹ • r_vec) ∉ (latticePair P.J G₀).lattice := by
      intro hmem
      apply hnot₁
      rw [hL₁_lat]
      have : hodgeVec P.J r_vec = (f_C : ℂ) * hodgeVec P.J ((f : ℚ)⁻¹ • r_vec) := by
        rw [hhodge_scale]; simp [f_C, mul_inv_cancel_left₀ hf_C_ne]
      rw [this, cm_mul_mem_lattice_smul_iff]
      exact hmem
    obtain ⟨hwp₀, hdwp₀⟩ := htor_0 v_vec _ _ hr₀ hr₀' hnot₀
    change σ ((latticePair P.J G₀).weierstrassP _) = c₀ ^ 2 * (latticePair P.J G₀').weierstrassP _ at hwp₀
    change σ ((latticePair P.J G₀).derivWeierstrassP _) = c₀ ^ 3 * (latticePair P.J G₀').derivWeierstrassP _ at hdwp₀
    have hwp₁ : (latticePair P.J G₁).weierstrassP (hodgeVec P.J r_vec) =
        (latticePair P.J G₀).weierstrassP (hodgeVec P.J ((f : ℚ)⁻¹ • r_vec)) / (f : ℂ) ^ 2 := by
      rw [congrFun (PeriodPair.weierstrassP_eq_of_lattice_eq hL₁_lat) _]
      have : hodgeVec P.J r_vec = (f_C : ℂ) * hodgeVec P.J ((f : ℚ)⁻¹ • r_vec) := by
        rw [hhodge_scale]; simp [f_C, mul_inv_cancel_left₀ hf_C_ne]
      conv_lhs => rw [this]
      exact PeriodPair.weierstrassP_smul _ f_C _
    have hwp₁' : (latticePair P.J G₁').weierstrassP (hodgeVec P.J r'_vec) =
        (latticePair P.J G₀').weierstrassP (hodgeVec P.J ((f : ℚ)⁻¹ • r'_vec)) / (f : ℂ) ^ 2 := by
      rw [congrFun (PeriodPair.weierstrassP_eq_of_lattice_eq hL₁'_lat) _]
      have : hodgeVec P.J r'_vec = (f_C : ℂ) * hodgeVec P.J ((f : ℚ)⁻¹ • r'_vec) := by
        rw [hhodge_scale]; simp [f_C, mul_inv_cancel_left₀ hf_C_ne]
      conv_lhs => rw [this]
      exact PeriodPair.weierstrassP_smul _ f_C _
    have hdwp₁ : (latticePair P.J G₁).derivWeierstrassP (hodgeVec P.J r_vec) =
        (latticePair P.J G₀).derivWeierstrassP (hodgeVec P.J ((f : ℚ)⁻¹ • r_vec)) / (f : ℂ) ^ 3 := by
      rw [congrFun (PeriodPair.derivWeierstrassP_eq_of_lattice_eq hL₁_lat) _]
      have : hodgeVec P.J r_vec = (f_C : ℂ) * hodgeVec P.J ((f : ℚ)⁻¹ • r_vec) := by
        rw [hhodge_scale]; simp [f_C, mul_inv_cancel_left₀ hf_C_ne]
      conv_lhs => rw [this]
      exact PeriodPair.derivWeierstrassP_smul _ f_C _
    have hdwp₁' : (latticePair P.J G₁').derivWeierstrassP (hodgeVec P.J r'_vec) =
        (latticePair P.J G₀').derivWeierstrassP (hodgeVec P.J ((f : ℚ)⁻¹ • r'_vec)) / (f : ℂ) ^ 3 := by
      rw [congrFun (PeriodPair.derivWeierstrassP_eq_of_lattice_eq hL₁'_lat) _]
      have : hodgeVec P.J r'_vec = (f_C : ℂ) * hodgeVec P.J ((f : ℚ)⁻¹ • r'_vec) := by
        rw [hhodge_scale]; simp [f_C, mul_inv_cancel_left₀ hf_C_ne]
      conv_lhs => rw [this]
      exact PeriodPair.derivWeierstrassP_smul _ f_C _
    rw [hwp₁, hwp₁', hdwp₁, hdwp₁', map_div₀, map_div₀, map_pow, map_pow, hσ_f, hwp₀, hdwp₀,
      mul_div_assoc, mul_div_assoc]
    exact ⟨rfl, rfl⟩

end VasiuICM.CanonicalShimuraModel

#print axioms VasiuICM.CanonicalShimuraModel.cmMainTheorem_principal
#print axioms VasiuICM.CanonicalShimuraModel.cmMainTheorem_scaledPrincipal
