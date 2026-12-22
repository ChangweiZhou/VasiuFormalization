import RequestProject.Vasiu.PolynomialCoordinateAwayGeneration
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.Localization.Away.Basic

noncomputable section
universe u v w
open HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type w}

/-- Actual degree-zero localization evaluation, obtained by restricting the
native Away.lift of polynomial evaluation to HomogeneousLocalization.Away. -/
def polynomialCoordinateAwayEvaluation
    {R : Type u} {C : Type v} [CommRing R] [CommRing C]
    (ρ : R →+* C) (a : σ → C) (j : σ) (ha : IsUnit (a j)) :
    Away (MvPolynomial.homogeneousSubmodule σ R)
      (MvPolynomial.X j) →+* C :=
  (IsLocalization.Away.lift (S := Localization.Away (MvPolynomial.X j : MvPolynomial σ R))
    (g := MvPolynomial.eval₂Hom ρ a) (MvPolynomial.X j)
    (by simpa only [MvPolynomial.eval₂Hom_X'] using! ha)).comp
      (algebraMap _ (Localization.Away (MvPolynomial.X j : MvPolynomial σ R)))

/-- The actual evaluated homogeneous fraction satisfies the denominator
identity. This avoids imposing a field or choosing inverses in C. -/
theorem polynomialCoordinateAwayEvaluation_mk_spec
    {R : Type u} {C : Type v} [CommRing R] [CommRing C]
    (ρ : R →+* C) (a : σ → C) (j : σ) (ha : IsUnit (a j))
    (k : ℕ) (p : MvPolynomial σ R)
    (hp : p ∈ MvPolynomial.homogeneousSubmodule σ R (k • (1 : ℕ))) :
    (a j)^k * polynomialCoordinateAwayEvaluation ρ a j ha
      (Away.mk (MvPolynomial.homogeneousSubmodule σ R)
        (MvPolynomial.isHomogeneous_X R j) k p hp) =
      MvPolynomial.eval₂Hom ρ a p := by
  let L := IsLocalization.Away.lift
    (S := Localization.Away (MvPolynomial.X j : MvPolynomial σ R))
    (g := MvPolynomial.eval₂Hom ρ a) (MvPolynomial.X j)
    (show IsUnit (MvPolynomial.eval₂Hom ρ a (MvPolynomial.X j)) by
      simpa only [MvPolynomial.eval₂Hom_X'] using! ha)
  have h := congrArg L (IsLocalization.mk'_spec'
    (Localization.Away (MvPolynomial.X j : MvPolynomial σ R)) p
    (⟨(MvPolynomial.X j)^k,⟨k,rfl⟩⟩ : Submonoid.powers (MvPolynomial.X j)))
  change (a j)^k * L ((Away.mk (MvPolynomial.homogeneousSubmodule σ R)
    (MvPolynomial.isHomogeneous_X R j) k p hp).val) = _
  rw [Away.val_mk,Localization.mk_eq_mk']
  simpa only [L,map_mul,IsLocalization.Away.lift_eq,map_pow,MvPolynomial.eval₂Hom_X'] using! h

/-- Common coordinate rescaling disappears on the degree-zero localization.
Both actual coordinate evaluations are defined because their j-coordinates
are units. No equality of Proj points or scheme morphisms is assumed. -/
theorem polynomialCoordinateAwayEvaluation_rescale
    {R : Type u} {C : Type v} [CommRing R] [CommRing C]
    (ρ : R →+* C) (a b : σ → C) (j : σ)
    (ha : IsUnit (a j)) (hb : IsUnit (b j))
    (c : C) (hba : ∀ i, b i = c * a i) :
    polynomialCoordinateAwayEvaluation ρ a j ha =
      polynomialCoordinateAwayEvaluation ρ b j hb := by
  ext z
  obtain ⟨k,p,hp,rfl⟩ := Away.mk_surjective
    (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.isHomogeneous_X R j) z
  have haeq := polynomialCoordinateAwayEvaluation_mk_spec ρ a j ha k p hp
  have hbeq := polynomialCoordinateAwayEvaluation_mk_spec ρ b j hb k p hp
  have hpk : p.IsHomogeneous k := by simpa only [smul_eq_mul,mul_one] using! hp
  have hev : MvPolynomial.eval₂Hom ρ b p = c^k * MvPolynomial.eval₂Hom ρ a p := by
    rw [show b = (fun i => c * a i) from funext hba]
    exact homogeneous_eval_rescale ρ a c p k hpk
  apply (IsUnit.pow k hb).mul_left_cancel
  calc
    (b j)^k * _ = (c * a j)^k * _ := by rw [hba j]
    _ = c^k * ((a j)^k * _) := by rw [mul_pow,mul_assoc]
    _ = c^k * MvPolynomial.eval₂Hom ρ a p := congrArg (fun q => c^k * q) haeq
    _ = MvPolynomial.eval₂Hom ρ b p := hev.symm
    _ = (b j)^k * _ := hbeq.symm


theorem polynomialCoordinateAwayEvaluation_ratio_spec
    {R : Type u} {C : Type v} [CommRing R] [CommRing C]
    (ρ : R →+* C) (a : σ → C) (j : σ) (ha : IsUnit (a j)) (i : σ) :
    a j * polynomialCoordinateAwayEvaluation ρ a j ha
      (polynomialCoordinateAwayRatio j i) = a i := by
  simpa only [polynomialCoordinateAwayRatio,pow_one,MvPolynomial.eval₂Hom_X'] using!
    polynomialCoordinateAwayEvaluation_mk_spec ρ a j ha 1 (MvPolynomial.X i)
      (by simpa only [smul_eq_mul,mul_one] using! MvPolynomial.isHomogeneous_X R i)

theorem polynomialCoordinateAwayEvaluation_ratio_of_one
    {R : Type u} {C : Type v} [CommRing R] [CommRing C]
    (ρ : R →+* C) (a : σ → C) (j : σ) (ha : IsUnit (a j)) (hj : a j = 1) (i : σ) :
    polynomialCoordinateAwayEvaluation ρ a j ha (polynomialCoordinateAwayRatio j i) = a i := by
  simpa only [hj,one_mul] using! polynomialCoordinateAwayEvaluation_ratio_spec ρ a j ha i

theorem polynomialCoordinateAwayEvaluation_constant
    {R : Type u} {C : Type v} [CommRing R] [CommRing C]
    (ρ : R →+* C) (a : σ → C) (j : σ) (ha : IsUnit (a j)) (r : R) :
    polynomialCoordinateAwayEvaluation ρ a j ha (polynomialCoordinateAwayConstants (R := R) j r) = ρ r := by
  have hC : polynomialCoordinateAwayConstants (R := R) j r =
      Away.mk (MvPolynomial.homogeneousSubmodule σ R)
        (MvPolynomial.isHomogeneous_X R j) 0 (MvPolynomial.C r)
        (by simpa using! MvPolynomial.isHomogeneous_C (σ := σ) r) := by
    apply HomogeneousLocalization.val_injective _
    change Localization.mk (MvPolynomial.C r) (1 : Submonoid.powers (MvPolynomial.X j)) =
      Localization.mk (MvPolynomial.C r) ⟨MvPolynomial.X j^0,_⟩
    congr 1
  rw [hC]
  simpa only [pow_zero,one_mul,MvPolynomial.eval₂Hom_C] using!
    polynomialCoordinateAwayEvaluation_mk_spec ρ a j ha 0 (MvPolynomial.C r)
      (by simpa using! MvPolynomial.isHomogeneous_C (σ := σ) r)

end VasiuICM
#print axioms VasiuICM.polynomialCoordinateAwayEvaluation_rescale

#print axioms VasiuICM.polynomialCoordinateAwayEvaluation_ratio_spec
#print axioms VasiuICM.polynomialCoordinateAwayEvaluation_ratio_of_one
#print axioms VasiuICM.polynomialCoordinateAwayEvaluation_constant
