import RequestProject.Vasiu.HomogeneousCoordinateRescaling
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.Localization.Away.Basic

noncomputable section
universe u v
open HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Actual degree-zero localization evaluation, obtained by restricting the
native Away.lift of polynomial evaluation to HomogeneousLocalization.Away. -/
def homogeneousCoordinateAwayEvaluation
    {R : Type u} {C : Type v} [CommRing R] [CommRing C]
    (ρ : R →+* C) (a : Fin 3 → C) (j : Fin 3) (ha : IsUnit (a j)) :
    Away (MvPolynomial.homogeneousSubmodule (Fin 3) R)
      (MvPolynomial.X j) →+* C :=
  (IsLocalization.Away.lift (S := Localization.Away (MvPolynomial.X j : MvPolynomial (Fin 3) R))
    (g := MvPolynomial.eval₂Hom ρ a) (MvPolynomial.X j)
    (by simpa only [MvPolynomial.eval₂Hom_X'] using! ha)).comp
      (algebraMap _ (Localization.Away (MvPolynomial.X j : MvPolynomial (Fin 3) R)))

/-- The actual evaluated homogeneous fraction satisfies the denominator
identity. This avoids imposing a field or choosing inverses in C. -/
theorem homogeneousCoordinateAwayEvaluation_mk_spec
    {R : Type u} {C : Type v} [CommRing R] [CommRing C]
    (ρ : R →+* C) (a : Fin 3 → C) (j : Fin 3) (ha : IsUnit (a j))
    (k : ℕ) (p : MvPolynomial (Fin 3) R)
    (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin 3) R (k • (1 : ℕ))) :
    (a j)^k * homogeneousCoordinateAwayEvaluation ρ a j ha
      (Away.mk (MvPolynomial.homogeneousSubmodule (Fin 3) R)
        (MvPolynomial.isHomogeneous_X R j) k p hp) =
      MvPolynomial.eval₂Hom ρ a p := by
  let L := IsLocalization.Away.lift
    (S := Localization.Away (MvPolynomial.X j : MvPolynomial (Fin 3) R))
    (g := MvPolynomial.eval₂Hom ρ a) (MvPolynomial.X j)
    (show IsUnit (MvPolynomial.eval₂Hom ρ a (MvPolynomial.X j)) by
      simpa only [MvPolynomial.eval₂Hom_X'] using! ha)
  have h := congrArg L (IsLocalization.mk'_spec'
    (Localization.Away (MvPolynomial.X j : MvPolynomial (Fin 3) R)) p
    (⟨(MvPolynomial.X j)^k,⟨k,rfl⟩⟩ : Submonoid.powers (MvPolynomial.X j)))
  change (a j)^k * L ((Away.mk (MvPolynomial.homogeneousSubmodule (Fin 3) R)
    (MvPolynomial.isHomogeneous_X R j) k p hp).val) = _
  rw [Away.val_mk,Localization.mk_eq_mk']
  simpa only [L,map_mul,IsLocalization.Away.lift_eq,map_pow,MvPolynomial.eval₂Hom_X'] using! h

/-- Common coordinate rescaling disappears on the degree-zero localization.
Both actual coordinate evaluations are defined because their j-coordinates
are units. No equality of Proj points or scheme morphisms is assumed. -/
theorem homogeneousCoordinateAwayEvaluation_rescale
    {R : Type u} {C : Type v} [CommRing R] [CommRing C]
    (ρ : R →+* C) (a b : Fin 3 → C) (j : Fin 3)
    (ha : IsUnit (a j)) (hb : IsUnit (b j))
    (c : C) (hba : ∀ i, b i = c * a i) :
    homogeneousCoordinateAwayEvaluation ρ a j ha =
      homogeneousCoordinateAwayEvaluation ρ b j hb := by
  ext z
  obtain ⟨k,p,hp,rfl⟩ := Away.mk_surjective
    (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.isHomogeneous_X R j) z
  have haeq := homogeneousCoordinateAwayEvaluation_mk_spec ρ a j ha k p hp
  have hbeq := homogeneousCoordinateAwayEvaluation_mk_spec ρ b j hb k p hp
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

end VasiuICM
#print axioms VasiuICM.homogeneousCoordinateAwayEvaluation_rescale
