import RequestProject.Vasiu.GeneralHomogeneousCoordinateAway

/-! The actual homogeneous evaluation formula for arbitrary variable sets
and every degree, retaining literal coordinate fractions. -/
noncomputable section
universe u
open HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

theorem generalHomogeneousCoordinateAway_homogeneous_eval
    {σ : Type u} {R : Type u} [CommRing R] (F : MvPolynomial σ R)
    (n : ℕ) (hF : F.IsHomogeneous n) (j : σ) :
    MvPolynomial.eval₂Hom (generalHomogeneousCoordinateAwayConstants (R := R) j)
      (generalHomogeneousCoordinateAwayRatio (R := R) j) F = (Away.mk (MvPolynomial.homogeneousSubmodule σ R)
        (MvPolynomial.isHomogeneous_X R j) n F
        (by simpa only [smul_eq_mul,mul_one] using! hF)) := by
  let P := MvPolynomial σ R
  let L := Localization.Away (MvPolynomial.X j : P)
  let H := Away (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X j)
  let f : H →+* L :=
    { toFun := HomogeneousLocalization.val
      map_one' := HomogeneousLocalization.val_one
      map_mul' := HomogeneousLocalization.val_mul
      map_zero' := HomogeneousLocalization.val_zero
      map_add' := HomogeneousLocalization.val_add }
  let c := algebraMap P L (MvPolynomial.X j)
  let a : σ → L := fun i => f (generalHomogeneousCoordinateAwayRatio (R := R) j i)
  let ρ : R →+* L := (algebraMap P L).comp MvPolynomial.C
  have hc : IsUnit c := IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X j : P)
  have hscalar : f.comp (generalHomogeneousCoordinateAwayConstants (R := R) j) = ρ := by
    ext r
    change Localization.mk (MvPolynomial.C r)
      (1 : Submonoid.powers (MvPolynomial.X j : P)) = algebraMap P L (MvPolynomial.C r)
    simp only [Localization.mk_eq_mk',IsLocalization.mk'_one]
    rfl
  have ha (i : σ) : c * a i = algebraMap P L (MvPolynomial.X i) := by
    change (algebraMap P L (MvPolynomial.X j)) *
      (generalHomogeneousCoordinateAwayRatio (R := R) j i).val =
      algebraMap P L (MvPolynomial.X i)
    rw [generalHomogeneousCoordinateAwayRatio,Away.val_mk,Localization.mk_eq_mk']
    simpa only [pow_one] using!
      IsLocalization.mk'_spec' L (MvPolynomial.X i : P)
        (⟨MvPolynomial.X j,⟨1,by simp⟩⟩ : Submonoid.powers (MvPolynomial.X j : P))
  have heval : MvPolynomial.eval₂Hom ρ (fun i => algebraMap P L (MvPolynomial.X i)) =
      algebraMap P L := by
    ext <;> simp [ρ] <;> rfl
  have hr := homogeneous_eval_rescale ρ a c F n hF
  have hafun : (fun i => c * a i) = (fun i => algebraMap P L (MvPolynomial.X i)) := funext ha
  rw [hafun,heval] at hr
  have hmk : c^n * f ((Away.mk (MvPolynomial.homogeneousSubmodule σ R)
        (MvPolynomial.isHomogeneous_X R j) n F
        (by simpa only [smul_eq_mul,mul_one] using! hF))) = algebraMap P L F := by
    change (algebraMap P L (MvPolynomial.X j))^n *
      ((Away.mk (MvPolynomial.homogeneousSubmodule σ R)
        (MvPolynomial.isHomogeneous_X R j) n F
        (by simpa only [smul_eq_mul,mul_one] using! hF))).val = algebraMap P L F
    rw [Away.val_mk,Localization.mk_eq_mk']
    simpa only [map_pow] using!
      IsLocalization.mk'_spec' L F
        (⟨MvPolynomial.X j ^ n,⟨n,rfl⟩⟩ : Submonoid.powers (MvPolynomial.X j : P))
  have hfinal : f (MvPolynomial.eval₂Hom (generalHomogeneousCoordinateAwayConstants (R := R) j)
      (generalHomogeneousCoordinateAwayRatio (R := R) j) F) = f ((Away.mk (MvPolynomial.homogeneousSubmodule σ R)
        (MvPolynomial.isHomogeneous_X R j) n F
        (by simpa only [smul_eq_mul,mul_one] using! hF))) := by
    apply (hc.pow n).mul_left_cancel
    rw [MvPolynomial.map_eval₂Hom,hscalar]
    exact hr.symm.trans hmk.symm
  apply HomogeneousLocalization.val_injective _
  exact hfinal

end VasiuICM
#print axioms VasiuICM.generalHomogeneousCoordinateAway_homogeneous_eval
