import RequestProject.Vasiu.HomogeneousCubicChartCoordinateReadback
import RequestProject.Vasiu.WeierstrassMiddleChartUnit

/-! Homogeneous rescaling proves the literal chart equation;
no identification with a separately presented affine cubic is assumed. -/
noncomputable section
universe u
open HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Actual structural constants in the degree-zero chart. -/
def homogeneousCoordinateAwayConstants {R : Type u} [CommRing R] (j : Fin 3) :
    R →+* Away (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X j) :=
  (fromZeroRingHom (MvPolynomial.homogeneousSubmodule (Fin 3) R) _).comp
    (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin 3) R 0))

def homogeneousCoordinateAwayRatio {R : Type u} [CommRing R] (j i : Fin 3) :
    Away (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X j) :=
  Away.mk _ (MvPolynomial.isHomogeneous_X R j) 1 (MvPolynomial.X i)
    (by simpa only [smul_eq_mul,mul_one] using! MvPolynomial.isHomogeneous_X R i)

theorem homogeneousCoordinateAwayRatio_self {R : Type u} [CommRing R] (j : Fin 3) :
    homogeneousCoordinateAwayRatio (R := R) j j = 1 := by
  apply HomogeneousLocalization.val_injective _
  simp only [homogeneousCoordinateAwayRatio,Away.val_mk,pow_one,val_one]
  exact Localization.mk_self (⟨MvPolynomial.X j,⟨1,by simp⟩⟩ :
    Submonoid.powers (MvPolynomial.X j : MvPolynomial (Fin 3) R))

theorem homogeneousCubicChartElement_eq_eval
    {R : Type u} [CommRing R] (F : MvPolynomial (Fin 3) R)
    (hF : F.IsHomogeneous 3) (j : Fin 3) :
    (MvPolynomial.eval₂Hom (homogeneousCoordinateAwayConstants j)
      (homogeneousCoordinateAwayRatio j) : MvPolynomial (Fin 3) R →+* _) F = homogeneousCubicChartElement F hF j := by
  let P := MvPolynomial (Fin 3) R
  let L := Localization.Away (MvPolynomial.X j : P)
  let H := Away (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X j)
  let f : H →+* L :=
    { toFun := HomogeneousLocalization.val
      map_one' := HomogeneousLocalization.val_one
      map_mul' := HomogeneousLocalization.val_mul
      map_zero' := HomogeneousLocalization.val_zero
      map_add' := HomogeneousLocalization.val_add }
  let c := algebraMap P L (MvPolynomial.X j)
  let a : Fin 3 → L := fun i => f (homogeneousCoordinateAwayRatio j i)
  let ρ : R →+* L := (algebraMap P L).comp MvPolynomial.C
  have hc : IsUnit c := IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X j : P)
  have hscalar : f.comp (homogeneousCoordinateAwayConstants j) = ρ := by
    ext r
    change Localization.mk (MvPolynomial.C r)
      (1 : Submonoid.powers (MvPolynomial.X j : P)) = algebraMap P L (MvPolynomial.C r)
    simp only [Localization.mk_eq_mk',IsLocalization.mk'_one]
    rfl
  have ha (i : Fin 3) : c * a i = algebraMap P L (MvPolynomial.X i) := by
    change (algebraMap P L (MvPolynomial.X j)) *
      (homogeneousCoordinateAwayRatio (R := R) j i).val =
      algebraMap P L (MvPolynomial.X i)
    rw [homogeneousCoordinateAwayRatio,Away.val_mk,Localization.mk_eq_mk']
    simpa only [pow_one] using!
      IsLocalization.mk'_spec' L (MvPolynomial.X i : P)
        (⟨MvPolynomial.X j,⟨1,by simp⟩⟩ : Submonoid.powers (MvPolynomial.X j : P))
  have heval : MvPolynomial.eval₂Hom ρ (fun i => algebraMap P L (MvPolynomial.X i)) =
      algebraMap P L := by
    ext <;> simp [ρ] <;> rfl
  have hr := homogeneous_eval_rescale ρ a c F 3 hF
  have hafun : (fun i => c * a i) = (fun i => algebraMap P L (MvPolynomial.X i)) := funext ha
  rw [hafun,heval] at hr
  have hmk : c^3 * f (homogeneousCubicChartElement F hF j) = algebraMap P L F := by
    change (algebraMap P L (MvPolynomial.X j))^3 *
      (homogeneousCubicChartElement F hF j).val = algebraMap P L F
    rw [homogeneousCubicChartElement,Away.val_mk,Localization.mk_eq_mk']
    simpa only [map_pow] using!
      IsLocalization.mk'_spec' L F
        (⟨MvPolynomial.X j ^ 3,⟨3,rfl⟩⟩ : Submonoid.powers (MvPolynomial.X j : P))
  have hfinal : f ((MvPolynomial.eval₂Hom (homogeneousCoordinateAwayConstants j)
      (homogeneousCoordinateAwayRatio j) : MvPolynomial (Fin 3) R →+* _) F) = f (homogeneousCubicChartElement F hF j) := by
    apply (hc.pow 3).mul_left_cancel
    rw [MvPolynomial.map_eval₂Hom,hscalar]
    exact hr.symm.trans hmk.symm
  apply HomogeneousLocalization.val_injective _
  exact hfinal

def homogeneousCubicChartConstants {R : Type u} [CommRing R]
    (F : MvPolynomial (Fin 3) R) (hF : F.IsHomogeneous 3) (j : Fin 3) :
    R →+* HomogeneousCubicChartRing F hF j :=
  (Ideal.Quotient.mk (homogeneousCubicChartIdeal F hF j)).comp
    (homogeneousCoordinateAwayConstants j)

theorem homogeneousCubicChart_coordinates_equation
    {R : Type u} [CommRing R] (F : MvPolynomial (Fin 3) R)
    (hF : F.IsHomogeneous 3) (j : Fin 3) :
    MvPolynomial.eval₂Hom (homogeneousCubicChartConstants F hF j)
      (homogeneousCubicChartCoordinate F hF j) F = 0 := by
  change MvPolynomial.eval₂Hom
    ((Ideal.Quotient.mk (homogeneousCubicChartIdeal F hF j)).comp
      (homogeneousCoordinateAwayConstants j))
    (fun i => Ideal.Quotient.mk _ (homogeneousCoordinateAwayRatio j i)) F = 0
  rw [← MvPolynomial.map_eval₂Hom,homogeneousCubicChartElement_eq_eval F hF j]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

theorem homogeneousCubicChartCoordinate_self
    {R : Type u} [CommRing R] (F : MvPolynomial (Fin 3) R)
    (hF : F.IsHomogeneous 3) (j : Fin 3) :
    homogeneousCubicChartCoordinate F hF j j = 1 := by
  change Ideal.Quotient.mk (homogeneousCubicChartIdeal F hF j)
    (homogeneousCoordinateAwayRatio (R := R) j j) = 1
  rw [homogeneousCoordinateAwayRatio_self,map_one]

end VasiuICM

#print axioms VasiuICM.homogeneousCubicChartElement_eq_eval
#print axioms VasiuICM.homogeneousCubicChart_coordinates_equation
#print axioms VasiuICM.homogeneousCubicChartCoordinate_self
