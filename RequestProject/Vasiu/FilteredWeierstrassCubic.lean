import RequestProject.Vasiu.HomogeneousCoordinateRescaling
import Mathlib.Tactic.Ring

noncomputable section
universe u v
namespace VasiuICM
open MvPolynomial

/-- The homogeneous cubic dictated by the checked filtered section relation.
Coordinates are ordered [1,x,y]. No geometric factorization is asserted here. -/
def filteredWeierstrassCubic {R : Type u} [CommRing R]
    (a1 a2 a3 a4 a6 : R) : MvPolynomial (Fin 3) R :=
  X 2 ^ 2 * X 0 - X 1 ^ 3 - C a1 * (X 0 * X 1 * X 2) -
    C a2 * (X 0 * X 1 ^ 2) - C a3 * (X 0 ^ 2 * X 2) -
    C a4 * (X 0 ^ 2 * X 1) - C a6 * X 0 ^ 3

theorem filteredWeierstrassCubic_homogeneous {R : Type u} [CommRing R]
    (a1 a2 a3 a4 a6 : R) :
    (filteredWeierstrassCubic a1 a2 a3 a4 a6).IsHomogeneous 3 := by
  have hx (i : Fin 3) := isHomogeneous_X R i
  have hpow (i : Fin 3) (n : ℕ) := isHomogeneous_X_pow (R := R) i n
  have h1 := (((hx 0).mul (hx 1)).mul (hx 2)).C_mul a1
  have h2 := ((hx 0).mul (hpow 1 2)).C_mul a2
  have h3 := ((hpow 0 2).mul (hx 2)).C_mul a3
  have h4 := ((hpow 0 2).mul (hx 1)).C_mul a4
  have h6 := (hpow 0 3).C_mul a6
  exact ((((((hpow 2 2).mul (hx 0)).sub (hpow 1 3)).sub h1).sub h2).sub h3).sub h4 |>.sub h6


/-- Exact homogenization calculation over an arbitrary coefficient ring.
The input is the scalar evaluation of the filtered degree-six relation. -/
theorem filteredWeierstrassCubic_eval_from_filtered_relation
    {R : Type u} {B : Type v} [CommRing R] [CommRing B] (ρ : R →+* B)
    (a1 a2 a3 a4 a6 : R) (t x y : B)
    (h : y*y - x*(x*x) = ρ a6*t^6 + ρ a4*t^4*x + ρ a3*t^3*y +
      ρ a2*t^2*(x*x) + ρ a1*t*(x*y)) :
    eval₂Hom ρ ![t^3,t*x,y] (filteredWeierstrassCubic a1 a2 a3 a4 a6) = 0 := by
  simp only [filteredWeierstrassCubic,map_sub,map_mul,map_pow,eval₂Hom_X',eval₂Hom_C,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  change y^2*t^3 - (t*x)^3 - ρ a1*(t^3*(t*x)*y) -
    ρ a2*(t^3*(t*x)^2) - ρ a3*((t^3)^2*y) - ρ a4*((t^3)^2*(t*x)) -
      ρ a6*(t^3)^3 = 0
  calc
    _ = t^3 * ((y*y-x*(x*x)) - (ρ a6*t^6 + ρ a4*t^4*x + ρ a3*t^3*y +
      ρ a2*t^2*(x*x) + ρ a1*t*(x*y))) := by ring
    _ = 0 := by rw [h,sub_self,mul_zero]

end VasiuICM
#print axioms VasiuICM.filteredWeierstrassCubic_homogeneous
#print axioms VasiuICM.filteredWeierstrassCubic_eval_from_filtered_relation
