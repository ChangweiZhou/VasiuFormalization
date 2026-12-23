import RequestProject.Vasiu.PolynomialCoordinateAwayEvaluation

/-! The actual standard chart D₊(X_none) of projective Option-variables is
an affine polynomial ring. Both directions and structural constants are
constructed explicitly, for arbitrary rings and arbitrary variable sets. -/
noncomputable section
universe u
open HomogeneousLocalization
namespace VasiuICM.FiniteCoordinate
attribute [local instance] MvPolynomial.gradedAlgebra
variable {ι : Type} {R : Type u} [CommRing R]

abbrev OptionHomogeneousChartAway (ι : Type) (R : Type u) [CommRing R] :=
  Away (MvPolynomial.homogeneousSubmodule (Option ι) R) (MvPolynomial.X (none : Option ι))

def optionChartPolynomialToAway : MvPolynomial ι R →+* OptionHomogeneousChartAway ι R :=
  MvPolynomial.eval₂Hom (polynomialCoordinateAwayConstants (R := R) (none : Option ι))
    (fun i => polynomialCoordinateAwayRatio (R := R) none (some i))

def optionChartAwayToPolynomial : OptionHomogeneousChartAway ι R →+* MvPolynomial ι R :=
  polynomialCoordinateAwayEvaluation MvPolynomial.C
    (fun i : Option ι => i.elim 1 MvPolynomial.X) none isUnit_one

theorem optionChartAwayToPolynomial_mk
    (n : ℕ) (p : MvPolynomial (Option ι) R)
    (hp : p ∈ MvPolynomial.homogeneousSubmodule (Option ι) R (n • (1 : ℕ))) :
    optionChartAwayToPolynomial (ι := ι) (R := R) (Away.mk _ (MvPolynomial.isHomogeneous_X R none) n p hp) =
      MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Option ι => i.elim 1 MvPolynomial.X) p := by
  simpa only [optionChartAwayToPolynomial,Option.elim_none,one_pow,one_mul] using!
    polynomialCoordinateAwayEvaluation_mk_spec
      (MvPolynomial.C : R →+* MvPolynomial ι R)
      (fun i : Option ι => i.elim 1 MvPolynomial.X) none isUnit_one n p hp

@[simp] theorem optionChartAwayToPolynomial_constant (r : R) :
    optionChartAwayToPolynomial (ι := ι) (R := R)
      (polynomialCoordinateAwayConstants (R := R) (none : Option ι) r) = MvPolynomial.C r := by
  have hC : polynomialCoordinateAwayConstants (R := R) (none : Option ι) r =
      Away.mk (MvPolynomial.homogeneousSubmodule (Option ι) R)
        (MvPolynomial.isHomogeneous_X R none) 0 (MvPolynomial.C r)
        (by simpa using! MvPolynomial.isHomogeneous_C (σ := Option ι) r) := by
    apply HomogeneousLocalization.val_injective _
    change Localization.mk (MvPolynomial.C r)
      (1 : Submonoid.powers (MvPolynomial.X (none : Option ι))) =
      Localization.mk (MvPolynomial.C r) ⟨MvPolynomial.X (none : Option ι)^0,_⟩
    congr 1
  rw [hC,optionChartAwayToPolynomial_mk]
  exact MvPolynomial.eval₂Hom_C _ _ _

@[simp] theorem optionChartAwayToPolynomial_ratio (i : Option ι) :
    optionChartAwayToPolynomial (ι := ι) (R := R) (polynomialCoordinateAwayRatio (R := R) none i) =
      i.elim 1 MvPolynomial.X := by
  rw [polynomialCoordinateAwayRatio,optionChartAwayToPolynomial_mk]
  exact MvPolynomial.eval₂Hom_X' _ _ _

@[simp] theorem optionChartPolynomialToAway_C (r : R) :
    optionChartPolynomialToAway (ι := ι) (R := R) (MvPolynomial.C r : MvPolynomial ι R) =
      polynomialCoordinateAwayConstants (R := R) (none : Option ι) r :=
  MvPolynomial.eval₂Hom_C _ _ _

@[simp] theorem optionChartPolynomialToAway_X (i : ι) :
    optionChartPolynomialToAway (ι := ι) (R := R) (MvPolynomial.X i : MvPolynomial ι R) =
      polynomialCoordinateAwayRatio (R := R) none (some i) :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem optionChartAwayToPolynomial_leftInverse :
    Function.LeftInverse (optionChartAwayToPolynomial (ι := ι) (R := R)) (optionChartPolynomialToAway (ι := ι) (R := R)) := by
  have h : optionChartAwayToPolynomial.comp optionChartPolynomialToAway =
      RingHom.id (MvPolynomial ι R) := by
    ext <;> simp
  intro p
  exact DFunLike.congr_fun h p

theorem optionChartAwayToPolynomial_rightInverse :
    Function.RightInverse (optionChartAwayToPolynomial (ι := ι) (R := R)) (optionChartPolynomialToAway (ι := ι) (R := R)) := by
  intro z
  obtain ⟨n,p,hp,rfl⟩ := Away.mk_surjective
    (MvPolynomial.homogeneousSubmodule (Option ι) R) (MvPolynomial.isHomogeneous_X R none) z
  rw [optionChartAwayToPolynomial_mk,MvPolynomial.map_eval₂Hom]
  have hc : optionChartPolynomialToAway.comp (MvPolynomial.C : R →+* MvPolynomial ι R) =
      polynomialCoordinateAwayConstants (R := R) (none : Option ι) := by
    apply RingHom.ext
    intro r
    exact optionChartPolynomialToAway_C r
  have ha : (fun i : Option ι => optionChartPolynomialToAway (ι := ι) (R := R)
      (i.elim 1 MvPolynomial.X)) = polynomialCoordinateAwayRatio (R := R) none := by
    funext i
    cases i with
    | none => simp [polynomialCoordinateAwayRatio_self]
    | some i => simp
  rw [hc,ha]
  exact polynomialCoordinateAway_homogeneous_eval p n
    (by simpa only [smul_eq_mul,mul_one] using! hp) none

def optionHomogeneousChartPolynomialEquiv : OptionHomogeneousChartAway ι R ≃+* MvPolynomial ι R :=
  { optionChartAwayToPolynomial (ι := ι) (R := R) with
    invFun := optionChartPolynomialToAway (ι := ι) (R := R)
    left_inv := optionChartAwayToPolynomial_rightInverse
    right_inv := optionChartAwayToPolynomial_leftInverse }

theorem optionHomogeneousChartPolynomialEquiv_constants :
    (optionHomogeneousChartPolynomialEquiv (ι := ι) (R := R)).toRingHom.comp
      (polynomialCoordinateAwayConstants (R := R) none) = MvPolynomial.C := by
  apply RingHom.ext
  intro r
  exact optionChartAwayToPolynomial_constant r

def optionHomogeneousChartPolynomialAlgEquiv :
    letI := (polynomialCoordinateAwayConstants (R := R) (none : Option ι)).toAlgebra
    -- Mathlib Dec 2026: name the algebra actions, which `≃ₐ[R]` no longer picks by itself.
    @AlgEquiv R (OptionHomogeneousChartAway ι R) (MvPolynomial ι R) _ _ _ _ Algebra.toSMul Algebra.toSMul := by
  letI := (polynomialCoordinateAwayConstants (R := R) (none : Option ι)).toAlgebra
  exact (AlgEquiv.ofCommutes (optionHomogeneousChartPolynomialEquiv) (fun r => optionChartAwayToPolynomial_constant r))

end VasiuICM.FiniteCoordinate
#print axioms VasiuICM.FiniteCoordinate.optionHomogeneousChartPolynomialEquiv
#print axioms VasiuICM.FiniteCoordinate.optionHomogeneousChartPolynomialEquiv_constants
#print axioms VasiuICM.FiniteCoordinate.optionHomogeneousChartPolynomialAlgEquiv
