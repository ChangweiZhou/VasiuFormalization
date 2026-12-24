import RequestProject.Vasiu.StandardModularFixedQuotientEtale
import RequestProject.Vasiu.StandardModularIntegralLevelThreeCyclotomic
import Mathlib.LinearAlgebra.TensorProduct.Basis

-- Mathlib Dec 2026: with the project-wide `respectTransparency := false`, instance search
-- here runs away; this file uses the Lean default.
set_option backward.isDefEq.respectTransparency true

/-!
# The actual deck cover is cyclotomic base change of its fixed algebra

The invariant coordinate U=2B+C satisfies C=−U(2ζ+1) for the existing
cyclotomic map ζ=B/(B+C). Thus 1,ζ is another basis of the actual cover over
its actual invariants. Comparing it with the scalar extension of the existing
cyclotomic basis proves that the canonical multiplication map is an algebra
isomorphism. This supplies a genuine base-change square for smooth descent;
no source-descent hypothesis or desired comparison is assumed.
-/

noncomputable section
namespace VasiuICM.StandardModularCyclotomicFixedBaseChange
open scoped TensorProduct
open StandardModularIntegralLevelThree StandardModularIntegralComponentBase
open StandardModularIntegralAdjointQuotient StandardModularIntegralDeckQuotient
open StandardModularIntegralDeckInvolution (sigmaRingHom)
open FiniteGroupQuotient

attribute [local instance] StandardModularIntegralDeckQuotient.affineSelfDistribMulAction
attribute [local instance] StandardModularIntegralAdjointQuotient.affineSelfModule

variable (R : Type) [CommRing R]

abbrev Fixed := invariantSubalgebra R (CoordinateRing R) DeckGroup

local instance fixedSelfModule : Module (Fixed R) (Fixed R) := Semiring.toModule

local instance fixedTensorModule : Module (Fixed R) (Fixed R ⊗[R] Extension R) :=
  TensorProduct.leftModule

/-- The actual invariant coordinate used in the basis change. -/
def invariantU : Fixed R :=
  ⟨2 * b R + c R, by
    apply (mem_invariantSubalgebra_iff_sigma R _).mpr
    change sigmaRingHom R (2 * StandardModularIntegralDeckInvolution.b R +
      StandardModularIntegralDeckInvolution.c R) = _
    rw [map_add, map_mul, map_ofNat,
      StandardModularIntegralDeckInvolution.sigmaRingHom_b,
      StandardModularIntegralDeckInvolution.sigmaRingHom_c]
    change 2 * (b R + c R) + -c R = 2 * b R + c R
    ring⟩

/-- The basis change is an identity in the actual coordinate ring. -/
theorem c_eq_invariantU_zeta :
    c R = -(invariantU R : CoordinateRing R) * (2 * zeta R + 1) := by
  change c R = -(2 * b R + c R) * (2 * (b R * bcInv R) + 1)
  linear_combination 2 * bcInv R * quadratic_relation R -
    2 * (b R + c R) * bc_mul_bcInv R

variable (h2 : IsUnit (2 : R))

/-- Independence follows from the already proved basis 1,C and the exact
basis-change identity. It requires no inverse of U as extra data. -/
theorem zetaLinearIndependent (h2 : IsUnit (2 : R)) :
    LinearIndependent (Fixed R) ![(1 : CoordinateRing R), zeta R] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have hst' : (s : CoordinateRing R) + (t : CoordinateRing R) * zeta R = 0 := by
    simpa only [Algebra.smul_def, Subalgebra.algebraMap_eq, mul_one] using! hst
  let a : Fixed R := 2 * s * invariantU R - t * invariantU R
  let d : Fixed R := -t
  have ha : sigmaRingHom R (a : CoordinateRing R) = a :=
    (mem_invariantSubalgebra_iff_sigma R _).mp a.property
  have hd : sigmaRingHom R (d : CoordinateRing R) = d :=
    (mem_invariantSubalgebra_iff_sigma R _).mp d.property
  have had : (a : CoordinateRing R) + (d : CoordinateRing R) *
      StandardModularIntegralDeckInvolution.c R = 0 := by
    change 2 * (s : CoordinateRing R) * (invariantU R : CoordinateRing R) -
      (t : CoordinateRing R) * (invariantU R : CoordinateRing R) +
        -(t : CoordinateRing R) * c R = 0
    linear_combination 2 * (invariantU R : CoordinateRing R) * hst' -
      (t : CoordinateRing R) * c_eq_invariantU_zeta R
  have hz := (eq_zero_of_invariant_combination R h2 _ _ ha hd had).2
  have ht : t = 0 := by
    apply Subtype.ext
    change (t : CoordinateRing R) = 0
    change -(t : CoordinateRing R) = 0 at hz
    exact neg_eq_zero.mp hz
  refine ⟨?_, ht⟩
  apply Subtype.ext
  simpa only [ht, ZeroMemClass.coe_zero, zero_mul, add_zero] using! hst'

/-- The same pair spans because it expresses the actual deck basis 1,C. -/
theorem span_one_zeta_eq_top (h2 : IsUnit (2 : R)) :
    Submodule.span (Fixed R) ({1, zeta R} : Set (CoordinateRing R)) = ⊤ := by
  have hc : c R ∈ Submodule.span (Fixed R) ({1, zeta R} : Set (CoordinateRing R)) := by
    apply Submodule.mem_span_pair.mpr
    refine ⟨-invariantU R, -2 * invariantU R, ?_⟩
    change -(invariantU R : CoordinateRing R) * 1 +
      (-2 * (invariantU R : CoordinateRing R)) * zeta R = c R
    rw [c_eq_invariantU_zeta]
    ring
  rw [eq_top_iff, ← span_one_c_eq_top_invariant R h2]
  apply Submodule.span_le.mpr
  intro x hx
  rcases hx with rfl | rfl
  · exact Submodule.subset_span (by simp)
  · exact hc

/-- The actual multiplication map with invariant scalars on the left. -/
def fixedTensorMultiplication : Fixed R ⊗[R] Extension R →ₐ[Fixed R] CoordinateRing R :=
  Algebra.TensorProduct.lift (Algebra.ofId (Fixed R) (CoordinateRing R)) (cycMap R)
    (fun _ _ => Commute.all _ _)

@[simp] theorem fixedTensorMultiplication_tmul (s : Fixed R) (e : Extension R) :
    fixedTensorMultiplication R (s ⊗ₜ[R] e) = (s : CoordinateRing R) * cycMap R e := rfl

variable [Nontrivial R]

/-- The canonical multiplication map carries the actual scalar-extended
cyclotomic basis to the proved invariant basis 1,ζ. -/
theorem fixedTensorMultiplication_basis (i : Fin 2) :
    fixedTensorMultiplication R ((basis R).baseChange (Fixed R) i) =
      ![(1 : CoordinateRing R), zeta R] i := by
  fin_cases i <;> simp [Module.Basis.baseChange_apply, basis_zero, basis_one,
    fixedTensorMultiplication_tmul, cycMap_root]

/-- Bijectivity is proved from the two actual bases, not supplied. -/
theorem fixedTensorMultiplication_bijective (h2 : IsUnit (2 : R)) :
    Function.Bijective (fixedTensorMultiplication R) := by
  have he : (fixedTensorMultiplication R).toLinearMap ∘
      (basis R).baseChange (Fixed R) = ![(1 : CoordinateRing R), zeta R] :=
    funext (fixedTensorMultiplication_basis R)
  apply LinearMap.bijective_of_linearIndependent_of_span_eq_top
    (f := (fixedTensorMultiplication R).toLinearMap)
    (v := (basis R).baseChange (Fixed R)) ((basis R).baseChange (Fixed R)).span_eq
  · rw [he]
    exact zetaLinearIndependent R h2
  · rw [he]
    have hr : Set.range ![(1 : CoordinateRing R), zeta R] = {1, zeta R} := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [hr]
    exact span_one_zeta_eq_top R h2

/-- The existing cycMap supplies the cyclotomic scalar structure used below. -/
@[reducible] def cycAlgebra : Algebra (Extension R) (CoordinateRing R) := (cycMap R).toRingHom.toAlgebra
attribute [local instance] cycAlgebra

-- Mathlib v4.31: instance search for the scalar action is slower here.
set_option synthInstance.maxHeartbeats 400000 in
def cycScalarTower : IsScalarTower R (Extension R) (CoordinateRing R) :=
  IsScalarTower.of_algebraMap_eq' (cycMap_comp_algebraMap R).symm
attribute [local instance] cycScalarTower

/-- The same actual multiplication with the cyclotomic base on the left. -/
def cyclotomicTensorMultiplication : Extension R ⊗[R] Fixed R →ₐ[Extension R] CoordinateRing R :=
  Algebra.TensorProduct.lift (Algebra.ofId (Extension R) (CoordinateRing R)) (Fixed R).val
    (fun _ _ => Commute.all _ _)

omit [Nontrivial R] in
@[simp] theorem cyclotomicTensorMultiplication_tmul (e : Extension R) (s : Fixed R) :
    cyclotomicTensorMultiplication R (e ⊗ₜ[R] s) = cycMap R e * (s : CoordinateRing R) := rfl

omit [Nontrivial R] in
/-- Swapping tensor factors identifies the two canonical multiplication maps. -/
theorem cyclotomicTensorMultiplication_eq (x : Extension R ⊗[R] Fixed R) :
    cyclotomicTensorMultiplication R x =
      fixedTensorMultiplication R (Algebra.TensorProduct.comm R (Extension R) (Fixed R) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul e s =>
      rw [Algebra.TensorProduct.comm_tmul, cyclotomicTensorMultiplication_tmul,
        fixedTensorMultiplication_tmul]
      exact mul_comm _ _
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The actual deck cover is the cyclotomic base change of its actual fixed
algebra, compatibly with the original cycMap and invariant inclusion. -/
def invariantCyclotomicBaseChangeEquiv :
    Extension R ⊗[R] Fixed R ≃ₐ[Extension R] CoordinateRing R :=
  AlgEquiv.ofBijective (cyclotomicTensorMultiplication R) (by
    change Function.Bijective (fun x => cyclotomicTensorMultiplication R x)
    rw [show (fun x => cyclotomicTensorMultiplication R x) =
      (fun x => fixedTensorMultiplication R (Algebra.TensorProduct.comm R (Extension R) (Fixed R) x)) from
        funext (cyclotomicTensorMultiplication_eq R)]
    exact (fixedTensorMultiplication_bijective R h2).comp
      (Algebra.TensorProduct.comm R (Extension R) (Fixed R)).bijective)

@[simp] theorem invariantCyclotomicBaseChangeEquiv_tmul (e : Extension R) (s : Fixed R) :
    invariantCyclotomicBaseChangeEquiv R h2 (e ⊗ₜ[R] s) =
      cycMap R e * (s : CoordinateRing R) := rfl

end VasiuICM.StandardModularCyclotomicFixedBaseChange

#print axioms VasiuICM.StandardModularCyclotomicFixedBaseChange.c_eq_invariantU_zeta
#print axioms VasiuICM.StandardModularCyclotomicFixedBaseChange.fixedTensorMultiplication_bijective
#print axioms VasiuICM.StandardModularCyclotomicFixedBaseChange.invariantCyclotomicBaseChangeEquiv
