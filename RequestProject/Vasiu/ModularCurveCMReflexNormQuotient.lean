import RequestProject.Vasiu.ModularCurveCMReflexNorm
import RequestProject.Vasiu.ModularCurveCMReciprocity

/-!
# Principal-element descent of the standard CM reflex norm

In Vasiu section 2.7 the target is T(A_f) modulo the closure of T(Q).
For the actual standard CM field, specialize the proved reflex norm to A_f
and prove that diagonal field units map onto the existing principal rational
torus subgroup. Thus the norm kills principal elements in the reciprocity
quotient and induces a surjective homomorphism modulo those elements.

The source here is explicitly (K ⊗[Q] A_f)^units. Its topological
identification with the finite ideles of K, and factorization through the
full Artin kernel, are not assumed or asserted. In particular the source
quotient is by diagonal K-units, not a claimed Artin-kernel quotient.
-/

namespace VasiuICM.CMReflexNormQuotient
open CMCocharacterDescent CMRestrictionOfScalars ModularCurveCMReciprocity
open ModularCurveShimura
open scoped TensorProduct
noncomputable section

/-- The actual diagonal embedding on units, induced by k -> k tensor 1. -/
def principalTensorUnits : Kˣ →* (K ⊗[ℚ] FiniteAdeles)ˣ :=
  Units.map (Algebra.TensorProduct.includeLeft : K →ₐ[ℚ]
    K ⊗[ℚ] FiniteAdeles).toMonoidHom

def rationalUnitsTorusEquiv : Kˣ ≃* rationalTorusPoints :=
  (Units.mapEquiv (Algebra.TensorProduct.rid ℚ ℚ K).symm.toMulEquiv).trans
    (restrictionOfScalarsPointsEquiv ℚ)

/-- The proved standard CM norm at the rational finite-adele algebra. -/
def finiteNorm : (K ⊗[ℚ] FiniteAdeles)ˣ →* finiteAdelicCMTorus :=
  (finiteAdelicTorusToMatrixGL2.comp
    (restrictionOfScalarsPointsEquiv FiniteAdeles).toMonoidHom).codRestrict
      finiteAdelicCMTorus (fun w =>
        ⟨restrictionOfScalarsPointsEquiv FiniteAdeles w, Subgroup.mem_top _, rfl⟩)

theorem finiteNorm_principal (k : Kˣ) :
    finiteNorm (principalTensorUnits k) =
      rationalTorusToFiniteAdelicCMTorus (rationalUnitsTorusEquiv k) := by
  let u := Units.mapEquiv (Algebra.TensorProduct.rid ℚ ℚ K).symm.toMulEquiv k
  have hu : Units.map (Algebra.TensorProduct.map (AlgHom.id ℚ K)
      (IsScalarTower.toAlgHom ℚ ℚ FiniteAdeles)).toMonoidHom u = principalTensorUnits k := by
    apply Units.ext
    change Algebra.TensorProduct.map (AlgHom.id ℚ K)
      (IsScalarTower.toAlgHom ℚ ℚ FiniteAdeles) ((k : K) ⊗ₜ[ℚ] (1 : ℚ)) =
      (k : K) ⊗ₜ[ℚ] (1 : FiniteAdeles)
    simp
  have h := restrictionOfScalarsPointsEquiv_natural ℚ
    (IsScalarTower.toAlgHom ℚ ℚ FiniteAdeles) u
  rw [hu] at h
  apply Subtype.ext
  exact congrArg finiteAdelicTorusToMatrixGL2 h

/-- Diagonal field units have exactly the existing principal rational-torus image. -/
theorem finiteNorm_principal_image :
    Subgroup.map finiteNorm principalTensorUnits.range = principalRationalCMTorus := by
  ext x
  constructor
  · rintro ⟨w, ⟨k, rfl⟩, rfl⟩
    exact ⟨rationalUnitsTorusEquiv k, Subgroup.mem_top _, (finiteNorm_principal k).symm⟩
  · rintro ⟨q, _, rfl⟩
    obtain ⟨k, rfl⟩ := rationalUnitsTorusEquiv.surjective q
    exact ⟨principalTensorUnits k, ⟨k, rfl⟩, finiteNorm_principal k⟩

theorem finiteNorm_surjective : Function.Surjective finiteNorm := by
  intro x
  obtain ⟨t, _, ht⟩ := x.property
  refine ⟨(restrictionOfScalarsPointsEquiv FiniteAdeles).symm t, ?_⟩
  apply Subtype.ext
  change finiteAdelicTorusToMatrixGL2
    (restrictionOfScalarsPointsEquiv FiniteAdeles
      ((restrictionOfScalarsPointsEquiv FiniteAdeles).symm t)) = _
  rw [MulEquiv.apply_symm_apply]
  exact ht

def quotientNorm : (K ⊗[ℚ] FiniteAdeles)ˣ →* ReciprocityTarget :=
  (QuotientGroup.mk' reciprocityDenominator).comp finiteNorm

theorem quotientNorm_principal (k : Kˣ) : quotientNorm (principalTensorUnits k) = 1 := by
  apply (QuotientGroup.eq_one_iff _).mpr
  apply principalRationalCMTorus.le_topologicalClosure
  rw [finiteNorm_principal]
  exact ⟨rationalUnitsTorusEquiv k, Subgroup.mem_top _, rfl⟩

theorem principal_le_quotientNorm_ker : principalTensorUnits.range ≤ quotientNorm.ker := by
  rintro _ ⟨k, rfl⟩
  exact quotientNorm_principal k

local instance : CommGroup (K ⊗[ℚ] FiniteAdeles)ˣ := inferInstance
instance principalTensorUnits_normal : principalTensorUnits.range.Normal := Subgroup.normal_of_isMulCommutative _

/-- Descent modulo actual diagonal field units, with no supplied kernel hypothesis. -/
def normModuloPrincipal :
    ((K ⊗[ℚ] FiniteAdeles)ˣ ⧸ principalTensorUnits.range) →* ReciprocityTarget :=
  QuotientGroup.lift principalTensorUnits.range quotientNorm principal_le_quotientNorm_ker

theorem normModuloPrincipal_mk (w : (K ⊗[ℚ] FiniteAdeles)ˣ) :
    normModuloPrincipal (QuotientGroup.mk' principalTensorUnits.range w) = quotientNorm w := rfl

theorem normModuloPrincipal_surjective : Function.Surjective normModuloPrincipal := by
  intro y
  obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective reciprocityDenominator y
  obtain ⟨w, rfl⟩ := finiteNorm_surjective t
  exact ⟨QuotientGroup.mk' principalTensorUnits.range w, rfl⟩


end
end VasiuICM.CMReflexNormQuotient
