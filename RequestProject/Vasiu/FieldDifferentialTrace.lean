import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Trace.Basic

/-! Genuine field differential trace, constructed from the native formally
étale differential equivalence and the algebra trace. This is only a generic
field map: no sheaf regularity or finite-chart comparison is asserted. -/
noncomputable section
universe u v w
open scoped TensorProduct
namespace VasiuICM
namespace FieldDifferentialTrace
variable (K : Type u) (E : Type v) (F : Type w)
  [CommRing K] [Field E] [Field F]
  [Algebra K E] [Algebra K F] [Algebra E F] [IsScalarTower K E F]
  [Module.Finite E F] [Algebra.IsSeparable E F]

/-- Tensor the actual scalar trace with the identity differential map. -/
def tensorTrace : F ⊗[E] Ω[E⁄K] →ₗ[E] Ω[E⁄K] :=
  (TensorProduct.lid E Ω[E⁄K]).toLinearMap.comp
    (TensorProduct.map (Algebra.trace E F) (LinearMap.id : Ω[E⁄K] →ₗ[E] Ω[E⁄K]))

@[simp] theorem tensorTrace_tmul (a : F) (ω : Ω[E⁄K]) :
    tensorTrace K E F (a ⊗ₜ[E] ω) = Algebra.trace E F a • ω := by
  simp only [tensorTrace,LinearMap.comp_apply,TensorProduct.map_tmul,
    LinearMap.id_apply,LinearEquiv.coe_coe,TensorProduct.lid_tmul]

/-- The canonical generic differential trace for the supplied actual tower. -/
def traceDifferential : Ω[F⁄K] →ₗ[E] Ω[E⁄K] := by
  letI : Algebra.FormallyEtale E F := Algebra.FormallyEtale.of_isSeparable E F
  exact (tensorTrace K E F).comp
    ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K E F).symm.toLinearMap.restrictScalars E)

/-- Projection formula for every original target differential. -/
theorem traceDifferential_smul_map (a : F) (ω : Ω[E⁄K]) :
    traceDifferential K E F (a • KaehlerDifferential.map K K E F ω) =
      Algebra.trace E F a • ω := by
  letI : Algebra.FormallyEtale E F := Algebra.FormallyEtale.of_isSeparable E F
  have he : (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K E F).symm
      (a • KaehlerDifferential.map K K E F ω) = a ⊗ₜ[E] ω := by
    apply (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K E F).symm_apply_eq.mpr
    rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul]
  change tensorTrace K E F
    ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K E F).symm
      (a • KaehlerDifferential.map K K E F ω)) = _
  rw [he,tensorTrace_tmul]

/-- Literal differential of the same target element, not an assumed
comparison with an independently defined residue or matrix trace. -/
theorem traceDifferential_smul_D_algebraMap (a : F) (b : E) :
    traceDifferential K E F (a • KaehlerDifferential.D K F (algebraMap E F b)) =
      Algebra.trace E F a • KaehlerDifferential.D K E b := by
  simpa only [KaehlerDifferential.map_D] using!
    traceDifferential_smul_map K E F a (KaehlerDifferential.D K E b)

/-- Original E-linearity, equivalently the scalar projection formula. -/
theorem traceDifferential_smul (c : E) (ω : Ω[F⁄K]) :
    traceDifferential K E F (c • ω) = c • traceDifferential K E F ω :=
  map_smul (traceDifferential K E F) c ω

end FieldDifferentialTrace
end VasiuICM
#print axioms VasiuICM.FieldDifferentialTrace.traceDifferential_smul_D_algebraMap
#print axioms VasiuICM.FieldDifferentialTrace.traceDifferential_smul_map
