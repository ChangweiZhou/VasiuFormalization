import RequestProject.Vasiu.MatrixDifferentialTrace
import RequestProject.Vasiu.FieldDifferentialTrace

/-! The actual finite-free matrix trace agrees with the constructed field
trace over a finite separable field extension. Agreement is proved on a
spanning family from the native formally-etale differential equivalence;
no trace-comparison or regularity premise is supplied. -/
noncomputable section
universe u v w z
open scoped TensorProduct BigOperators
namespace VasiuICM.MatrixDifferentialTrace

section Scalar
variable (K : Type u) {P : Type v} {B : Type w}
  [CommRing K] [CommRing P] [CommRing B]
  [Algebra K P] [Algebra P B] [Algebra K B] [IsScalarTower K P B]
  {ι : Type z} [Fintype ι] [DecidableEq ι]

/-- Scalar compatibility is derived from the literal left multiplication
matrix, whose scalar entries are diagonal. -/
theorem differentialTrace_smul_D_algebraMap (e : Module.Basis ι P B) (a : B) (b : P) :
    differentialTrace K e (a • KaehlerDifferential.D K B (algebraMap P B b)) =
      Algebra.trace P B a • KaehlerDifferential.D K P b := by
  rw [differentialTrace_smul_D,(Algebra.leftMulMatrix e).commutes,
    Algebra.trace_eq_matrix_trace e]
  simp [tracePair,entryDerivative,Matrix.algebraMap_matrix_apply,Matrix.trace,Finset.sum_smul,apply_ite]
end Scalar

section Field
variable (K : Type u) (E : Type v) (F : Type w)
  [CommRing K] [Field E] [Field F]
  [Algebra K E] [Algebra K F] [Algebra E F] [IsScalarTower K E F]
  [Module.Finite E F] [Algebra.IsSeparable E F]
  {ι : Type z} [Fintype ι] [DecidableEq ι]

/-- No basis normalization is imposed: every actual field basis yields the
SAME canonical field differential trace. -/
theorem differentialTrace_eq_fieldTrace (e : Module.Basis ι E F) :
    differentialTrace K e = FieldDifferentialTrace.traceDifferential K E F := by
  letI : Algebra.FormallyEtale E F := Algebra.FormallyEtale.of_isSeparable E F
  have hω (ω : Ω[E⁄K]) : ∀ a : F,
      differentialTrace K e (a • KaehlerDifferential.map K K E F ω) =
        FieldDifferentialTrace.traceDifferential K E F
          (a • KaehlerDifferential.map K K E F ω) := by
    have hm : ω ∈ Submodule.span E (Set.range (KaehlerDifferential.D K E)) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    induction hm using Submodule.span_induction with
    | mem ω h =>
        obtain ⟨b,rfl⟩ := h
        intro a
        rw [KaehlerDifferential.map_D,differentialTrace_smul_D_algebraMap,
          FieldDifferentialTrace.traceDifferential_smul_D_algebraMap]
    | zero => intro a; simp only [map_zero,smul_zero]
    | add ω η hω hη ihω ihη =>
        intro a
        simp only [map_add,smul_add,ihω a,ihη a]
    | smul c ω hω ih =>
        intro a
        rw [map_smul (KaehlerDifferential.map K K E F) c ω]
        rw [smul_comm a c, map_smul (differentialTrace K e) c,
          map_smul (FieldDifferentialTrace.traceDifferential K E F) c, ih a]
  apply LinearMap.ext
  intro ω
  obtain ⟨q,rfl⟩ := (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K E F).surjective ω
  induction q using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add q r hq hr => simp only [map_add,hq,hr]
  | tmul a η =>
      rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
        KaehlerDifferential.mapBaseChange_tmul]
      exact hω η a

end Field
end VasiuICM.MatrixDifferentialTrace
#print axioms VasiuICM.MatrixDifferentialTrace.differentialTrace_smul_D_algebraMap
#print axioms VasiuICM.MatrixDifferentialTrace.differentialTrace_eq_fieldTrace
