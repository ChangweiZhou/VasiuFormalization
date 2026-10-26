import RequestProject.Vasiu.CoinducedHomModule
import Mathlib.RingTheory.Trace.Defs

/-! The actual algebra trace as a sum in the coinduced dual. This identity
holds for finite free algebras without separability or any generic field. -/
noncomputable section
universe v
namespace VasiuICM
variable {P B : Type*} [CommRing P] [CommRing B] [Algebra P B]
  {ι : Type v} [Fintype ι] [DecidableEq ι]

theorem coinduced_trace_eq_sum (b : Module.Basis ι P B) :
    CoHom.of (Algebra.trace P B) = ∑ i, b i • CoHom.of (b.coord i) := by
  apply CoHom.ext
  intro a
  change Algebra.trace P B a = (∑ i, b i • CoHom.of (b.coord i)) a
  let ev : CoHom P B P →+ P :=
    { toFun := fun φ => φ a
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hsum := map_sum ev (fun i => b i • CoHom.of (b.coord i)) Finset.univ
  change (∑ i, b i • CoHom.of (b.coord i)) a =
    ∑ i, (b i • CoHom.of (b.coord i)) a at hsum
  rw [Algebra.trace_eq_matrix_trace b,hsum]
  change (∑ i, Algebra.leftMulMatrix b a i i) = ∑ i, (b.coord i) (b i*a)
  apply Finset.sum_congr rfl
  intro i hi
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  change b.repr (a*b i) i = b.repr (b i*a) i
  rw [mul_comm a (b i)]

theorem coinduced_linearMap_trace (b : Module.Basis ι P B)
    (F : CoHom P B P →ₗ[B] B) :
    F (CoHom.of (Algebra.trace P B)) = ∑ i, b i * F (CoHom.of (b.coord i)) := by
  rw [coinduced_trace_eq_sum b, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact F.map_smul (b i) (CoHom.of (b.coord i))

end VasiuICM
#print axioms VasiuICM.coinduced_trace_eq_sum
#print axioms VasiuICM.coinduced_linearMap_trace

