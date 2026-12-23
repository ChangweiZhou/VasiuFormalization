import RequestProject.Vasiu.AwayAdelicFiniteDiagonalData
import RequestProject.Vasiu.AwayIntegralMatrixLocalAssembly

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! Patch the produced local factors into the EXISTING ambient adelic
matrix group and EXISTING integral subgroup. Diagonal entries are actual
idele units, literally one outside a finite set, not yet rational degrees. -/
noncomputable section
open scoped RestrictedProduct
namespace VasiuICM
variable (p : ℕ) (hp : p.Prime)

def awayAdeleUnitOfEventuallyOne
    (x : ∀ v : RationalAwayFromPPlaces p, v.1.adicCompletion ℚ)
    (hx : ∀ v, x v ≠ 0) (h1 : ∀ᶠ v in Filter.cofinite, x v=1) :
    (RationalAwayFromPAdeleRing p hp)ˣ where
  val := ⟨x, h1.mono (fun v h => by rw [h]; exact one_mem _)⟩
  inv := ⟨fun v => (x v)⁻¹, h1.mono (fun v h => by change (x v)⁻¹ ∈ v.1.adicCompletionIntegers ℚ; rw [h,inv_one]; exact one_mem _)⟩
  val_inv := by ext v : 1; exact mul_inv_cancel₀ (hx v)
  inv_val := by ext v : 1; exact inv_mul_cancel₀ (hx v)

variable (g : GeneralLinearTwoAwayFromPMatrixGroup (q:=p) (hq:=hp))

theorem awayAdelicMatrix_integral_diagonalization :
    ∃ (L U : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp))
      (x t : (RationalAwayFromPAdeleRing p hp)ˣ),
      L.val.val * g.val * U.val.val = Matrix.diagonal ![(x : RationalAwayFromPAdeleRing p hp),
        (t : RationalAwayFromPAdeleRing p hp)*(x : RationalAwayFromPAdeleRing p hp)] ∧
      (t : RationalAwayFromPAdeleRing p hp) ∈ rationalAwayFromPIntegralSet p hp ∧
      ∀ᶠ v : RationalAwayFromPPlaces p in Filter.cofinite,
        (x : RationalAwayFromPAdeleRing p hp) v=1 ∧ (t : RationalAwayFromPAdeleRing p hp) v=1 := by
  obtain ⟨L,U,x,t,hlocal,h1⟩ := awayAdelicMatrix_exists_finiteDiagonalData p hp g
  let X := awayAdeleUnitOfEventuallyOne p hp x (fun v => (hlocal v).1)
    (h1.mono (fun v h => h.1))
  let T := awayAdeleUnitOfEventuallyOne p hp (fun v => (t v : v.1.adicCompletion ℚ))
    (fun v => by change (t v : v.1.adicCompletion ℚ) ≠ 0; exact_mod_cast (hlocal v).2.1)
    (h1.mono (fun v h => by change (t v : v.1.adicCompletion ℚ)=1; rw [h.2]; rfl))
  let LL := awayIntegralMatrixLocalAssembly p hp L
  let UU := awayIntegralMatrixLocalAssembly p hp U
  refine ⟨LL,UU,X,T,?_,⟨t,rfl⟩,?_⟩
  · have heval (v : RationalAwayFromPPlaces p) :
        (awayAdelicLocalMatrix p hp (LL.val*g*UU.val) v).val =
          Matrix.diagonal ![x v, (t v : v.1.adicCompletion ℚ)*x v] := by
      change (Matrix.GeneralLinearGroup.map _ (LL.val*g*UU.val)).val = _
      rw [map_mul,map_mul]
      change (awayAdelicLocalMatrix p hp LL.val v).val *
        (awayAdelicLocalMatrix p hp g v).val * (awayAdelicLocalMatrix p hp UU.val v).val = _
      rw [show LL=awayIntegralMatrixLocalAssembly p hp L from rfl,
        show UU=awayIntegralMatrixLocalAssembly p hp U from rfl,
        awayIntegralMatrixLocalAssembly_evaluate, awayIntegralMatrixLocalAssembly_evaluate]
      exact (hlocal v).2.2
    ext a b v : 2
    have hv := congrArg (fun M => M a b) (heval v)
    fin_cases a <;> fin_cases b <;>
      simpa [awayAdelicLocalMatrix, Matrix.GeneralLinearGroup.map, X, T,
        awayAdeleUnitOfEventuallyOne] using! hv
  · exact h1.mono (fun v h => ⟨h.1, by change (t v : v.1.adicCompletion ℚ)=1; rw [h.2]; rfl⟩)

end VasiuICM
#print axioms VasiuICM.awayAdeleUnitOfEventuallyOne
#print axioms VasiuICM.awayAdelicMatrix_integral_diagonalization
