import RequestProject.Vasiu.MatrixDifferentialTraceKernel
import Mathlib.RingTheory.Kaehler.Basic

/-! Entrywise naturality of the module-valued trace contraction.
These are literal finite-sum identities, not regularity/comparison premises. -/
noncomputable section
universe v
namespace VasiuICM.MatrixDifferentialTrace
open scoped BigOperators
variable {ι : Type v} [Fintype ι] [DecidableEq ι]

theorem tracePair_map
    {P Q M N : Type*} [CommRing P] [CommRing Q]
    [AddCommGroup M] [Module P M] [AddCommGroup N] [Module Q N]
    (σ : P →+* Q) (f : M →ₛₗ[σ] N)
    (A : Matrix ι ι P) (Z : Matrix ι ι M) :
    f (tracePair A Z) = tracePair (A.map σ) (Z.map f) := by
  simp only [tracePair, map_sum, LinearMap.map_smulₛₗ, Matrix.map_apply]

theorem tracePair_map_restrictScalars
    {P Q M N : Type*} [CommRing P] [CommRing Q] [Algebra P Q]
    [AddCommGroup M] [Module P M] [AddCommGroup N] [Module Q N]
    [Module P N] [IsScalarTower P Q N]
    (f : M →ₗ[P] N) (A : Matrix ι ι P) (Z : Matrix ι ι M) :
    f (tracePair A Z) =
      tracePair (A.map (algebraMap P Q)) (Z.map f) := by
  simp only [tracePair, map_sum, map_smul, Matrix.map_apply, algebraMap_smul]

theorem kaehlerMap_tracePair_entryDerivative
    (K P E : Type*) [CommRing K] [CommRing P] [CommRing E]
    [Algebra K P] [Algebra P E] [Algebra K E] [IsScalarTower K P E]
    (A B : Matrix ι ι P) :
    KaehlerDifferential.map K K P E
        (tracePair A (entryDerivative (KaehlerDifferential.D K P) B)) =
      tracePair (A.map (algebraMap P E))
        (entryDerivative (KaehlerDifferential.D K E)
          (B.map (algebraMap P E))) := by
  rw [tracePair_map_restrictScalars (Q := E)]
  congr 1
  ext i j
  simp only [Matrix.map_apply, entryDerivative, KaehlerDifferential.map_D]

end VasiuICM.MatrixDifferentialTrace


#print axioms VasiuICM.MatrixDifferentialTrace.kaehlerMap_tracePair_entryDerivative
