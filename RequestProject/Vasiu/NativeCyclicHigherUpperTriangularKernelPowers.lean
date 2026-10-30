import RequestProject.Vasiu.DrinfeldScaledUpperTriangularGeneratorPowers
import RequestProject.Vasiu.NativeCyclicHigherMarkedKernel
import RequestProject.Vasiu.NativeSectionTripleMultiple
import RequestProject.Vasiu.IntrinsicDrinfeldBasisMatrix

/-! Kernel containment is produced for actual higher-marked cyclic
quotients, from the original full basis and the lower-triangular-zero
residue. No cyclic generator equality or torsion premise is supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (hu : IsUnit ((d*(3*N) : ℕ) : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*(3*N)) (𝟙 _) P Q)
variable (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod (d*(3*N))))
local instance higherUpperTriangularNativeSourceSeparated :
    IsSeparated (projectiveCommGroupScheme W).hom := by
  letI : IsProper (structureMorphism W) := structureMorphism_isProper W
  change IsSeparated (structureMorphism W)
  infer_instance

local notation "G" => projectiveCommGroupScheme W
local notation "Ar" => Matrix.GeneralLinearGroup.map
  (ZMod.castHom (dvd_mul_right d (3*N)) (ZMod d)) A

include hd hu hb in
theorem nativeCyclicHigher_upperTriangular_kernel_powers
    (hA : (Units.val (Ar)) 1 0 = 0) :
    schemeHomOverToOverHom (nativeCyclicHigherKernelFirst W N P) =
      (schemeHomOverToOverHom (nativeCyclicHigherKernelFirst W N
        ((projectiveCommGroupScheme W).matrixFirstSection (𝟙 _) P Q A.val))) ^
          ((Ar).inv 0 0).val ∧
    schemeHomOverToOverHom (nativeCyclicHigherKernelFirst W N
        ((projectiveCommGroupScheme W).matrixFirstSection (𝟙 _) P Q A.val)) =
      (schemeHomOverToOverHom (nativeCyclicHigherKernelFirst W N P)) ^
        ((Units.val (Ar)) 0 0).val := by
  have ht := (nativeCyclicHigherKernel_basis W d N hd hu P Q hb).generators_pow_eq_one
    G (𝟙 _) hd
  simp only [nativeCyclicHigherKernelFirst, nativeCyclicHigherKernelSecond,
    CommGroupSchemeOver.native_nsmul_three_nsmul] at ht
  have h := (projectiveCommGroupScheme W).scaled_upperTriangular_matrix_generator_powers
    (𝟙 _) (dvd_mul_right d (3*N)) P Q (3*N) ht.1 ht.2 A hd hA
  simpa only [nativeCyclicHigherKernelFirst,
    CommGroupSchemeOver.native_nsmul_three_nsmul] using h

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigher_upperTriangular_kernel_powers
