import RequestProject.Vasiu.NativeCyclicComplementaryQuotientData
import RequestProject.Vasiu.NativeCyclicComplementaryKernelOverHom
import RequestProject.Vasiu.NativeCyclicHigherMarkedDual

/-! Transport the ACTUAL first dual to the classifier-native second source.
Its second cyclic kernel generator is killed, by the produced alignment and
the original full-d torsion equation, not by dual étaleness or cardinality. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
open OriginalMarkedFamily
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (hu : IsUnit ((d*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*(3*(d*N))) (𝟙 _) A B)

def cyclicComplementaryNativeDualHom :
    (projectiveCommGroupScheme (cyclicComplementaryNativeCurve R0 W d N hd hu A B hb)).overObj ⟶
      (projectiveCommGroupScheme W).overObj :=
  (classifierNativeGroupIso R0 (cyclicComplementaryMarkedSource W d N hd hu A B hb)).inv.hom.hom ≫
    nativeCyclicHigherMarkedDualHom W d (d*N) hd hu A B hb

instance cyclicComplementaryNativeDualHom_isMonHom :
    IsMonHom (cyclicComplementaryNativeDualHom R0 W d N hd hu A B hb) := by
  unfold cyclicComplementaryNativeDualHom
  infer_instance

theorem cyclicComplementaryNativeDual_first_killed :
    schemeHomOverToOverHom
      (nativeCyclicHigherKernelFirst (cyclicComplementaryNativeCurve R0 W d N hd hu A B hb) N
        (cyclicComplementaryNativeFirst R0 W d N hd hu A B hb)) ≫
      cyclicComplementaryNativeDualHom R0 W d N hd hu A B hb = 1 := by
  let G := projectiveCommGroupScheme W
  let M1 := cyclicComplementaryMarkedSource W d N hd hu A B hb
  let e := (Grp.forget _).mapIso (classifierNativeGroupIso R0 M1)
  let f1 := nativeCyclicHigherMarkedHom W d (d*N) hd hu A B hb
  let psi := nativeCyclicHigherMarkedDualHom W d (d*N) hd hu A B hb
  let Q0 := nativeCyclicHigherKernelSecond W (d*N) B
  have he : schemeHomOverToOverHom
      (nativeCyclicHigherKernelFirst (cyclicComplementaryNativeCurve R0 W d N hd hu A B hb) N
        (cyclicComplementaryNativeFirst R0 W d N hd hu A B hb)) =
      (schemeHomOverToOverHom Q0 ≫ f1) ≫ e.hom := by
    exact cyclicComplementaryNativeFirst_kernel_overHom R0 W d N hd hu A B hb
  letI : IsProper G.hom := structureMorphism_isProper W
  letI : IsSeparated G.hom := inferInstance
  have hpow : (schemeHomOverToOverHom Q0)^d=1 :=
    ((nativeCyclicHigherKernel_basis W d (d*N) hd hu A B hb).generators_pow_eq_one G (𝟙 _) hd).2
  have hcomp : f1 ≫ psi = G.mulByNOver d :=
    nativeCyclicHigherMarkedHom_dual W d (d*N) hd hu A B hb
  -- Lean v4.34: `change` here times out; rewrite with the definition instead.
  rw [show cyclicComplementaryNativeDualHom R0 W d N hd hu A B hb = e.inv ≫ psi from rfl]
  rw [he,Category.assoc,Iso.hom_inv_id_assoc,Category.assoc,hcomp]
  change schemeHomOverToOverHom Q0 ≫ ((𝟙 G.overObj)^d) = 1
  rw [MonObj.comp_pow,Category.comp_id]
  exact hpow

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicComplementaryNativeDual_first_killed
