import RequestProject.Vasiu.IdentityDivisorBidual
import RequestProject.Vasiu.ModuleLocalHomPostcompose
import RequestProject.Vasiu.AbelianCurveNegativeDifferentialTwist

/-! # The literal differential dual of the original positive identity divisor

The actual internal-Hom sheaf Hom(O(n[e]), Omega) is identified with the
already constructed original ideal-power tensor differential sheaf. Its
sections and all global module morphisms therefore vanish for positive n.
This establishes the input on the Hom side of algebraic Serre duality;
no duality theorem or conclusion about H1 is assumed or asserted.
-/

noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {K : Type u} [Field K]
  (A : AbelianSchemeCore (Spec (CommRingCat.of K)))
  [SmoothOfRelativeDimension 1 A.hom]

/-- The actual Hom(O(n[e]), Omega) sheaf is the original negative tensor twist. -/
def identityDivisorDifferentialDualIso (n : ℕ) :
    Scheme.Modules.localHom (A.identityDivisorModule n) A.hom.kaehler ≅
      A.negativeDifferentialTwist n :=
  (Scheme.Modules.localHomCovariant (A.identityDivisorModule n)).mapIso
      (Scheme.Modules.unitIsoOfGlobalFrame
        A.exists_global_differential_frame.choose
        A.exists_global_differential_frame.choose_spec).symm ≪≫
    A.identityDivisorDualIsoNegative n ≪≫
    (Scheme.Modules.tensorGlobalFrameIso (A.one.ker ^ n).toModules A.hom.kaehler
      A.exists_global_differential_frame.choose
      A.exists_global_differential_frame.choose_spec).symm

/-- Every actual global section on the differential-dual side is zero. -/
theorem identityDivisor_differential_dual_globalSection_eq_zero
    (n : ℕ) (hn : n ≠ 0)
    (s : Γ(Scheme.Modules.localHom (A.identityDivisorModule n) A.hom.kaehler, ⊤)) :
    s = 0 := by
  let E := ((SheafOfModules.evaluation A.carrier.ringCatSheaf (op ⊤)).mapIso
    (A.identityDivisorDifferentialDualIso n)).toLinearEquiv
  apply E.injective
  rw [LinearEquiv.map_zero]
  exact A.negative_differential_twist_globalSection_eq_zero n hn _

/-- The original geometric Hom group in the Serre-duality statement vanishes. -/
theorem identityDivisor_hom_differential_eq_zero
    (n : ℕ) (hn : n ≠ 0) (φ : A.identityDivisorModule n ⟶ A.hom.kaehler) :
    φ = 0 := by
  have h := A.identityDivisor_differential_dual_globalSection_eq_zero n hn
    (Scheme.Modules.localHomSectionOfHom φ ⊤)
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro s
  have hv := congrArg
    (fun f : Γ(Scheme.Modules.localHom (A.identityDivisorModule n) A.hom.kaehler, ⊤) =>
      (show Scheme.Modules.LocalLinearHom (A.identityDivisorModule n) A.hom.kaehler ⊤
        from f).app (Over.mk (homOfLE (show U ≤ ⊤ from le_top))) s) h
  exact hv

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityDivisorDifferentialDualIso
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_differential_dual_globalSection_eq_zero
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_hom_differential_eq_zero
