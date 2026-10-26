import RequestProject.Vasiu.IdentityDivisorCanonicalSection
import RequestProject.Vasiu.IdealSheafModuleSections

/-! Literal numerator sections from the actual nth identity ideal.
The supplied b need only belong to the identity ideal; it need not generate it. -/
noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

theorem localHomEval_restrict
    {X : Scheme.{u}} {M N : X.Modules} {U V : X.Opens}
    (hVU : V ≤ U) (a : Γ(localHom M N, U)) (ξ : Γ(M,U)) :
    localHomEval ((localHom M N).presheaf.map (homOfLE hVU).op a)
        (M.presheaf.map (homOfLE hVU).op ξ) =
      N.presheaf.map (homOfLE hVU).op (localHomEval a ξ) := by
  let f : LocalLinearHom M N U := a
  let i : (Over.map (homOfLE hVU)).obj (Over.mk (𝟙 V)) ⟶
      Over.mk (𝟙 U) := Over.homMk (homOfLE hVU) (by simp)
  exact f.app_naturality i ξ

end AlgebraicGeometry.Scheme.Modules

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

def identityIdealPowerSection (n : ℕ) (W : A.carrier.affineOpens)
    (b : Γ(A.carrier,W.1)) (hb : b ∈ A.one.ker.ideal W) :
    Γ((A.one.ker ^ n).toModules,W.1) :=
  ((A.one.ker ^ n).toModulesSectionsEquiv W).symm
    ⟨b ^ n, by
      change b ^ n ∈ (A.one.ker.ideal W) ^ n
      exact Ideal.pow_mem_pow hb n⟩

theorem identityIdealPowerSection_inclusion
    (n : ℕ) (W : A.carrier.affineOpens)
    (b : Γ(A.carrier,W.1)) (hb : b ∈ A.one.ker.ideal W) :
    Scheme.Modules.Hom.app (A.one.ker ^ n).toModulesι W.1
      (A.identityIdealPowerSection n W b hb) = b ^ n := by
  rw [← (A.one.ker ^ n).toModulesSectionsEquiv_coe]
  simp only [identityIdealPowerSection, LinearEquiv.apply_symm_apply]

def identityDivisorNumerator
    (n : ℕ) (W : A.carrier.affineOpens)
    (b : Γ(A.carrier,W.1)) (hb : b ∈ A.one.ker.ideal W)
    (a : Γ(A.identityDivisorModule n,W.1)) : Γ(A.carrier,W.1) :=
  Scheme.Modules.localHomEval a (A.identityIdealPowerSection n W b hb)

theorem identityDivisorNumerator_restrict
    (n : ℕ) (W : A.carrier.affineOpens)
    (b : Γ(A.carrier,W.1)) (hb : b ∈ A.one.ker.ideal W)
    (a : Γ(A.identityDivisorModule n,W.1))
    {V : A.carrier.Opens} (hVW : V ≤ W.1) :
    A.carrier.presheaf.map (homOfLE hVW).op
        (A.identityDivisorNumerator n W b hb a) =
      Scheme.Modules.localHomEval
        ((A.identityDivisorModule n).presheaf.map (homOfLE hVW).op a)
        (((A.one.ker ^ n).toModules).presheaf.map (homOfLE hVW).op
          (A.identityIdealPowerSection n W b hb)) :=
  (Scheme.Modules.localHomEval_restrict hVW a
    (A.identityIdealPowerSection n W b hb)).symm

theorem identityDivisorNumerator_of_unit
    (n : ℕ) (W : A.carrier.affineOpens)
    (b : Γ(A.carrier,W.1)) (hb : b ∈ A.one.ker.ideal W)
    (f : Γ(A.carrier,W.1)) :
    A.identityDivisorNumerator n W b hb
      (f • Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) W.1
        (1 : Γ(A.carrier,W.1))) = f * b ^ n := by
  unfold identityDivisorNumerator
  rw [Scheme.Modules.localHomEval_smul]
  change f * (show Γ(A.carrier,W.1) from Scheme.Modules.localHomEval
    (Scheme.Modules.Hom.app (Scheme.Modules.unitToLocalHom (A.one.ker ^ n).toModulesι)
      W.1 (1 : Γ(A.carrier,W.1))) (A.identityIdealPowerSection n W b hb)) = _
  rw [Scheme.Modules.unitToLocalHom_app_one_eval, A.identityIdealPowerSection_inclusion]

end VasiuICM.AbelianSchemeCore

#print axioms AlgebraicGeometry.Scheme.Modules.localHomEval_restrict
#print axioms VasiuICM.AbelianSchemeCore.identityIdealPowerSection_inclusion
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorNumerator_restrict
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorNumerator_of_unit
