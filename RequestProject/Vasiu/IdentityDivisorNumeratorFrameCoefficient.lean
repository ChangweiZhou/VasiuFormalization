import RequestProject.Vasiu.IdentityDivisorNumerator
import RequestProject.Vasiu.IdentityDivisorOffIdentityFrame

/-! Away from the actual identity, the original divisor numerator is divisible
by the SAME b^n. The SAME coefficient and actual divisor-section identity are both retained from the canonical unit frame. -/
noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

theorem identityDivisorNumerator_frame_coefficient
    (n : ℕ) (W : A.carrier.affineOpens)
    (b : Γ(A.carrier,W.1)) (hb : b ∈ A.one.ker.ideal W)
    (a : Γ(A.identityDivisorModule n,W.1))
    {V : A.carrier.Opens} (hVW : V ≤ W.1)
    (hV : ∀ p ∈ V, p ∉ Set.range A.one.base) :
    ∃ f : Γ(A.carrier,V),
      (A.identityDivisorModule n).presheaf.map (homOfLE hVW).op a =
        f • Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) V (1 : Γ(A.carrier,V)) ∧
      A.carrier.presheaf.map (homOfLE hVW).op
        (A.identityDivisorNumerator n W b hb a) =
          f * (A.carrier.presheaf.map (homOfLE hVW).op b) ^ n := by
  let η : Γ(A.identityDivisorModule n,V) :=
    Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) V (1 : Γ(A.carrier,V))
  have hη := A.identityDivisor_unit_section_frame_off_identity n V hV
  obtain ⟨f, hf⟩ := (hη.bijective (le_refl V) (le_refl V)).surjective
    ((A.identityDivisorModule n).presheaf.map (homOfLE hVW).op a)
  have hid : (homOfLE (le_refl V) : V ⟶ V) = 𝟙 V := Subsingleton.elim _ _
  have hres : (A.identityDivisorModule n).presheaf.map
      (homOfLE (le_refl V)).op η = η := by
    rw [hid]
    exact ConcreteCategory.congr_hom
      ((A.identityDivisorModule n).presheaf.map_id (op V)) η
  change f • ((A.identityDivisorModule n).presheaf.map
    (homOfLE (le_refl V)).op η) = _ at hf
  rw [hres] at hf
  refine ⟨f, hf.symm, ?_⟩
  rw [A.identityDivisorNumerator_restrict, ← hf,
    Scheme.Modules.localHomEval_smul]
  change f * (show Γ(A.carrier,V) from Scheme.Modules.localHomEval
    (Scheme.Modules.Hom.app
      (Scheme.Modules.unitToLocalHom (A.one.ker ^ n).toModulesι)
      V (1 : Γ(A.carrier,V)))
    (((A.one.ker ^ n).toModules).presheaf.map (homOfLE hVW).op
      (A.identityIdealPowerSection n W b hb))) = _
  rw [Scheme.Modules.unitToLocalHom_app_one_eval,
    (A.one.ker ^ n).toModulesι_app_restrict,
    A.identityIdealPowerSection_inclusion, map_pow]

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorNumerator_frame_coefficient
