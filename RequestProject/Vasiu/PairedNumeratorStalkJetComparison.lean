import RequestProject.Vasiu.PairedNumeratorSectionCongruence
import RequestProject.Vasiu.ProjectiveCoordinateRepresentative
import RequestProject.Vasiu.PrincipalPartsMVOffIdentityDifference

/-! Supplied chart and whole-chart lifts of the SAME original principal part
have equal paired numerator classes in the SAME stalk modulo t^n. The chart
parameter/frame are retained. The intersection need not be affine. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
    [SmoothOfRelativeDimension 1 A.hom] [IsIntegral A.carrier]

theorem pairedNumerator_stalkJet_eq
    (n : ℕ) (U W : A.carrier.affineOpens) (x : A.carrier)
    (hxU : x ∈ U.1) (hxW : x ∈ W.1)
    (τ : Γ(A.carrier,U.1)) (b : Γ(A.carrier,W.1))
    (hb : b ∈ A.one.ker.ideal W) (t : A.carrier.presheaf.stalk x)
    (hτ : A.carrier.presheaf.germ U.1 x hxU τ = t)
    (hbτ : A.carrier.presheaf.germ W.1 x hxW b = t)
    (ξ : Γ((A.one.ker^n).toModules,U.1))
    (hξ : Scheme.Modules.Hom.app (A.one.ker^n).toModulesι U.1 ξ = τ^n)
    (z : Γ(A.identityPrincipalPartsModule n,⊤))
    (aU : Γ(A.identityDivisorModule n,U.1)) (aW : Γ(A.identityDivisorModule n,W.1))
    (haU : Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U.1 aU =
      (A.identityPrincipalPartsModule n).presheaf.map (homOfLE le_top).op z)
    (haW : Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) W.1 aW =
      (A.identityPrincipalPartsModule n).presheaf.map (homOfLE le_top).op z) :
    Ideal.Quotient.mk (Ideal.span {t^n})
      (A.carrier.presheaf.germ U.1 x hxU (Scheme.Modules.localHomEval aU ξ)) =
    Ideal.Quotient.mk (Ideal.span {t^n})
      (A.carrier.presheaf.germ W.1 x hxW (A.identityDivisorNumerator n W b hb aW)) := by
  let O := U.1 ⊓ W.1
  let hxO : x ∈ O := ⟨hxU,hxW⟩
  let aUO := (A.identityDivisorModule n).presheaf.map (homOfLE (show O ≤ U.1 from inf_le_left)).op aU
  let aWO := (A.identityDivisorModule n).presheaf.map (homOfLE (show O ≤ W.1 from inf_le_right)).op aW
  let ξO := ((A.one.ker^n).toModules).presheaf.map (homOfLE (show O ≤ U.1 from inf_le_left)).op ξ
  let c := A.carrier.presheaf.map (homOfLE (show O ≤ U.1 from inf_le_left)).op τ
  have hparam : c = A.carrier.presheaf.map (homOfLE (show O ≤ W.1 from inf_le_right)).op b :=
    RationalExtension.restrictions_eq_on_inter_of_germs_eq U.1 W.1 x hxU hxW τ b (hτ.trans hbτ.symm)
  have hinc : Scheme.Modules.Hom.app (A.one.ker^n).toModulesι O ξO = c^n := by
    rw [(A.one.ker^n).toModulesι_app_restrict, hξ, map_pow]
  have hξeq : ξO = ((A.one.ker^n).toModules).presheaf.map
      (homOfLE (show O ≤ W.1 from inf_le_right)).op (A.identityIdealPowerSection n W b hb) := by
    apply (A.one.ker^n).toModulesι_app_injective_anyOpen O
    rw [hinc, (A.one.ker^n).toModulesι_app_restrict,
      A.identityIdealPowerSection_inclusion, map_pow, hparam]
  have hproj : Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) O aUO =
      Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) O aWO := by
    dsimp only [aUO,aWO]
    rw [moduleHom_app_restrict, haU, moduleRestriction_comp,
      moduleHom_app_restrict, haW, moduleRestriction_comp]
  obtain ⟨f,hf⟩ := A.pairedNumerator_sub_eq_parameter_power n O c ξO hinc aUO aWO hproj
  have hNU : A.carrier.presheaf.map (homOfLE (show O ≤ U.1 from inf_le_left)).op
      (Scheme.Modules.localHomEval aU ξ) = Scheme.Modules.localHomEval aUO ξO :=
    (Scheme.Modules.localHomEval_restrict (show O ≤ U.1 from inf_le_left) aU ξ).symm
  have hNW : A.carrier.presheaf.map (homOfLE (show O ≤ W.1 from inf_le_right)).op
      (A.identityDivisorNumerator n W b hb aW) = Scheme.Modules.localHomEval aWO ξO := by
    rw [A.identityDivisorNumerator_restrict, ← hξeq]
  rw [← hNU, ← hNW] at hf
  have hg := congrArg (fun v : Γ(A.carrier,O) => A.carrier.presheaf.germ O x hxO v) hf
  dsimp only at hg
  rw [map_sub, map_mul, map_pow,
    A.carrier.presheaf.germ_res_apply, A.carrier.presheaf.germ_res_apply] at hg
  have hc : A.carrier.presheaf.germ O x hxO c = t := by
    exact (A.carrier.presheaf.germ_res_apply (homOfLE (show O ≤ U.1 from inf_le_left)) x hxO τ).trans hτ
  rw [hc] at hg
  apply Ideal.Quotient.eq.mpr
  rw [hg]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.pairedNumerator_stalkJet_eq
