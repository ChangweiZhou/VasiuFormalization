import RequestProject.Vasiu.PairedNumeratorStalkJetComparison
import RequestProject.Vasiu.OriginalGlobalStalkDifferentialIndependent
import RequestProject.Vasiu.WeightedJetTaylorDifferential

/-! Weighted residue comparison for the supplied paired numerator and whole
numerator of SAME principal parts. SAME σ, t and global ω are retained; only
the proved quotient equality and actual differential independence are used. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
variable {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    [SmoothOfRelativeDimension 1 A.hom] [IsIntegral A.carrier]

theorem pairedNumerator_weightedResidue_eq
    (n : ℕ) (hn : 0 < n) (U W : A.carrier.affineOpens) (x : A.carrier)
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
      (A.identityPrincipalPartsModule n).presheaf.map (homOfLE le_top).op z)
    (ω : Γ(A.hom.kaehler,⊤)) :
    letI : Algebra K (A.carrier.presheaf.stalk x) :=
      (Spec.preimage (A.carrier.fromSpecStalk x ≫ A.hom)).hom.toAlgebra
    ∀ (σ : A.carrier.presheaf.stalk x →ₐ[K] K)
      (ht : t ∈ nonZeroDivisors (A.carrier.presheaf.stalk x))
      (hI : RingHom.ker σ.toRingHom = Ideal.span {t}),
    letI : Algebra (A.carrier.presheaf.stalk x) (PowerSeries K) :=
      (principalAugmentationTaylor σ ht hI).toRingHom.toAlgebra
    principalAugmentationWeightedJetResidue σ ht hI (n-1)
      (principalAugmentationTaylorDifferential σ ht hI
        (originalGlobalStalkDifferential A.hom ω U.1 U.2 x hxU))
      (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom)^(n-1+1))
        (A.carrier.presheaf.germ U.1 x hxU (Scheme.Modules.localHomEval aU ξ))) =
    principalAugmentationWeightedJetResidue σ ht hI (n-1)
      (principalAugmentationTaylorDifferential σ ht hI
        (originalGlobalStalkDifferential A.hom ω W.1 W.2 x hxW))
      (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom)^(n-1+1))
        (A.carrier.presheaf.germ W.1 x hxW (A.identityDivisorNumerator n W b hb aW))) := by
  letI : Algebra K (A.carrier.presheaf.stalk x) :=
    (Spec.preimage (A.carrier.fromSpecStalk x ≫ A.hom)).hom.toAlgebra
  intro σ ht hI
  letI : Algebra (A.carrier.presheaf.stalk x) (PowerSeries K) :=
    (principalAugmentationTaylor σ ht hI).toRingHom.toAlgebra
  have hn' : n-1+1 = n := by omega
  have hpower : (RingHom.ker σ.toRingHom)^(n-1+1) = Ideal.span {t^n} := by
    rw [hn',hI,Ideal.span_singleton_pow]
  have hq0 := A.pairedNumerator_stalkJet_eq n U W x hxU hxW τ b hb t hτ hbτ ξ hξ z aU aW haU haW
  have hq : Ideal.Quotient.mk ((RingHom.ker σ.toRingHom)^(n-1+1))
      (A.carrier.presheaf.germ U.1 x hxU (Scheme.Modules.localHomEval aU ξ)) =
    Ideal.Quotient.mk ((RingHom.ker σ.toRingHom)^(n-1+1))
      (A.carrier.presheaf.germ W.1 x hxW (A.identityDivisorNumerator n W b hb aW)) := by
    apply Ideal.Quotient.eq.mpr
    rw [hpower]
    exact Ideal.Quotient.eq.mp hq0
  have hω := originalGlobalStalkDifferential_independent A.hom ω U.1 W.1 U.2 W.2 x hxU hxW
  rw [hω,hq]

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.pairedNumerator_weightedResidue_eq
