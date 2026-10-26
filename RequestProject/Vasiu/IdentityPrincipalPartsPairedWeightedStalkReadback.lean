import RequestProject.Vasiu.IdentityPrincipalPartsPairedPushforward
import RequestProject.Vasiu.IdentityChartRetainedStalkAugmentation
import RequestProject.Vasiu.OriginalBaseOpenDifferentialPresentation
import RequestProject.Vasiu.PrincipalAugmentationWeightedResidueHeterogeneous

/-! Original paired principal-parts weighted readback normalized through the
actual Γ(V)→K map, retaining the supplied chart parameter, stalk augmentation,
and global differential. The original differential presentation is selected
once before all orders. No whole finite-chart quotient or map to P1 is used. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore

theorem identityPrincipalParts_paired_weighted_stalk_readback
    {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    (s : Spec (.of K)) (U : A.carrier.affineOpens)
    (V : (Spec (.of K)).affineOpens)
    (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1)
    (hs : s ∈ V.1) (hx : A.one s ∈ U.1)
    (τ : Γ(A.carrier,U.1)) (hτ : τ ∈ nonZeroDivisors Γ(A.carrier,U.1))
    (hIdeal : A.one.ker.ideal U = Ideal.span {τ})
    (ht : A.carrier.presheaf.germ U.1 (A.one s) hx τ ∈
      nonZeroDivisors (A.carrier.presheaf.stalk (A.one s)))
    (hmax : IsLocalRing.maximalIdeal (A.carrier.presheaf.stalk (A.one s)) =
      Ideal.span {A.carrier.presheaf.germ U.1 (A.one s) hx τ}) :
  let hV := fieldBaseOpen_eq_top_of_mem K V.1 s hs
  let β := fieldBaseOpenCoefficientEquiv K V.1 hV
  letI : Algebra Γ(Spec (.of K),V.1) K := β.toRingHom.toAlgebra
  letI := A.hom.sectionsAlgebra U.1
  letI := IdentityChart.coefficientAlgebra A.hom U V hUV
  letI : IsScalarTower Γ(Spec (.of K),V.1) K Γ(A.carrier,U.1) :=
    IsScalarTower.of_algebraMap_eq
      (fun b => (fieldBaseOpenCoefficientEquiv_scalar K A.hom U.1 V.1 hV hUV b).symm)
  letI := A.carrier.presheaf.algebra_section_stalk ⟨A.one s,hx⟩
  letI : Algebra K (A.carrier.presheaf.stalk (A.one s)) :=
    (Spec.preimage (A.carrier.fromSpecStalk (A.one s) ≫ A.hom)).hom.toAlgebra
  letI := originalSection_stalk_tower A.hom U.1 U.2 (A.one s) hx
  letI : Algebra Γ(Spec (.of K),V.1) (A.carrier.presheaf.stalk (A.one s)) :=
    ((A.carrier.presheaf.germ U.1 (A.one s) hx).hom.comp
      (A.hom.appLE V.1 U.1 hUV).hom).toAlgebra
  letI : IsScalarTower Γ(Spec (.of K),V.1) Γ(A.carrier,U.1)
      (A.carrier.presheaf.stalk (A.one s)) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower Γ(Spec (.of K),V.1) K (A.carrier.presheaf.stalk (A.one s)) :=
    IsScalarTower.of_algebraMap_eq (fun b => by
      change A.carrier.presheaf.germ U.1 (A.one s) hx
        ((A.hom.appLE V.1 U.1 hUV).hom b) =
          algebraMap K (A.carrier.presheaf.stalk (A.one s)) (β b)
      rw [← fieldBaseOpenCoefficientEquiv_scalar K A.hom U.1 V.1 hV hUV]
      exact (IsScalarTower.algebraMap_apply K Γ(A.carrier,U.1)
        (A.carrier.presheaf.stalk (A.one s)) _).symm)
  ∀ (σK : A.carrier.presheaf.stalk (A.one s) →ₐ[K] K)
    (hσK : RingHom.ker σK.toRingHom =
      IsLocalRing.maximalIdeal (A.carrier.presheaf.stalk (A.one s))),
    let hJ := hσK.trans hmax
    let σV := IdentityChart.augmentation A.hom A.one
      A.toCommGroupSchemeOver.one_hom U V hUV hpre
    ∀ ω : Γ(A.hom.kaehler,⊤),
      ∃ hker : RingHom.ker σV.toRingHom = Ideal.span {τ},
        letI : Algebra Γ(A.carrier,U.1) (PowerSeries Γ(Spec (.of K),V.1)) :=
          (principalAugmentationTaylor σV hτ hker).toRingHom.toAlgebra
        letI : Algebra (A.carrier.presheaf.stalk (A.one s)) (PowerSeries K) :=
          (principalAugmentationTaylor σK ht hJ).toRingHom.toAlgebra
        ∃ w : Ω[Γ(A.carrier,U.1)⁄Γ(Spec (.of K),V.1)],
          KaehlerDifferential.map Γ(Spec (.of K),V.1) K Γ(A.carrier,U.1)
            (A.carrier.presheaf.stalk (A.one s)) w =
              originalGlobalStalkDifferential A.hom ω U.1 U.2 (A.one s) hx ∧
          PowerSeries.map β.toRingHom
            (principalAugmentationTaylorDifferential σV hτ hker w) =
              principalAugmentationTaylorDifferential σK ht hJ
                (originalGlobalStalkDifferential A.hom ω U.1 U.2 (A.one s) hx) ∧
          ∀ n : ℕ, ∃ ξ : Γ((A.one.ker^(n+1)).toModules,U.1),
            Scheme.Modules.IsFrameOn ξ U.1 ∧
            Scheme.Modules.Hom.app (A.one.ker^(n+1)).toModulesι U.1 ξ = τ^(n+1) ∧
            ∃ E : Γ((Scheme.Modules.pushforward A.hom).obj
                (A.identityPrincipalPartsModule (n+1)),V.1) ≃ₗ[Γ(Spec (.of K),V.1)]
                (Γ(A.carrier,U.1) ⧸ (RingHom.ker σV.toRingHom)^(n+1)),
              ∀ (z : Γ((Scheme.Modules.pushforward A.hom).obj
                  (A.identityPrincipalPartsModule (n+1)),V.1))
                (a : Γ(A.identityDivisorModule (n+1),U.1)),
                Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection (n+1)) U.1 a =
                  (A.identityPrincipalPartsModule (n+1)).presheaf.map (homOfLE hUV).op z →
                β (principalAugmentationWeightedJetResidue σV hτ hker n
                    (principalAugmentationTaylorDifferential σV hτ hker w) (E z)) =
                  principalAugmentationWeightedJetResidue σK ht hJ n
                    (principalAugmentationTaylorDifferential σK ht hJ
                      (originalGlobalStalkDifferential A.hom ω U.1 U.2 (A.one s) hx))
                    (Ideal.Quotient.mk ((RingHom.ker σK.toRingHom)^(n+1))
                      (A.carrier.presheaf.germ U.1 (A.one s) hx
                        (show Γ(A.carrier,U.1) from Scheme.Modules.localHomEval a ξ))) := by
  let hV := fieldBaseOpen_eq_top_of_mem K V.1 s hs
  let β := fieldBaseOpenCoefficientEquiv K V.1 hV
  letI : Algebra Γ(Spec (.of K),V.1) K := β.toRingHom.toAlgebra
  letI := A.hom.sectionsAlgebra U.1
  letI := IdentityChart.coefficientAlgebra A.hom U V hUV
  letI : IsScalarTower Γ(Spec (.of K),V.1) K Γ(A.carrier,U.1) :=
    IsScalarTower.of_algebraMap_eq
      (fun b => (fieldBaseOpenCoefficientEquiv_scalar K A.hom U.1 V.1 hV hUV b).symm)
  letI := A.carrier.presheaf.algebra_section_stalk ⟨A.one s,hx⟩
  letI : Algebra K (A.carrier.presheaf.stalk (A.one s)) :=
    (Spec.preimage (A.carrier.fromSpecStalk (A.one s) ≫ A.hom)).hom.toAlgebra
  letI := originalSection_stalk_tower A.hom U.1 U.2 (A.one s) hx
  letI : Algebra Γ(Spec (.of K),V.1) (A.carrier.presheaf.stalk (A.one s)) :=
    ((A.carrier.presheaf.germ U.1 (A.one s) hx).hom.comp
      (A.hom.appLE V.1 U.1 hUV).hom).toAlgebra
  letI : IsScalarTower Γ(Spec (.of K),V.1) Γ(A.carrier,U.1)
      (A.carrier.presheaf.stalk (A.one s)) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower Γ(Spec (.of K),V.1) K (A.carrier.presheaf.stalk (A.one s)) :=
    IsScalarTower.of_algebraMap_eq (fun b => by
      change A.carrier.presheaf.germ U.1 (A.one s) hx
        ((A.hom.appLE V.1 U.1 hUV).hom b) =
          algebraMap K (A.carrier.presheaf.stalk (A.one s)) (β b)
      rw [← fieldBaseOpenCoefficientEquiv_scalar K A.hom U.1 V.1 hV hUV]
      exact (IsScalarTower.algebraMap_apply K Γ(A.carrier,U.1)
        (A.carrier.presheaf.stalk (A.one s)) _).symm)
  dsimp only
  intro σK hσK
  let hJ := hσK.trans hmax
  let σV := IdentityChart.augmentation A.hom A.one
    A.toCommGroupSchemeOver.one_hom U V hUV hpre
  intro ω
  letI : IsClosedImmersion (A.one ≫ A.hom) := by
    rw [A.toCommGroupSchemeOver.one_hom]
    infer_instance
  letI : IsClosedImmersion A.one := IsClosedImmersion.of_comp A.one A.hom
  have hker : RingHom.ker σV.toRingHom = Ideal.span {τ} :=
    (IdentityChart.augmentation_ker A.hom A.one
      A.toCommGroupSchemeOver.one_hom U V hUV hpre).trans hIdeal
  refine ⟨hker,?_⟩
  letI : Algebra Γ(A.carrier,U.1) (PowerSeries Γ(Spec (.of K),V.1)) :=
    (principalAugmentationTaylor σV hτ hker).toRingHom.toAlgebra
  letI : Algebra (A.carrier.presheaf.stalk (A.one s)) (PowerSeries K) :=
    (principalAugmentationTaylor σK ht hJ).toRingHom.toAlgebra
  obtain ⟨w,hw,hws⟩ := originalGlobalDifferential_baseOpen_presentation
    A.hom U V hV hUV (A.one s) hx ω
  have haug : ∀ c : Γ(A.carrier,U.1),
      β (σV c) = σK (algebraMap Γ(A.carrier,U.1) (A.carrier.presheaf.stalk (A.one s)) c) :=
    A.identityChartAugmentation_to_retained_stalk s U V hUV hpre hs hx σK hσK
  have hg := principalAugmentationTaylorDifferential_heterogeneous
    β (fun _ => rfl) σV σK haug hτ ht hker hJ w
  rw [hws] at hg
  refine ⟨w,hws,hg,?_⟩
  intro n
  obtain ⟨ξ,hξ,hinc,η,hη,hpair,hcan,E,hE⟩ :=
    A.identityPrincipalParts_paired_pushforward_readback U V hUV hpre τ hτ hIdeal (n+1)
  refine ⟨ξ,hξ,hinc,E,?_⟩
  intro z a ha
  rw [hE z a ha]
  have h := principalAugmentationWeightedJetResidue_heterogeneous_mk
    β (fun _ => rfl) σV σK haug hτ ht hker hJ n w
      (show Γ(A.carrier,U.1) from Scheme.Modules.localHomEval a ξ)
  rw [hws] at h
  exact h

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalParts_paired_weighted_stalk_readback

