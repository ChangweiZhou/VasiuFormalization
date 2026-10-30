import RequestProject.Vasiu.NativeCubicCyclicQuotientCommGroup
import RequestProject.Vasiu.KernelGraphZeroFibreComponentsIso
import RequestProject.Vasiu.NativeGroupZeroTranslation

/-! The actual scheme kernel of the original cyclic quotient group map is
isomorphic to the coproduct of base copies indexed by Multiplicative(ZMod n).
Both inclusion and base readbacks are literal; no kernel/rank/degree premise
is supplied. The scheme is the fibre of q over the PRODUCED target zero. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

local instance nativeCyclicKernelGraphIso :
    IsIso (Sigma.desc (nativeCyclicGluedQuotientGraph W n hu P Q hn hb)) :=
  nativeCyclicGluedQuotientGraphs_isIso W n hu P Q hn hb

abbrev nativeCyclicSchemeKernel : Scheme :=
  pullback (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)
    (nativeCyclicQuotientCommGroup W n hu P Q hn hb).one

def nativeCyclicSchemeKernelComponentsIso :
    (∐ fun _ : Multiplicative (ZMod n) => Spec (.of R)) ≅
      nativeCyclicSchemeKernel W n hu P Q hn hb :=
  kernelZeroFibreComponentsIso
    (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)
    (projectiveCommGroupScheme W).one
    (nativeCyclicGluedQuotientGraph W n hu P Q hn hb)
    (nativeCyclicGluedQuotientGraph_fst W n hu P Q hn hb)

@[reassoc] theorem nativeCyclicSchemeKernelComponentsIso_section
    (c : Multiplicative (ZMod n)) :
    Sigma.ι (fun _ : Multiplicative (ZMod n) => Spec (.of R)) c ≫
      (nativeCyclicSchemeKernelComponentsIso W n hu P Q hn hb).hom ≫
        pullback.fst (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)
          (nativeCyclicQuotientCommGroup W n hu P Q hn hb).one =
      (nativeCyclicInverseSectionHom W n P Q hn hb c).left := by
  rw [nativeCyclicSchemeKernelComponentsIso,kernelZeroFibreComponentsIso_component_assoc]
  change kernelZeroFibreSection
      (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)
      (projectiveCommGroupScheme W).one
      (nativeCyclicGluedQuotientGraph W n hu P Q hn hb)
      (nativeCyclicGluedQuotientGraph_fst W n hu P Q hn hb) c ≫
    pullback.fst (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)
      ((projectiveCommGroupScheme W).one ≫ nativeCyclicGluedQuotientProjection W n hu P Q hn hb) = _
  rw [kernelZeroFibreSection_fst,nativeCyclicGluedQuotientGraph_snd,
    ← nativeCyclicInverseSectionHom_translation]
  exact (projectiveCommGroupScheme W).one_nativeTranslation
    (nativeCyclicInverseSectionHom W n P Q hn hb c)

@[reassoc] theorem nativeCyclicSchemeKernelComponentsIso_over :
    (nativeCyclicSchemeKernelComponentsIso W n hu P Q hn hb).hom ≫
      pullback.snd (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)
        (nativeCyclicQuotientCommGroup W n hu P Q hn hb).one =
      Sigma.desc (fun _ : Multiplicative (ZMod n) => 𝟙 (Spec (.of R))) :=
  kernelZeroFibreComponentsIso_over
    (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)
    (projectiveCommGroupScheme W).one
    (nativeCyclicGluedQuotientGraph W n hu P Q hn hb)
    (nativeCyclicGluedQuotientGraph_fst W n hu P Q hn hb)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicSchemeKernelComponentsIso
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicSchemeKernelComponentsIso_section
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicSchemeKernelComponentsIso_over
