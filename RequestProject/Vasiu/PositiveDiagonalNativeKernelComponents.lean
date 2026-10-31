import RequestProject.Vasiu.PositiveDiagonalNativePeriodFinite
import RequestProject.Vasiu.PositiveDiagonalFiniteKernelLabels
import RequestProject.Vasiu.PositiveDiagonalNativeTraceKernelOriginOpen
import RequestProject.Vasiu.NativeCubicKernelOpenLabels

/-! Scheme-theoretic finite cyclic kernel of the SAME produced original
period morphism. Actual open sections and finite scheme-point coverage prove
the coproduct isomorphism; no reduced-kernel replacement is made. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularPeriodWeierstrass WeierstrassCubic
local instance nativeKernelComponentsElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic
    (StandardModularEllipticLattice.periodPair J)
local instance nativeKernelComponentsIntegral (J : HodgeDomain) : IsIntegral (projectiveScheme (model J)) :=
  projectiveScheme_isIntegral (model J)
namespace PositiveDiagonalNativePeriodMorphism
variable {J : HodgeDomain} {d : ℕ} {hd : 0 < d}
variable (M : PositiveDiagonalNativePeriodMorphism J d hd)

abbrev schemeKernel := pullback M.hom (yOriginSection (model (positiveDiagonalPeriodHodge J d hd)))

theorem finiteKernelLabel_killed (k : Fin d) :
    (affinePointToSection (model J) (positiveDiagonalFiniteKernelLabel J d k)).val ≫ M.hom =
      yOriginSection (model (positiveDiagonalPeriodHodge J d hd)) := by
  rw [M.point, (positiveDiagonalFiniteKernelLabel_exhaustive J d hd _).mpr ⟨k,rfl⟩,
    affinePointToSection_zero]

def kernelLabelSection (k : Fin d) : Spec (CommRingCat.of ℂ) ⟶ M.schemeKernel :=
  nativeKernelLabelSection (model J) (model (positiveDiagonalPeriodHodge J d hd))
    M.hom (positiveDiagonalFiniteKernelLabel J d k) (M.finiteKernelLabel_killed k)

@[reassoc] theorem kernelLabelSection_fst (k : Fin d) :
    M.kernelLabelSection k ≫ pullback.fst _ _ =
      (affinePointToSection (model J) (positiveDiagonalFiniteKernelLabel J d k)).val :=
  nativeKernelLabelSection_fst _ _ _ _ _

@[reassoc] theorem kernelLabelSection_snd (k : Fin d) :
    M.kernelLabelSection k ≫ pullback.snd _ _ = 𝟙 _ :=
  nativeKernelLabelSection_snd _ _ _ _ _

theorem kernelLabels_isIso : IsIso (Sigma.desc M.kernelLabelSection) := by
  letI := M.group
  letI := M.isFinite
  obtain ⟨c,hcopen,hc⟩ := exists_positiveDiagonalNativeTraceKernelOriginOpen J d hd M.hom M.generic
  letI := hcopen
  apply nativeKernel_openLabels_isIso (model J) (model (positiveDiagonalPeriodHodge J d hd))
    M.hom M.over_base M.origin c hc (positiveDiagonalFiniteKernelLabel J d)
    M.finiteKernelLabel_killed (positiveDiagonalFiniteKernelLabel_injective J d hd)
  intro P hP
  have hz : positiveDiagonalPeriodCurvePointHom J d hd P = 0 := by
    apply affinePointToSection_injective (model (positiveDiagonalPeriodHodge J d hd))
    apply Subtype.ext
    exact (M.point P).symm.trans hP
  obtain ⟨k,hk⟩ := (positiveDiagonalFiniteKernelLabel_exhaustive J d hd P).mp hz
  exact ⟨k,hk.symm⟩

def kernelComponentsIso : (∐ fun _ : Fin d => Spec (CommRingCat.of ℂ)) ≅ M.schemeKernel := by
  letI := M.kernelLabels_isIso
  exact asIso (Sigma.desc M.kernelLabelSection)

@[reassoc] theorem kernelComponentsIso_component (k : Fin d) :
    Sigma.ι (fun _ : Fin d => Spec (CommRingCat.of ℂ)) k ≫ M.kernelComponentsIso.hom =
      M.kernelLabelSection k := by
  simp only [kernelComponentsIso,asIso_hom,Sigma.ι_desc]

@[reassoc] theorem kernelComponentsIso_source (k : Fin d) :
    Sigma.ι (fun _ : Fin d => Spec (CommRingCat.of ℂ)) k ≫ M.kernelComponentsIso.hom ≫
      pullback.fst _ _ =
      (affinePointToSection (model J) (positiveDiagonalFiniteKernelLabel J d k)).val := by
  rw [← Category.assoc,kernelComponentsIso_component,kernelLabelSection_fst]

@[reassoc] theorem kernelComponentsIso_over :
    M.kernelComponentsIso.hom ≫ pullback.snd _ _ =
      Sigma.desc (fun _ : Fin d => 𝟙 (Spec (CommRingCat.of ℂ))) := by
  apply Sigma.hom_ext
  intro k
  rw [← Category.assoc,kernelComponentsIso_component,kernelLabelSection_snd,Sigma.ι_desc]
end PositiveDiagonalNativePeriodMorphism
end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.PositiveDiagonalNativePeriodMorphism.kernelLabels_isIso
#print axioms VasiuICM.StandardModularPeriodUniformization.PositiveDiagonalNativePeriodMorphism.kernelComponentsIso_source
