import RequestProject.Vasiu.KernelGraphZeroFibreCartesian
import RequestProject.Vasiu.KernelRelationTranslationOpenCover
import RequestProject.Vasiu.SigmaGraphIsoDisjoint
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-! The actual zero fibre of a quotient with an identity-first graph
coproduct isomorphism is the coproduct of copies of its zero base.
Coverage and disjointness come from cartesian graph pullbacks. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
variable {S X Y : Scheme} (q : X ⟶ Y) (z : S ⟶ X)
variable {I : Type} (l : I → (X ⟶ pullback q q))
variable (hf : ∀ i, l i ≫ pullback.fst q q = 𝟙 X)
variable [IsIso (Sigma.desc l)]

local instance kernelZeroGraph_open (i : I) : IsOpenImmersion (l i) := by
  have hi : l i = Sigma.ι (fun _ : I => X) i ≫ Sigma.desc l := (Sigma.ι_desc l i).symm
  rw [hi]
  infer_instance

instance kernelZeroFibreSection_isOpenImmersion (i : I) :
    IsOpenImmersion (kernelZeroFibreSection q z l hf i) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (kernelZeroFibreSection_isPullback q z l hf i).flip inferInstance

theorem kernelZeroFibreSections_disjoint :
    Pairwise fun i j => Disjoint (Set.range (kernelZeroFibreSection q z l hf i))
      (Set.range (kernelZeroFibreSection q z l hf j)) := by
  intro i j hij
  rw [kernelZeroFibreSection_range,kernelZeroFibreSection_range]
  exact (sigmaDesc_ranges_pairwise_disjoint_of_isIso l hij).preimage _

theorem kernelZeroFibreSections_cover (x : kernelZeroFibre q z) :
    ∃ i s, kernelZeroFibreSection q z l hf i s = x := by
  obtain ⟨i,y,hy⟩ := (kernelRelationGraphOpenCover q l).exists_eq
    (kernelZeroFibreRelation q z x)
  change I at i
  have hx : kernelZeroFibreRelation q z x ∈ Set.range (l i) := by
    refine ⟨y,?_⟩
    have hCf : (kernelRelationGraphOpenCover q l).f i = l i := by
      simp [kernelRelationGraphOpenCover]
    rw [hCf] at hy
    exact hy
  have hx' : x ∈ Set.range (kernelZeroFibreSection q z l hf i) := by
    rw [kernelZeroFibreSection_range]
    exact hx
  obtain ⟨s,hs⟩ := hx'
  exact ⟨i,s,hs⟩

def kernelZeroFibreComponentsMap : (∐ fun _ : I => S) ⟶ kernelZeroFibre q z :=
  Sigma.desc (kernelZeroFibreSection q z l hf)

instance kernelZeroFibreComponentsMap_isOpenImmersion :
    IsOpenImmersion (kernelZeroFibreComponentsMap q z l hf) :=
  isOpenImmersion_sigmaDesc _ _ (kernelZeroFibreSections_disjoint q z l hf)

theorem kernelZeroFibreComponentsMap_surjective :
    Function.Surjective (kernelZeroFibreComponentsMap q z l hf) := by
  intro x
  obtain ⟨i,s,hs⟩ := kernelZeroFibreSections_cover q z l hf x
  refine ⟨Sigma.ι (fun _ : I => S) i s,?_⟩
  rw [← Scheme.Hom.comp_apply,kernelZeroFibreComponentsMap,Sigma.ι_desc]
  exact hs

instance kernelZeroFibreComponentsMap_isIso :
    IsIso (kernelZeroFibreComponentsMap q z l hf) := by
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  apply TopologicalSpace.Opens.ext
  exact Set.range_eq_univ.mpr (kernelZeroFibreComponentsMap_surjective q z l hf)

def kernelZeroFibreComponentsIso : (∐ fun _ : I => S) ≅ kernelZeroFibre q z :=
  asIso (kernelZeroFibreComponentsMap q z l hf)

@[reassoc] theorem kernelZeroFibreComponentsIso_component (i : I) :
    Sigma.ι (fun _ : I => S) i ≫ (kernelZeroFibreComponentsIso q z l hf).hom =
      kernelZeroFibreSection q z l hf i := by
  simp only [kernelZeroFibreComponentsIso,asIso_hom,kernelZeroFibreComponentsMap,Sigma.ι_desc]

@[reassoc] theorem kernelZeroFibreComponentsIso_over :
    (kernelZeroFibreComponentsIso q z l hf).hom ≫ pullback.snd q (z ≫ q) =
      Sigma.desc (fun _ : I => 𝟙 S) := by
  apply Sigma.hom_ext
  intro i
  rw [kernelZeroFibreComponentsIso_component_assoc,kernelZeroFibreSection_snd,Sigma.ι_desc]

end VasiuICM
#print axioms VasiuICM.kernelZeroFibreSections_cover
#print axioms VasiuICM.kernelZeroFibreComponentsIso
#print axioms VasiuICM.kernelZeroFibreComponentsIso_over
