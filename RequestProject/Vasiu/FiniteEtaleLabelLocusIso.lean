import RequestProject.Vasiu.FiniteEtaleLabelLocus
import Mathlib.AlgebraicGeometry.Limits

/-! Over the constructed good open locus, the literal finite list of sections
is the actual coproduct decomposition of the pulled-back finite étale scheme. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits
namespace VasiuICM.FiniteEtaleSectionLocus
variable {X S : Scheme.{u}} (p : X ⟶ S) [IsFinite p] [Etale p]
  {ι : Type u} [Finite ι] (a : ι → (S ⟶ X)) (ha : ∀i,a i ≫ p=𝟙 S)

def labelLocusSection (i : ι) : (labelLocus p a ha).toScheme ⟶
    pullback p (labelLocus p a ha).ι :=
  pullback.lift ((labelLocus p a ha).ι ≫ a i) (𝟙 _)
    (by rw [Category.assoc,ha i,Category.comp_id,Category.id_comp])

@[reassoc] theorem labelLocusSection_fst (i : ι) :
    labelLocusSection p a ha i ≫ pullback.fst p (labelLocus p a ha).ι =
      (labelLocus p a ha).ι ≫ a i := pullback.lift_fst _ _ _
@[reassoc] theorem labelLocusSection_snd (i : ι) :
    labelLocusSection p a ha i ≫ pullback.snd p (labelLocus p a ha).ι = 𝟙 _ :=
  pullback.lift_snd _ _ _

theorem labelLocusSection_isOpenImmersion (i : ι) :
    IsOpenImmersion (labelLocusSection p a ha i) :=
  section_isOpenImmersion (pullback.snd p (labelLocus p a ha).ι)
    (labelLocusSection p a ha i) (labelLocusSection_snd p a ha i)

theorem labelLocusSection_disjoint : Pairwise fun i j =>
    Disjoint (Set.range (labelLocusSection p a ha i))
      (Set.range (labelLocusSection p a ha j)) := by
  intro i j hij
  apply Set.disjoint_iff_forall_ne.mpr
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ he
  have hxy := congrArg (pullback.snd p (labelLocus p a ha).ι) he
  change (labelLocusSection p a ha i ≫ pullback.snd p (labelLocus p a ha).ι) x =
    (labelLocusSection p a ha j ≫ pullback.snd p (labelLocus p a ha).ι) y at hxy
  rw [labelLocusSection_snd,labelLocusSection_snd] at hxy
  change x=y at hxy
  subst y
  have hval := congrArg (pullback.fst p (labelLocus p a ha).ι) he
  change (labelLocusSection p a ha i ≫ pullback.fst p (labelLocus p a ha).ι) x =
    (labelLocusSection p a ha j ≫ pullback.fst p (labelLocus p a ha).ι) x at hval
  rw [labelLocusSection_fst,labelLocusSection_fst] at hval
  have hx : (labelLocus p a ha).ι x ∈ labelLocus p a ha := x.property
  exact hij (((mem_labelLocus_iff p a ha _).mp hx).1 hval)

theorem labelLocusSection_cover (z : (pullback p (labelLocus p a ha).ι : Scheme.{u})) :
    ∃i,∃x,labelLocusSection p a ha i x=z := by
  let x := pullback.snd p (labelLocus p a ha).ι z
  have hx : (labelLocus p a ha).ι x ∈ labelLocus p a ha := x.property
  have hp : p (pullback.fst p (labelLocus p a ha).ι z) = (labelLocus p a ha).ι x := by
    exact congrArg (fun f : pullback p (labelLocus p a ha).ι ⟶ S => f z)
      (pullback.condition (f := p) (g := (labelLocus p a ha).ι))
  obtain ⟨i,hi⟩ := ((mem_labelLocus_iff p a ha _).mp hx).2 _ hp
  refine ⟨i,x,?_⟩
  apply (pullback.fst p (labelLocus p a ha).ι).isOpenEmbedding.injective
  change (labelLocusSection p a ha i ≫ pullback.fst p (labelLocus p a ha).ι) x = _
  rw [labelLocusSection_fst]
  exact hi

def labelLocusIso : (∐ fun _ : ι => (labelLocus p a ha).toScheme) ≅
    pullback p (labelLocus p a ha).ι := by
  letI : ∀i,IsOpenImmersion (labelLocusSection p a ha i) :=
    labelLocusSection_isOpenImmersion p a ha
  letI : IsOpenImmersion (Sigma.desc (labelLocusSection p a ha)) :=
    isOpenImmersion_sigmaDesc _ _ (labelLocusSection_disjoint p a ha)
  letI : Surjective (Sigma.desc (labelLocusSection p a ha)) := by
    constructor
    intro z
    obtain ⟨i,x,hx⟩ := labelLocusSection_cover p a ha z
    refine ⟨Sigma.ι (fun _ : ι => (labelLocus p a ha).toScheme) i x,?_⟩
    rw [← Scheme.Hom.comp_apply,Sigma.ι_desc]
    exact hx
  letI : IsIso (Sigma.desc (labelLocusSection p a ha)) :=
    (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance,inferInstance⟩
  exact asIso (Sigma.desc (labelLocusSection p a ha))

@[reassoc] theorem labelLocusIso_component (i : ι) :
    Sigma.ι (fun _ : ι => (labelLocus p a ha).toScheme) i ≫ (labelLocusIso p a ha).hom =
      labelLocusSection p a ha i := Sigma.ι_desc _ _

end VasiuICM.FiniteEtaleSectionLocus
#print axioms VasiuICM.FiniteEtaleSectionLocus.labelLocusIso
#print axioms VasiuICM.FiniteEtaleSectionLocus.labelLocusIso_component
