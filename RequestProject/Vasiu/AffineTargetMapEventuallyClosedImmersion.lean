import RequestProject.Vasiu.AffineSchemeMapEventuallyClosedImmersion
import RequestProject.Vasiu.AffineCoefficientIteratedBaseChange
import RequestProject.Vasiu.FiniteCoefficientEventuallyAffine
import RequestProject.Vasiu.NestedCoefficientStageFlattening

/-! Eventual closed immersion into a fixed affine target, without assuming
that the source scheme is affine at the initial stage. Affineness is produced
from the actual coefficient limit and all maps are literal base changes of f. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]
  {X Y : Scheme.{u}} [IsAffine Y]
  (p : X ⟶ Spec (.of D)) (q : Y ⟶ Spec (.of D))
  (f : X ⟶ Y) (hf : f ≫ q = p)

theorem affineTargetMap_eventually_closedImmersion
    [QuasiCompact p] [QuasiSeparated p] [LocallyOfFinitePresentation p]
    [IsClosedImmersion (affineCoefficientBaseChangeMap p q f hf R)] :
    ∃ E : Subalgebra D R, E.FG ∧
      IsClosedImmersion (affineCoefficientBaseChangeMap p q f hf E) := by
  letI : IsAffine (pullback q (Spec.map (CommRingCat.ofHom (algebraMap D R)))) := by
    infer_instance
  letI : IsAffine (pullback p (Spec.map (CommRingCat.ofHom (algebraMap D R)))) :=
    isAffine_of_isAffineHom (affineCoefficientBaseChangeMap p q f hf R)
  obtain ⟨E,hE,hXE⟩ := finiteCoefficient_eventually_isAffine (R := R) p
  letI := hXE
  let β := Spec.map (CommRingCat.ofHom (algebraMap D E))
  let pE := pullback.snd p β
  let qE := pullback.snd q β
  let fE := affineCoefficientBaseChangeMap p q f hf E
  let hfE : fE ≫ qE = pE := affineCoefficientBaseChangeMap_structure p q f hf E
  letI : IsAffine (pullback q β) := by dsimp only [β]; infer_instance
  letI : LocallyOfFinitePresentation pE := by dsimp only [pE]; infer_instance
  letI : IsClosedImmersion (affineCoefficientBaseChangeMap pE qE fE hfE R) :=
    (affineCoefficientBaseChangeMap_iterated_closedImmersion_iff p q f hf E R).mpr inferInstance
  obtain ⟨T,_,hT,hclosed⟩ := affineSchemeMap_eventually_closedImmersion pE qE fE hfE
    (R := R) (⊥ : Subalgebra E R) Subalgebra.fg_bot
  have hc := (affineCoefficientBaseChangeMap_iterated_closedImmersion_iff p q f hf E T).mp hclosed
  exact ⟨flattenCoefficientStage E T,flattenCoefficientStage_fg E hE T hT,hc⟩

end VasiuICM
#print axioms VasiuICM.affineTargetMap_eventually_closedImmersion
