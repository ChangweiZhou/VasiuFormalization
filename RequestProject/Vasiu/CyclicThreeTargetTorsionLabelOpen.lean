import RequestProject.Vasiu.CyclicThreeTargetTorsionLabels
import RequestProject.Crystalline.EtaleGraphProductDisjoint

/-! Every constructed target torsion label is an actual open immersion when
that native torsion scheme is étale. The whole label map is not asserted open:
pairwise disjointness still needs exact kernel equality, and covering needs
actual flat-surjective lifting. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (H : CommGroupSchemeOver (Spec (CommRingCat.of R)))
local notation "S" => Spec (CommRingCat.of R)

 @[reassoc] theorem torsionLabelLift_over (N : ℕ)
    (A B : SchemeHomOver (𝟙 S) H.hom)
    (hA : (schemeHomOverToOverHom A)^N = 1)
    (hB : (schemeHomOverToOverHom B)^N = 1) (i : Fin (N*N)) :
    H.torsionLabelLift N A B hA hB i ≫ (H.torsion N).hom = 𝟙 S :=
  pullback.lift_snd _ _ _

 theorem torsionLabelLift_isOpenImmersion (N : ℕ) [Etale (H.torsion N).hom]
    (A B : SchemeHomOver (𝟙 S) H.hom)
    (hA : (schemeHomOverToOverHom A)^N = 1)
    (hB : (schemeHomOverToOverHom B)^N = 1) (i : Fin (N*N)) :
    IsOpenImmersion (H.torsionLabelLift N A B hA hB i) := by
  let l := H.torsionLabelLift N A B hA hB i
  have hl : l ≫ (H.torsion N).hom = 𝟙 S := H.torsionLabelLift_over N A B hA hB i
  letI : Mono l := mono_of_mono_fac hl
  letI : Etale (l ≫ (H.torsion N).hom) := by rw [hl]; infer_instance
  letI : Etale l := Etale.of_comp l (H.torsion N).hom
  exact IsOpenImmersion.of_flat_of_mono l

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.torsionLabelLift_over
#print axioms VasiuICM.CommGroupSchemeOver.torsionLabelLift_isOpenImmersion
