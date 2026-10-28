import RequestProject.Vasiu.LocalCompletionResiduePoint
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! The local ring at the produced residue point of completion is flat
and local over the ORIGINAL noetherian local ring, hence faithfully flat.
The completion is not assumed local, noetherian, or henselian. -/
noncomputable section
universe u
namespace VasiuICM
variable (B : Type u) [CommRing B] [IsLocalRing B] [IsNoetherianRing B]

theorem localCompletionPointRing_flat : Module.Flat B (LocalCompletionPointRing B) := by
  infer_instance

theorem localCompletionPointRing_faithfullyFlat : Module.FaithfullyFlat B (LocalCompletionPointRing B) := by
  letI := localCompletionPointRing_flat B
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

end VasiuICM
#print axioms VasiuICM.localCompletionPointRing_flat
#print axioms VasiuICM.localCompletionPointRing_faithfullyFlat
