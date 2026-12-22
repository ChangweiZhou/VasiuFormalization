import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Noetherian.Basic

/-! Noetherianity descends along a faithfully flat algebra. The proof uses
only the pinned ideal-extension/contraction theorem and the ascending-chain
characterization of Noetherian rings. -/
noncomputable section
namespace VasiuICM
universe u v
variable (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
variable [Module.FaithfullyFlat A B]

/-- Faithful flatness makes extension of ideals an order embedding. -/
def faithfullyFlatIdealMapOrderEmbedding : Ideal A ↪o Ideal B where
  toFun := Ideal.map (algebraMap A B)
  inj' := by
    intro I J h
    have hc := congrArg (Ideal.comap (algebraMap A B)) h
    simpa only [Ideal.comap_map_eq_self_of_faithfullyFlat] using! hc
  map_rel_iff' := by
    intro I J
    constructor
    · intro h
      change I.map (algebraMap A B) ≤ J.map (algebraMap A B) at h
      have hc := Ideal.comap_mono (f := algebraMap A B) h
      simpa only [Ideal.comap_map_eq_self_of_faithfullyFlat] using! hc
    · intro h
      exact Ideal.map_mono h

 theorem isNoetherianRing_of_faithfullyFlat [hB : IsNoetherianRing B] :
    IsNoetherianRing A :=
  isNoetherian_mk
    ⟨OrderEmbedding.wellFounded (faithfullyFlatIdealMapOrderEmbedding A B).dual hB.wf⟩

end VasiuICM
#print axioms VasiuICM.faithfullyFlatIdealMapOrderEmbedding
#print axioms VasiuICM.isNoetherianRing_of_faithfullyFlat
