import RequestProject.Vasiu.OriginalMarkedComparisonSwapBaseChange

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Higher-section equations are unchanged by exchanging only the full-three
markings. All dependent family projections are reduced at symbolic families. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
open AbelianSchemeCore
variable {T U : Type} [CommRing T] [CommRing U]

theorem swapBaseChangeIso_higher (M : OriginalMarkedFamily T) (L : OriginalMarkedFamily U)
    (phi : T →+* U) (e : L.family.carrier ≅ (M.baseChange phi).family.carrier)
    (k : ℕ) (P : SchemeHomOver (𝟙 _) L.family.hom)
    (Q : SchemeHomOver (𝟙 _) M.family.hom)
    (h : (L.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) k P).val ≫ e.hom =
      (M.family.localMarkedLiftSection (Spec.map (CommRingCat.ofHom phi)) Q).val) :
    (L.swap.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) k P).val ≫
      (swapBaseChangeIso M L phi e).hom =
      (M.swap.family.localMarkedLiftSection (Spec.map (CommRingCat.ofHom phi)) Q).val := h

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.swapBaseChangeIso_higher
