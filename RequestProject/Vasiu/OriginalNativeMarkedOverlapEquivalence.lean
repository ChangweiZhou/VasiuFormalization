import RequestProject.Vasiu.OriginalNativeMarkedOverlapIso
import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodMarked

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual admissible equivalence on an original-family overlap. Both the
native overlap iso and the coordinate change are produced, not inputs. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open WeierstrassCubic StandardModularIntegralLevelThree

theorem originalNativeMarkedOverlap_isEquivalent
    {S : Scheme.{u}} (A : AbelianSchemeCore S)
    {R1 R2 B : Type u} [CommRing R1] [CommRing R2] [CommRing B]
    (a : Spec (CommRingCat.of R1) ⟶ S) (b : Spec (CommRingCat.of R2) ⟶ S)
    (P : MarkedPresentation R1) (Q : MarkedPresentation R2)
    (eP : (A.baseChange a).carrier ≅ projectiveScheme P.curve)
    (eQ : (A.baseChange b).carrier ≅ projectiveScheme Q.curve)
    (heP : eP.hom ≫ structureMorphism P.curve = (A.baseChange a).hom)
    (heQ : eQ.hom ≫ structureMorphism Q.curve = (A.baseChange b).hom)
    (hOP : (A.baseChange a).one ≫ eP.hom = yOriginSection P.curve)
    (hOQ : (A.baseChange b).one ≫ eQ.hom = yOriginSection Q.curve)
    (s t : S ⟶ A.carrier) (hs : s ≫ A.hom = 𝟙 S) (ht : t ≫ A.hom = 𝟙 S)
    (hPs : sectionBaseChangeLift A.hom s hs a ≫ eP.hom = P.firstSection)
    (hQs : sectionBaseChangeLift A.hom s hs b ≫ eQ.hom = Q.firstSection)
    (hPt : sectionBaseChangeLift A.hom t ht a ≫ eP.hom = P.secondSection)
    (hQt : sectionBaseChangeLift A.hom t ht b ≫ eQ.hom = Q.secondSection)
    (f : R1 →+* B) (g : R2 →+* B)
    (hbase : Spec.map (CommRingCat.ofHom f) ≫ a = Spec.map (CommRingCat.ofHom g) ≫ b) :
    MarkedPresentation.IsEquivalent (P.map f) (Q.map g) := by
  obtain ⟨E,he,hO,hfirst,hsecond⟩ := A.exists_originalNativeMarkedOverlapIso
    a b P Q eP eQ heP heQ hOP hOQ s t hs ht hPs hQs hPt hQt f g hbase
  exact MarkedPresentation.isEquivalent_of_marked_projectiveIso
    (P.map f) (Q.map g) E hO he hfirst hsecond

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.originalNativeMarkedOverlap_isEquivalent
