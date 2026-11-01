import RequestProject.Reuse.GroupReadbackChain
import RequestProject.Reuse.GroupReadbackTargetLiftCartesian

/-! Each patch is compared with the SAME original A.baseChange u.
Applying the producer to both legs gives the two-patch input for reflection;
no common isomorphism, gluing, or purity premise is supplied. -/
set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TwoPatchGroupReflection.SameOriginalPatch
open Readback
variable {U S S0 T0 T : Scheme.{u}}
  (A : CommGroupSchemeOver U) (G : CommGroupSchemeOver T0)
  (u : S ⟶ U) (u0 : S0 ⟶ U) (a : S ⟶ S0) (ha : a ≫ u0 = u)
  (b0 : S0 ⟶ T0) (q : (A.baseChange u0).carrier ⟶ G.carrier)
  (r : Readback (A.baseChange u0) G b0 q)
  (b : S ⟶ T) (c : T ⟶ T0) (hs : b ≫ c = a ≫ b0)

 def restrictionMap : (A.baseChange u).carrier ⟶ (A.baseChange u0).carrier :=
  targetLiftOfEqMap (projection A u) a u0 ha.symm

 def restrictionReadback :
    Readback (A.baseChange u) (A.baseChange u0) a (restrictionMap A u u0 a ha) :=
  targetLiftOfEq (projection A u) a u0 ha.symm

 theorem restriction_isPullback :
    IsPullback (restrictionMap A u u0 a ha) (A.baseChange u).hom
      (A.baseChange u0).hom a :=
  targetLiftOfEq_isPullback (projection A u) a u0 ha.symm
    (IsPullback.of_hasPullback A.hom u)

 def map : (A.baseChange u).carrier ⟶ (G.baseChange c).carrier :=
  targetLiftOfEqMap ((restrictionReadback A u u0 a ha).comp r) b c hs.symm

 def readback : Readback (A.baseChange u) (G.baseChange c) b
    (map A G u u0 a ha b0 q r b c hs) :=
  targetLiftOfEq ((restrictionReadback A u u0 a ha).comp r) b c hs.symm

 theorem isPullback (H : IsPullback q (A.baseChange u0).hom G.hom b0) :
    IsPullback (map A G u u0 a ha b0 q r b c hs)
      (A.baseChange u).hom (G.baseChange c).hom b := by
  exact targetLiftOfEq_isPullback
    ((restrictionReadback A u u0 a ha).comp r) b c hs.symm
    ((restriction_isPullback A u u0 a ha).paste_horiz H)

@[reassoc] theorem map_fst :
    map A G u u0 a ha b0 q r b c hs ≫ pullback.fst G.hom c =
      restrictionMap A u u0 a ha ≫ q :=
  targetLiftOfEqMap_fst ((restrictionReadback A u u0 a ha).comp r) b c hs.symm

@[reassoc] theorem map_snd :
    map A G u u0 a ha b0 q r b c hs ≫ pullback.snd G.hom c =
      (A.baseChange u).hom ≫ b :=
  targetLiftOfEqMap_snd ((restrictionReadback A u u0 a ha).comp r) b c hs.symm

 theorem map_epi (H : IsPullback q (A.baseChange u0).hom G.hom b0)
    [Flat b] [Surjective b] : Epi (map A G u u0 a ha b0 q r b c hs) :=
  baseChangeWord_epi_of_isPullback (isPullback A G u u0 a ha b0 q r b c hs H)

 theorem pair_epi (H : IsPullback q (A.baseChange u0).hom G.hom b0)
    [Flat b] [Surjective b] :
    Epi (pullback.map (A.baseChange u).hom (A.baseChange u).hom
      (G.baseChange c).hom (G.baseChange c).hom
      (map A G u u0 a ha b0 q r b c hs) (map A G u u0 a ha b0 q r b c hs) b
      (readback A G u u0 a ha b0 q r b c hs).over.symm
      (readback A G u u0 a ha b0 q r b c hs).over.symm) :=
  targetLiftOfEqPair_epi ((restrictionReadback A u u0 a ha).comp r) b c hs.symm
    ((restriction_isPullback A u u0 a ha).paste_horiz H)

end VasiuICM.TwoPatchGroupReflection.SameOriginalPatch
#print axioms VasiuICM.TwoPatchGroupReflection.SameOriginalPatch.readback
#print axioms VasiuICM.TwoPatchGroupReflection.SameOriginalPatch.isPullback
#print axioms VasiuICM.TwoPatchGroupReflection.SameOriginalPatch.pair_epi
