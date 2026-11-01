import RequestProject.Reuse.GroupReadbackTargetLift
import RequestProject.Reuse.GenericBaseChangeWordEpi

/-! Target-only cartesian comparison, including a proved base-map equality.
The source group and source scheme remain literally A throughout. -/
set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TwoPatchGroupReflection.Readback
variable {S T U : Scheme.{u}} {A : CommGroupSchemeOver S}
  {G : CommGroupSchemeOver U} {q : A.carrier ⟶ G.carrier}

 theorem targetLift_isPullback (b' : S ⟶ T) (c : T ⟶ U)
    (r : Readback A G (b' ≫ c) q)
    (H : IsPullback q A.hom G.hom (b' ≫ c)) :
    IsPullback (targetLiftMap b' c r) A.hom (G.baseChange c).hom b' := by
  have outer : IsPullback (targetLiftMap b' c r ≫ pullback.fst G.hom c)
      A.hom G.hom (b' ≫ c) := by
    rw [targetLiftMap_fst]
    exact H
  exact IsPullback.of_right outer (targetLiftMap_over b' c r)
    (IsPullback.of_hasPullback G.hom c)

 def targetLiftOfEqMap {b : S ⟶ U} (r : Readback A G b q)
    (b' : S ⟶ T) (c : T ⟶ U) (h : b = b' ≫ c) :
    A.carrier ⟶ (G.baseChange c).carrier := targetLiftMap b' c (h ▸ r)

 def targetLiftOfEq {b : S ⟶ U} (r : Readback A G b q)
    (b' : S ⟶ T) (c : T ⟶ U) (h : b = b' ≫ c) :
    Readback A (G.baseChange c) b' (targetLiftOfEqMap r b' c h) :=
  targetLift b' c (h ▸ r)

@[reassoc] theorem targetLiftOfEqMap_fst {b : S ⟶ U} (r : Readback A G b q)
    (b' : S ⟶ T) (c : T ⟶ U) (h : b = b' ≫ c) :
    targetLiftOfEqMap r b' c h ≫ pullback.fst G.hom c = q :=
  targetLiftMap_fst b' c (h ▸ r)

@[reassoc] theorem targetLiftOfEqMap_snd {b : S ⟶ U} (r : Readback A G b q)
    (b' : S ⟶ T) (c : T ⟶ U) (h : b = b' ≫ c) :
    targetLiftOfEqMap r b' c h ≫ pullback.snd G.hom c = A.hom ≫ b' :=
  targetLiftMap_snd b' c (h ▸ r)

 theorem targetLiftOfEq_isPullback {b : S ⟶ U} (r : Readback A G b q)
    (b' : S ⟶ T) (c : T ⟶ U) (h : b = b' ≫ c)
    (H : IsPullback q A.hom G.hom b) :
    IsPullback (targetLiftOfEqMap r b' c h) A.hom (G.baseChange c).hom b' :=
  targetLift_isPullback b' c (h ▸ r) (h ▸ H)

 def targetLiftOfEqIso {b : S ⟶ U} (r : Readback A G b q)
    (b' : S ⟶ T) (c : T ⟶ U) (h : b = b' ≫ c)
    (H : IsPullback q A.hom G.hom b) :
    pullback (G.baseChange c).hom b' ≅ A.carrier :=
  (targetLiftOfEq_isPullback r b' c h H).isoPullback.symm

 theorem targetLiftOfEqIso_inv_fst {b : S ⟶ U} (r : Readback A G b q)
    (b' : S ⟶ T) (c : T ⟶ U) (h : b = b' ≫ c)
    (H : IsPullback q A.hom G.hom b) :
    (targetLiftOfEqIso r b' c h H).inv ≫ pullback.fst (G.baseChange c).hom b' =
      targetLiftOfEqMap r b' c h :=
  (targetLiftOfEq_isPullback r b' c h H).isoPullback_hom_fst

 theorem targetLiftOfEqIso_inv_snd {b : S ⟶ U} (r : Readback A G b q)
    (b' : S ⟶ T) (c : T ⟶ U) (h : b = b' ≫ c)
    (H : IsPullback q A.hom G.hom b) :
    (targetLiftOfEqIso r b' c h H).inv ≫ pullback.snd (G.baseChange c).hom b' = A.hom :=
  (targetLiftOfEq_isPullback r b' c h H).isoPullback_hom_snd

 theorem targetLiftOfEqMap_epi {b : S ⟶ U} (r : Readback A G b q)
    (b' : S ⟶ T) (c : T ⟶ U) (h : b = b' ≫ c)
    (H : IsPullback q A.hom G.hom b) [Flat b'] [Surjective b'] :
    Epi (targetLiftOfEqMap r b' c h) :=
  baseChangeWord_epi_of_isPullback (targetLiftOfEq_isPullback r b' c h H)

 theorem targetLiftOfEqPair_epi {b : S ⟶ U} (r : Readback A G b q)
    (b' : S ⟶ T) (c : T ⟶ U) (h : b = b' ≫ c)
    (H : IsPullback q A.hom G.hom b) [Flat b'] [Surjective b'] :
    Epi (pullback.map A.hom A.hom (G.baseChange c).hom (G.baseChange c).hom
      (targetLiftOfEqMap r b' c h) (targetLiftOfEqMap r b' c h) b'
      (targetLiftOfEq r b' c h).over.symm (targetLiftOfEq r b' c h).over.symm) := by
  have hp := baseChangeWordPair_epi (G.baseChange c).hom b' A.hom
    (targetLiftOfEqIso r b' c h H) (targetLiftOfEqIso_inv_snd r b' c h H)
  simpa only [baseChangeWordPair, baseChangeWordMap,
    targetLiftOfEqIso_inv_fst r b' c h H] using hp

end VasiuICM.TwoPatchGroupReflection.Readback
#print axioms VasiuICM.TwoPatchGroupReflection.Readback.targetLiftOfEq_isPullback
#print axioms VasiuICM.TwoPatchGroupReflection.Readback.targetLiftOfEqMap_epi
#print axioms VasiuICM.TwoPatchGroupReflection.Readback.targetLiftOfEqPair_epi
