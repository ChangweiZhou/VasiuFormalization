import RequestProject.Reuse.GroupReadbackBaseChange
import RequestProject.Reuse.GenericBaseChangeWordEpi

/-! Exact cartesian comparison and canonical epi transport; no gluing. -/
set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TwoPatchGroupReflection.Readback
variable {S T S' T' : Scheme.{u}}
  {A : CommGroupSchemeOver S} {G : CommGroupSchemeOver T}
  {b : S ⟶ T} {q : A.carrier ⟶ G.carrier}
  (r : Readback A G b q) (a : S' ⟶ S) (c : T' ⟶ T)
  (b' : S' ⟶ T') (h : a ≫ b = b' ≫ c)

/-- Even the base square need only commute. -/
 theorem baseChange_isPullback (H : IsPullback q A.hom G.hom b) :
    IsPullback (r.baseChangeMap a c b' h) (A.baseChange a).hom
      (G.baseChange c).hom b' := by
  have outer := (IsPullback.of_hasPullback A.hom a).paste_horiz H
  have outer' : IsPullback
      (r.baseChangeMap a c b' h ≫ pullback.fst G.hom c)
      (A.baseChange a).hom G.hom (b' ≫ c) := by
    rw [r.baseChangeMap_fst, ← h]
    exact outer
  exact IsPullback.of_right outer' (r.baseChangeMap_over a c b' h)
    (IsPullback.of_hasPullback G.hom c)

 def baseChangeCartesianIso (H : IsPullback q A.hom G.hom b) :
    pullback (G.baseChange c).hom b' ≅ (A.baseChange a).carrier :=
  (r.baseChange_isPullback a c b' h H).isoPullback.symm

 theorem baseChangeCartesianIso_inv_fst (H : IsPullback q A.hom G.hom b) :
    (r.baseChangeCartesianIso a c b' h H).inv ≫
      pullback.fst (G.baseChange c).hom b' = r.baseChangeMap a c b' h :=
  (r.baseChange_isPullback a c b' h H).isoPullback_hom_fst

 theorem baseChangeCartesianIso_inv_snd (H : IsPullback q A.hom G.hom b) :
    (r.baseChangeCartesianIso a c b' h H).inv ≫
      pullback.snd (G.baseChange c).hom b' = (A.baseChange a).hom :=
  (r.baseChange_isPullback a c b' h H).isoPullback_hom_snd

 theorem baseChangeMap_epi (H : IsPullback q A.hom G.hom b)
    [Flat b'] [Surjective b'] : Epi (r.baseChangeMap a c b' h) :=
  baseChangeWord_epi_of_isPullback (r.baseChange_isPullback a c b' h H)

 theorem baseChangePair_epi (H : IsPullback q A.hom G.hom b)
    [Flat b'] [Surjective b'] :
    Epi (pullback.map (A.baseChange a).hom (A.baseChange a).hom
      (G.baseChange c).hom (G.baseChange c).hom
      (r.baseChangeMap a c b' h) (r.baseChangeMap a c b' h) b'
      (r.baseChangeMap_over a c b' h).symm
      (r.baseChangeMap_over a c b' h).symm) := by
  have hp := baseChangeWordPair_epi (G.baseChange c).hom b' (A.baseChange a).hom
    (r.baseChangeCartesianIso a c b' h H)
    (r.baseChangeCartesianIso_inv_snd a c b' h H)
  simpa only [baseChangeWordPair, baseChangeWordMap,
    r.baseChangeCartesianIso_inv_fst a c b' h H] using hp

end VasiuICM.TwoPatchGroupReflection.Readback
#print axioms VasiuICM.TwoPatchGroupReflection.Readback.baseChange_isPullback
#print axioms VasiuICM.TwoPatchGroupReflection.Readback.baseChangeMap_epi
#print axioms VasiuICM.TwoPatchGroupReflection.Readback.baseChangePair_epi
