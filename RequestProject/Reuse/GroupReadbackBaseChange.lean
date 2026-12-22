import RequestProject.Reuse.GroupIsoReadbackReflection
import RequestProject.Reuse.GroupBaseChangeInverse

/-! Transport exact group readbacks across any commuting square.
No flatness or epimorphism is needed for transport. -/
set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TwoPatchGroupReflection

 def baseChangePairProjection {S S' : Scheme.{u}}
    (A : CommGroupSchemeOver S) (a : S' ⟶ S) :
    pullback (A.baseChange a).hom (A.baseChange a).hom ⟶ pullback A.hom A.hom :=
  pullback.map _ _ _ _ (pullback.fst A.hom a) (pullback.fst A.hom a) a
    pullback.condition.symm pullback.condition.symm

 theorem baseChange_mul_fst {S S' : Scheme.{u}}
    (A : CommGroupSchemeOver S) (a : S' ⟶ S) :
    (A.baseChange a).mul ≫ pullback.fst A.hom a =
      baseChangePairProjection A a ≫ A.mul := by
  simpa only [baseChangePairProjection, pullback.map] using! A.baseChange_mul_comp_fst a

namespace Readback
variable {S T S' T' : Scheme.{u}}
  {A : CommGroupSchemeOver S} {G : CommGroupSchemeOver T}
  {b : S ⟶ T} {q : A.carrier ⟶ G.carrier}
  (r : Readback A G b q) (a : S' ⟶ S) (c : T' ⟶ T)
  (b' : S' ⟶ T') (h : a ≫ b = b' ≫ c)

 def baseChangeMap : (A.baseChange a).carrier ⟶ (G.baseChange c).carrier :=
  pullback.map A.hom a G.hom c q b' b r.over.symm h

@[reassoc (attr := simp)] theorem baseChangeMap_fst :
    r.baseChangeMap a c b' h ≫ pullback.fst G.hom c = pullback.fst A.hom a ≫ q := by
  simp [baseChangeMap]

@[reassoc (attr := simp)] theorem baseChangeMap_snd :
    r.baseChangeMap a c b' h ≫ pullback.snd G.hom c = pullback.snd A.hom a ≫ b' := by
  simp [baseChangeMap]

 theorem baseChangeMap_over : r.baseChangeMap a c b' h ≫ (G.baseChange c).hom =
    (A.baseChange a).hom ≫ b' := r.baseChangeMap_snd a c b' h

 theorem baseChange_one : b' ≫ (G.baseChange c).one =
    (A.baseChange a).one ≫ r.baseChangeMap a c b' h := by
  apply pullback.hom_ext
  · simp only [Category.assoc, CommGroupSchemeOver.baseChange_one_comp_fst,
      baseChangeMap_fst, CommGroupSchemeOver.baseChange_one_comp_fst_assoc]
    rw [← Category.assoc, ← h, Category.assoc, r.one]
  · change b' ≫ (G.baseChange c).one ≫ (G.baseChange c).hom =
      (A.baseChange a).one ≫ r.baseChangeMap a c b' h ≫ (G.baseChange c).hom
    rw [(G.baseChange c).one_hom, Category.comp_id, r.baseChangeMap_over,
      ← Category.assoc, (A.baseChange a).one_hom, Category.id_comp]

 theorem baseChange_inv : r.baseChangeMap a c b' h ≫ (G.baseChange c).inv =
    (A.baseChange a).inv ≫ r.baseChangeMap a c b' h := by
  apply pullback.hom_ext
  · simp only [Category.assoc, CommGroupSchemeOver.baseChange_inv_comp_fst,
      baseChangeMap_fst, baseChangeMap_fst_assoc,
      CommGroupSchemeOver.baseChange_inv_comp_fst_assoc]
    rw [r.inv]
  · change r.baseChangeMap a c b' h ≫ (G.baseChange c).inv ≫ (G.baseChange c).hom =
      (A.baseChange a).inv ≫ r.baseChangeMap a c b' h ≫ (G.baseChange c).hom
    rw [(G.baseChange c).inv_hom, r.baseChangeMap_over,
      ← Category.assoc, (A.baseChange a).inv_hom]

 theorem baseChange_pair :
    pullback.map (A.baseChange a).hom (A.baseChange a).hom
      (G.baseChange c).hom (G.baseChange c).hom
      (r.baseChangeMap a c b' h) (r.baseChangeMap a c b' h) b'
      (r.baseChangeMap_over a c b' h).symm (r.baseChangeMap_over a c b' h).symm ≫
        baseChangePairProjection G c =
    baseChangePairProjection A a ≫
      pullback.map A.hom A.hom G.hom G.hom q q b r.over.symm r.over.symm := by
  apply pullback.hom_ext <;>
    simp [baseChangePairProjection, pullback.map, baseChangeMap, Category.assoc]

 theorem baseChange_mul :
    pullback.map (A.baseChange a).hom (A.baseChange a).hom
      (G.baseChange c).hom (G.baseChange c).hom
      (r.baseChangeMap a c b' h) (r.baseChangeMap a c b' h) b'
      (r.baseChangeMap_over a c b' h).symm (r.baseChangeMap_over a c b' h).symm ≫
        (G.baseChange c).mul =
    (A.baseChange a).mul ≫ r.baseChangeMap a c b' h := by
  apply pullback.hom_ext
  · rw [Category.assoc, baseChange_mul_fst, ← Category.assoc,
      r.baseChange_pair a c b' h, Category.assoc, r.mul,
      Category.assoc, r.baseChangeMap_fst]
    rw [← Category.assoc (A.baseChange a).mul, baseChange_mul_fst]
    simp only [Category.assoc]
  · change _ ≫ (G.baseChange c).mul ≫ (G.baseChange c).hom =
      (A.baseChange a).mul ≫ r.baseChangeMap a c b' h ≫ (G.baseChange c).hom
    simp only [(G.baseChange c).mul_hom, baseChangeMap_over,
      ← Category.assoc, (A.baseChange a).mul_hom]
    simp [pullback.map, Category.assoc, baseChangeMap]


 def baseChange : Readback (A.baseChange a) (G.baseChange c) b'
    (r.baseChangeMap a c b' h) where
  over := r.baseChangeMap_over a c b' h
  one := r.baseChange_one a c b' h
  inv := r.baseChange_inv a c b' h
  mul := r.baseChange_mul a c b' h

end Readback
end VasiuICM.TwoPatchGroupReflection
#print axioms VasiuICM.TwoPatchGroupReflection.Readback.baseChange
