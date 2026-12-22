import RequestProject.Reuse.GroupReadbackBaseChange

/-! Target-only lift. The source A is literally unchanged. -/
set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TwoPatchGroupReflection.Readback
variable {S T U : Scheme.{u}} {A : CommGroupSchemeOver S}
  {G : CommGroupSchemeOver U} (b' : S ⟶ T) (c : T ⟶ U)
  {q : A.carrier ⟶ G.carrier} (r : Readback A G (b' ≫ c) q)

 def targetLiftMap : A.carrier ⟶ (G.baseChange c).carrier :=
  pullback.lift q (A.hom ≫ b') (by simpa only [Category.assoc] using! r.over)

@[reassoc (attr := simp)] theorem targetLiftMap_fst :
    targetLiftMap b' c r ≫ pullback.fst G.hom c = q := by
  simp [targetLiftMap]

@[reassoc (attr := simp)] theorem targetLiftMap_snd :
    targetLiftMap b' c r ≫ pullback.snd G.hom c = A.hom ≫ b' := by
  simp [targetLiftMap]

 theorem targetLiftMap_over : targetLiftMap b' c r ≫ (G.baseChange c).hom =
    A.hom ≫ b' := targetLiftMap_snd b' c r

 theorem targetLift_one : b' ≫ (G.baseChange c).one = A.one ≫ targetLiftMap b' c r := by
  apply pullback.hom_ext
  · simp only [Category.assoc, CommGroupSchemeOver.baseChange_one_comp_fst,
      targetLiftMap_fst]
    simpa only [Category.assoc] using! r.one
  · change b' ≫ (G.baseChange c).one ≫ (G.baseChange c).hom =
      A.one ≫ targetLiftMap b' c r ≫ (G.baseChange c).hom
    rw [(G.baseChange c).one_hom, Category.comp_id, targetLiftMap_over,
      ← Category.assoc, A.one_hom, Category.id_comp]

 theorem targetLift_inv : targetLiftMap b' c r ≫ (G.baseChange c).inv =
    A.inv ≫ targetLiftMap b' c r := by
  apply pullback.hom_ext
  · simp only [Category.assoc, CommGroupSchemeOver.baseChange_inv_comp_fst,
      targetLiftMap_fst, targetLiftMap_fst_assoc]
    exact r.inv
  · change targetLiftMap b' c r ≫ (G.baseChange c).inv ≫ (G.baseChange c).hom =
      A.inv ≫ targetLiftMap b' c r ≫ (G.baseChange c).hom
    rw [(G.baseChange c).inv_hom, targetLiftMap_over,
      ← Category.assoc, A.inv_hom]

 theorem targetLift_pair :
    pullback.map A.hom A.hom (G.baseChange c).hom (G.baseChange c).hom
      (targetLiftMap b' c r) (targetLiftMap b' c r) b'
      (targetLiftMap_over b' c r).symm (targetLiftMap_over b' c r).symm ≫
        baseChangePairProjection G c =
    pullback.map A.hom A.hom G.hom G.hom q q (b' ≫ c) r.over.symm r.over.symm := by
  apply pullback.hom_ext <;>
    simp [pullback.map, baseChangePairProjection, targetLiftMap, Category.assoc]

 theorem targetLift_mul :
    pullback.map A.hom A.hom (G.baseChange c).hom (G.baseChange c).hom
      (targetLiftMap b' c r) (targetLiftMap b' c r) b'
      (targetLiftMap_over b' c r).symm (targetLiftMap_over b' c r).symm ≫
        (G.baseChange c).mul = A.mul ≫ targetLiftMap b' c r := by
  apply pullback.hom_ext
  · rw [Category.assoc, baseChange_mul_fst, ← Category.assoc,
      targetLift_pair, r.mul, Category.assoc, targetLiftMap_fst]
  · change _ ≫ (G.baseChange c).mul ≫ (G.baseChange c).hom =
      A.mul ≫ targetLiftMap b' c r ≫ (G.baseChange c).hom
    simp only [(G.baseChange c).mul_hom, targetLiftMap_over,
      ← Category.assoc, A.mul_hom]
    simp [pullback.map, Category.assoc, targetLiftMap]

 def targetLift : Readback A (G.baseChange c) b' (targetLiftMap b' c r) where
  over := targetLiftMap_over b' c r
  one := targetLift_one b' c r
  inv := targetLift_inv b' c r
  mul := targetLift_mul b' c r

end VasiuICM.TwoPatchGroupReflection.Readback
#print axioms VasiuICM.TwoPatchGroupReflection.Readback.targetLift
