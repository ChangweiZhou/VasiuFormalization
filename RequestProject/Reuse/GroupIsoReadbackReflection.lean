import RequestProject.Reuse.GenericCompatibleOperations

/-! Reflection from the exact common full group.
No gluing, extension, or geometric descent theorem is assumed here. -/
set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TwoPatchGroupReflection

structure Readback {S T : Scheme.{u}} (A : CommGroupSchemeOver S)
    (G : CommGroupSchemeOver T) (b : S ⟶ T) (q : A.carrier ⟶ G.carrier) where
  over : q ≫ G.hom = A.hom ≫ b
  one : b ≫ G.one = A.one ≫ q
  inv : q ≫ G.inv = A.inv ≫ q
  mul : pullback.map A.hom A.hom G.hom G.hom q q b over.symm over.symm ≫
    G.mul = A.mul ≫ q

variable {S T : Scheme.{u}} {A : CommGroupSchemeOver S}
  {G H : CommGroupSchemeOver T} {b : S ⟶ T}
  {qG : A.carrier ⟶ G.carrier} {qH : A.carrier ⟶ H.carrier}

 theorem map_over (rG : Readback A G b qG) (rH : Readback A H b qH)
    [Epi qG] (f : G.carrier ⟶ H.carrier) (hf : qG ≫ f = qH) :
    f ≫ H.hom = G.hom := by
  apply (cancel_epi qG).mp
  rw [← Category.assoc, hf, rH.over, rG.over]

 theorem map_one (rG : Readback A G b qG) (rH : Readback A H b qH)
    [Epi b] (f : G.carrier ⟶ H.carrier) (hf : qG ≫ f = qH) :
    G.one ≫ f = H.one := by
  apply (cancel_epi b).mp
  rw [← Category.assoc, rG.one, Category.assoc, hf, rH.one]

 theorem map_inv (rG : Readback A G b qG) (rH : Readback A H b qH)
    [Epi qG] (f : G.carrier ⟶ H.carrier) (hf : qG ≫ f = qH) :
    G.inv ≫ f = f ≫ H.inv := by
  apply (cancel_epi qG).mp
  rw [← Category.assoc, rG.inv, Category.assoc, hf,
    ← Category.assoc, hf, rH.inv]

 theorem pair_readback (rG : Readback A G b qG) (rH : Readback A H b qH)
    (f : G.carrier ⟶ H.carrier) (hf : qG ≫ f = qH)
    (hfo : f ≫ H.hom = G.hom) :
    pullback.map A.hom A.hom G.hom G.hom qG qG b rG.over.symm rG.over.symm ≫
      pullback.map G.hom G.hom H.hom H.hom f f (𝟙 T)
        (by simpa using! hfo.symm) (by simpa using! hfo.symm) =
    pullback.map A.hom A.hom H.hom H.hom qH qH b rH.over.symm rH.over.symm := by
  apply pullback.hom_ext <;> simp [pullback.map, Category.assoc, hf]

 theorem map_mul (rG : Readback A G b qG) (rH : Readback A H b qH)
    [Epi qG]
    [Epi (pullback.map A.hom A.hom G.hom G.hom qG qG b rG.over.symm rG.over.symm)]
    (f : G.carrier ⟶ H.carrier) (hf : qG ≫ f = qH) :
    G.mul ≫ f =
      pullback.map G.hom G.hom H.hom H.hom f f (𝟙 T)
        (by simpa using! (map_over rG rH f hf).symm)
        (by simpa using! (map_over rG rH f hf).symm) ≫ H.mul := by
  apply (cancel_epi (pullback.map A.hom A.hom G.hom G.hom
    qG qG b rG.over.symm rG.over.symm)).mp
  rw [← Category.assoc, rG.mul, Category.assoc, hf, ← Category.assoc,
    pair_readback rG rH f hf (map_over rG rH f hf), rH.mul]

 theorem inverse_of_readbacks [Epi qG]
    (f : G.carrier ⟶ H.carrier) (g : H.carrier ⟶ G.carrier)
    (hf : qG ≫ f = qH) (hg : qH ≫ g = qG) : f ≫ g = 𝟙 G.carrier := by
  apply (cancel_epi qG).mp
  rw [← Category.assoc, hf, hg, Category.comp_id]

 def carrierIso [Epi qG] [Epi qH]
    (f : G.carrier ⟶ H.carrier) (g : H.carrier ⟶ G.carrier)
    (hf : qG ≫ f = qH) (hg : qH ≫ g = qG) : G.carrier ≅ H.carrier where
  hom := f
  inv := g
  hom_inv_id := inverse_of_readbacks f g hf hg
  inv_hom_id := inverse_of_readbacks g f hg hf

/-- The returned iso has precisely the descended maps, and preserves all three
operations. The reverse operation readbacks follow from the same lemmas with
G and H swapped when the reverse canonical pair epimorphism is available. -/
 theorem exists_groupIso_readbacks
    (rG : Readback A G b qG) (rH : Readback A H b qH)
    [Epi b] [Epi qG] [Epi qH]
    [Epi (pullback.map A.hom A.hom G.hom G.hom qG qG b rG.over.symm rG.over.symm)]
    (f : G.carrier ⟶ H.carrier) (g : H.carrier ⟶ G.carrier)
    (hf : qG ≫ f = qH) (hg : qH ≫ g = qG) :
    ∃ e : G.carrier ≅ H.carrier,
      e.hom = f ∧ e.inv = g ∧
      ∃ ho : e.hom ≫ H.hom = G.hom,
      G.one ≫ e.hom = H.one ∧
      G.inv ≫ e.hom = e.hom ≫ H.inv ∧
      G.mul ≫ e.hom = pullback.map G.hom G.hom H.hom H.hom
        e.hom e.hom (𝟙 T) (by simpa using! ho.symm) (by simpa using! ho.symm) ≫ H.mul := by
  refine ⟨carrierIso f g hf hg, rfl, rfl, map_over rG rH f hf,
    map_one rG rH f hf, map_inv rG rH f hf, ?_⟩
  exact map_mul rG rH f hf

end VasiuICM.TwoPatchGroupReflection
#print axioms VasiuICM.TwoPatchGroupReflection.map_mul
#print axioms VasiuICM.TwoPatchGroupReflection.carrierIso
#print axioms VasiuICM.TwoPatchGroupReflection.exists_groupIso_readbacks
