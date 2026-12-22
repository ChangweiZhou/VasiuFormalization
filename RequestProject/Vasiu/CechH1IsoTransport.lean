import RequestProject.Vasiu.AffineH1CechCriterion

/-! Actual Cech cocycle solutions transport
along a sheaf isomorphism by applying its components and their inverses. -/
noncomputable section
universe u
open CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.SheafCoh
variable {X : TopCat.{u}}
    {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}

theorem cechH1Trivial_of_iso (e : F ≅ G) {ι : Type u}
    (W : ι → Opens X) (hG : CechH1Trivial G W) : CechH1Trivial F W := by
  intro c hc
  let d : ∀ i j, G.val.obj (op (W i ⊓ W j)) :=
    fun i j => e.hom.val.app (op (W i ⊓ W j)) (c i j)
  have hd : ∀ i j k,
      sres G (triple_le₁₂ W i j k) (d i j) +
      sres G (triple_le₂₃ W i j k) (d j k) =
      sres G (triple_le₁₃ W i j k) (d i k) := by
    intro i j k
    have h := congrArg (e.hom.val.app (op (W i ⊓ W j ⊓ W k))) (hc i j k)
    simpa only [map_add,sres_naturality,d] using! h
  obtain ⟨b,hb⟩ := hG d hd
  let a : ∀ i, F.val.obj (op (W i)) := fun i => e.inv.val.app (op (W i)) (b i)
  have hinv (U : Opens X) (x : F.val.obj (op U)) :
      e.inv.val.app (op U) (e.hom.val.app (op U) x) = x :=
    Iso.hom_inv_id_apply (((sheafToPresheaf _ _).mapIso e).app (op U)) x
  refine ⟨a,?_⟩
  intro i j
  calc
    c i j = e.inv.val.app (op (W i ⊓ W j)) (d i j) := (hinv _ _).symm
    _ = e.inv.val.app (op (W i ⊓ W j))
        (sres G inf_le_right (b j) - sres G inf_le_left (b i)) := congrArg _ (hb i j)
    _ = sres F inf_le_right (a j) - sres F inf_le_left (a i) := by
      rw [map_sub,sres_naturality,sres_naturality]

end ArithCoh.SheafCoh
#print axioms ArithCoh.SheafCoh.cechH1Trivial_of_iso
