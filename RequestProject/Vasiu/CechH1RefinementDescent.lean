import RequestProject.Vasiu.AffineH1CechCriterion

/-! Descend an actual Cech cocycle solution
from a covering refinement. Corrected sections b_a+c_(r(a),i) are glued;
no false assumption that pieces assigned to i cover W_i is made. -/
noncomputable section
universe u
open CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.SheafCoh
variable {X : TopCat.{u}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    {ι κ : Type u} (W : ι → Opens X)

/-- A cocycle equation can be read on any subordinate open. -/
lemma cech_cocycle_on
    (c : ∀ i j, F.obj.obj (op (W i ⊓ W j)))
    (hc : ∀ i j k, sres F (triple_le₁₂ W i j k) (c i j) +
      sres F (triple_le₂₃ W i j k) (c j k) =
      sres F (triple_le₁₃ W i j k) (c i k))
    (i j k : ι) (Z : Opens X) (hi : Z ≤ W i) (hj : Z ≤ W j) (hk : Z ≤ W k) :
    sres F (le_inf hi hj) (c i j) + sres F (le_inf hj hk) (c j k) =
      sres F (le_inf hi hk) (c i k) := by
  have h := congrArg (sres F (le_inf (le_inf hi hj) hk)) (hc i j k)
  simpa only [map_add,sres_sres] using! h

lemma inter_iSup_cover (V : κ → Opens X) (Z : Opens X) (hZ : Z ≤ iSup V) :
    Z ≤ ⨆ a, Z ⊓ V a := by
  intro x hx
  obtain ⟨a,ha⟩ := Opens.mem_iSup.mp (hZ hx)
  exact Opens.mem_iSup.mpr ⟨a,hx,ha⟩

/-- Actual cocycle coboundaries descend through a covering refinement. -/
theorem cechH1Trivial_of_refinement (V : κ → Opens X) (r : κ → ι)
    (href : ∀ a, V a ≤ W (r a)) (hcover : ∀ i, W i ≤ iSup V)
    (hV : CechH1Trivial F V) : CechH1Trivial F W := by
  intro c hc
  let cr : ∀ a b, F.obj.obj (op (V a ⊓ V b)) := fun a b =>
    sres F (le_inf (inf_le_left.trans (href a)) (inf_le_right.trans (href b)))
      (c (r a) (r b))
  have hcr : ∀ a b d,
      sres F (triple_le₁₂ V a b d) (cr a b) +
        sres F (triple_le₂₃ V a b d) (cr b d) =
      sres F (triple_le₁₃ V a b d) (cr a d) := by
    intro a b d
    simpa only [cr,sres_sres] using!
      cech_cocycle_on F W c hc (r a) (r b) (r d) (V a ⊓ V b ⊓ V d)
        ((inf_le_left.trans inf_le_left).trans (href a))
        ((inf_le_left.trans inf_le_right).trans (href b)) (inf_le_right.trans (href d))
  obtain ⟨b,hb⟩ := hV cr hcr
  let t (i : ι) (a : κ) : F.obj.obj (op (W i ⊓ V a)) :=
    sres F inf_le_right (b a) +
      sres F (le_inf (inf_le_right.trans (href a)) inf_le_left) (c (r a) i)
  have ht (i : ι) (a d : κ) :
      sres F inf_le_left (t i a) = sres F inf_le_right (t i d) := by
    let Z := (W i ⊓ V a) ⊓ (W i ⊓ V d)
    have hi : Z ≤ W i := inf_le_left.trans inf_le_left
    have ha : Z ≤ V a := inf_le_left.trans inf_le_right
    have hd : Z ≤ V d := inf_le_right.trans inf_le_right
    have hbad := congrArg (sres F (le_inf ha hd)) (hb a d)
    simp only [cr,map_sub,sres_sres] at hbad
    have htri := cech_cocycle_on F W c hc (r a) (r d) i Z
      (ha.trans (href a)) (hd.trans (href d)) hi
    simp only [t,map_add,sres_sres]
    change sres F ha (b a) +
        sres F (le_inf (ha.trans (href a)) hi) (c (r a) i) =
      sres F hd (b d) +
        sres F (le_inf (hd.trans (href d)) hi) (c (r d) i)
    rw [← htri,hbad]
    abel
  have hglue (i : ι) : ∃ s : F.obj.obj (op (W i)), ∀ a,
      sres F inf_le_left s = t i a := by
    obtain ⟨s,hs,_⟩ := (show TopCat.Sheaf AddCommGrpCat.{u} X from F).existsUnique_gluing'
      (fun a => W i ⊓ V a) (W i) (fun a => homOfLE inf_le_left)
      (inter_iSup_cover V (W i) (hcover i)) (t i) (ht i)
    exact ⟨s,hs⟩
  choose bW hbW using hglue
  have hread (i : ι) (a : κ) (Z : Opens X) (hi : Z ≤ W i) (ha : Z ≤ V a) :
      sres F hi (bW i) = sres F ha (b a) +
        sres F (le_inf (ha.trans (href a)) hi) (c (r a) i) := by
    have h := congrArg (sres F (le_inf hi ha)) (hbW i a)
    simpa only [t,map_add,sres_sres] using! h
  refine ⟨bW,?_⟩
  intro i j
  let Zij := W i ⊓ W j
  apply (show TopCat.Sheaf AddCommGrpCat.{u} X from F).eq_of_locally_eq'
    (fun a => Zij ⊓ V a) Zij (fun a => homOfLE inf_le_left)
    (inter_iSup_cover V Zij (inf_le_left.trans (hcover i)))
  intro a
  change sres F inf_le_left (c i j) =
    sres F inf_le_left
      (sres F inf_le_right (bW j) - sres F inf_le_left (bW i))
  rw [map_sub,sres_sres,sres_sres]
  rw [hread j a (Zij ⊓ V a) (inf_le_left.trans inf_le_right) inf_le_right,
    hread i a (Zij ⊓ V a) (inf_le_left.trans inf_le_left) inf_le_right]
  have htri := cech_cocycle_on F W c hc (r a) i j (Zij ⊓ V a)
    (inf_le_right.trans (href a)) (inf_le_left.trans inf_le_left)
    (inf_le_left.trans inf_le_right)
  rw [← htri]
  abel


/-- The local refinement property solves cocycles on the requested original cover. -/
theorem cechH1Trivial_of_cechRefinable (U : Opens X)
    (hF : CechRefinable F U) (hWU : ∀ i, W i ≤ U)
    (hcover : U ≤ iSup W) : CechH1Trivial F W := by
  classical
  obtain ⟨κ,V,hV,hcov,hcech⟩ := hF (fun Z => ∃ i, Z = W i) (by
    intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (hcover hx)
    exact ⟨W i,hWU i,⟨i,rfl⟩,hi⟩)
  have href : ∀ a, ∃ i, V a ≤ W i := by
    intro a
    obtain ⟨Z,⟨i,rfl⟩,hi⟩ := (hV a).2
    exact ⟨i,hi⟩
  choose r hr using href
  apply cechH1Trivial_of_refinement F W V r hr _ hcech
  intro i x hx
  obtain ⟨a,ha⟩ := hcov x (hWU i hx)
  exact Opens.mem_iSup.mpr ⟨a,ha⟩

end ArithCoh.SheafCoh
#print axioms ArithCoh.SheafCoh.cechH1Trivial_of_refinement
#print axioms ArithCoh.SheafCoh.cechH1Trivial_of_cechRefinable
