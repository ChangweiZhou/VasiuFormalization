import RequestProject.Vasiu.CechH1RefinementDescent

/-!  Actual two-open patching of Cech
coboundaries on an arbitrary requested cover. The only global input is
literal surjectivity of the overlap difference; no hidden H1 assertion. -/
noncomputable section
universe u
open CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.SheafCoh
variable {X : TopCat.{u}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})

private lemma sub_swap {G : Type*} [AddCommGroup G] (a b x y : G)
    (h : a - b = x - y) : a - x = b - y := by
  calc
    a - x = (a - b) - (x - y) + (b - y) := by abel
    _ = b - y := by rw [h,sub_self,zero_add]

lemma sres_pair_glue {T U V : Opens X} (hU : U ≤ T) (hV : V ≤ T)
    (hcover : T ≤ U ⊔ V) (a : F.obj.obj (op U)) (b : F.obj.obj (op V))
    (hab : sres F inf_le_left a = sres F inf_le_right b) :
    ∃ z : F.obj.obj (op T), sres F hU z = a ∧ sres F hV z = b := by
  let C : Bool → Opens X := fun i => if i then V else U
  have hC (i : Bool) : C i ≤ T := by cases i <;> assumption
  have hc : T ≤ iSup C := by
    intro x hx
    rcases hcover hx with hx | hx
    · exact Opens.mem_iSup.mpr ⟨false,hx⟩
    · exact Opens.mem_iSup.mpr ⟨true,hx⟩
  let t (i : Bool) : F.obj.obj (op (C i)) := by cases i; exact a; exact b
  have ht : TopCat.Presheaf.IsCompatible F.obj C t := by
    intro i j
    cases i <;> cases j
    · rfl
    · exact hab
    · have h := congrArg (sres F (show V ⊓ U ≤ U ⊓ V from le_inf inf_le_right inf_le_left)) hab
      simpa only [sres_sres] using! h.symm
    · rfl
  obtain ⟨z,hz,_⟩ := (show TopCat.Sheaf AddCommGrpCat.{u} X from F).existsUnique_gluing'
    C T (fun i => homOfLE (hC i)) hc t ht
  exact ⟨z,hz false,hz true⟩

lemma sres_pair_ext {T U V : Opens X} (hU : U ≤ T) (hV : V ≤ T)
    (hcover : T ≤ U ⊔ V) (a b : F.obj.obj (op T))
    (ha : sres F hU a = sres F hU b) (hb : sres F hV a = sres F hV b) : a = b := by
  let C : Bool → Opens X := fun i => if i then V else U
  have hC (i : Bool) : C i ≤ T := by cases i <;> assumption
  have hc : T ≤ iSup C := by
    intro x hx
    rcases hcover hx with hx | hx
    · exact Opens.mem_iSup.mpr ⟨false,hx⟩
    · exact Opens.mem_iSup.mpr ⟨true,hx⟩
  apply (show TopCat.Sheaf AddCommGrpCat.{u} X from F).eq_of_locally_eq'
    C T (fun i => homOfLE (hC i)) hc a b
  intro i
  cases i
  · exact ha
  · exact hb

/-- Local cover solutions plus an actual overlap-difference splitting solve
all cocycles on the original cover, with its original indices unchanged. -/
theorem cechH1Trivial_of_two_open {ι : Type u} (W : ι → Opens X) (U V : Opens X)
    (hcover : iSup W = U ⊔ V)
    (hU : CechH1Trivial F (fun i => W i ⊓ U))
    (hV : CechH1Trivial F (fun i => W i ⊓ V))
    (hdiff : ∀ d : F.obj.obj (op (U ⊓ V)),
      ∃ (a : F.obj.obj (op U)) (b : F.obj.obj (op V)),
        sres F inf_le_left a - sres F inf_le_right b = d) :
    CechH1Trivial F W := by
  intro c hc
  have solve (O : Opens X) (hO : CechH1Trivial F (fun i => W i ⊓ O)) :
      ∃ b : ∀ i, F.obj.obj (op (W i ⊓ O)),
        ∀ i j (Z : Opens X) (hi : Z ≤ W i) (hj : Z ≤ W j) (hz : Z ≤ O),
          sres F (le_inf hj hz) (b j) - sres F (le_inf hi hz) (b i) =
            sres F (le_inf hi hj) (c i j) := by
    let WO := fun i => W i ⊓ O
    let co : ∀ i j, F.obj.obj (op (WO i ⊓ WO j)) := fun i j =>
      sres F (le_inf (inf_le_left.trans inf_le_left)
        (inf_le_right.trans inf_le_left)) (c i j)
    have hco : ∀ i j k,
        sres F (triple_le₁₂ WO i j k) (co i j) +
          sres F (triple_le₂₃ WO i j k) (co j k) =
        sres F (triple_le₁₃ WO i j k) (co i k) := by
      intro i j k
      simpa only [co,WO,sres_sres] using! cech_cocycle_on F W c hc i j k
        (WO i ⊓ WO j ⊓ WO k)
        ((inf_le_left.trans inf_le_left).trans inf_le_left)
        ((inf_le_left.trans inf_le_right).trans inf_le_left)
        (inf_le_right.trans inf_le_left)
    obtain ⟨b,hb⟩ := hO co hco
    refine ⟨b,?_⟩
    intro i j Z hi hj hz
    have h := congrArg (sres F (le_inf (le_inf hi hz) (le_inf hj hz))) (hb i j)
    simpa only [co,WO,map_sub,sres_sres] using! h.symm
  obtain ⟨bU,hbU⟩ := solve U hU
  obtain ⟨bV,hbV⟩ := solve V hV
  let Z := fun i => (U ⊓ V) ⊓ W i
  let d (i : ι) : F.obj.obj (op (Z i)) :=
    sres F (le_inf inf_le_right (inf_le_left.trans inf_le_left)) (bU i) -
      sres F (le_inf inf_le_right (inf_le_left.trans inf_le_right)) (bV i)
  have hd (i j : ι) : sres F inf_le_left (d i) = sres F inf_le_right (d j) := by
    let T := Z i ⊓ Z j
    have hi : T ≤ W i := inf_le_left.trans inf_le_right
    have hj : T ≤ W j := inf_le_right.trans inf_le_right
    have hu : T ≤ U := (inf_le_left.trans inf_le_left).trans inf_le_left
    have hv : T ≤ V := (inf_le_left.trans inf_le_left).trans inf_le_right
    have h := (hbU i j T hi hj hu).trans (hbV i j T hi hj hv).symm
    have h' := (sub_swap _ _ _ _ h).symm
    simpa only [d,Z,T,map_sub,sres_sres] using! h'
  have hZ : U ⊓ V ≤ iSup Z :=
    inter_iSup_cover W (U ⊓ V) (by rw [hcover]; exact inf_le_left.trans le_sup_left)
  obtain ⟨d0,hd0,_⟩ := (show TopCat.Sheaf AddCommGrpCat.{u} X from F).existsUnique_gluing'
    Z (U ⊓ V) (fun i => homOfLE inf_le_left) hZ d hd
  obtain ⟨a,b,hab⟩ := hdiff d0
  let tU (i : ι) := bU i - sres F inf_le_right a
  let tV (i : ι) := bV i - sres F inf_le_right b
  have ht (i : ι) : sres F inf_le_left (tU i) = sres F inf_le_right (tV i) := by
    let T := (W i ⊓ U) ⊓ (W i ⊓ V)
    have hi : T ≤ W i := inf_le_left.trans inf_le_left
    have hu : T ≤ U := inf_le_left.trans inf_le_right
    have hv : T ≤ V := inf_le_right.trans inf_le_right
    have hdi : sres F (show Z i ≤ U ⊓ V from inf_le_left) d0 = d i := hd0 i
    have hdread := congrArg (sres F (le_inf (le_inf hu hv) hi)) hdi
    have habread := congrArg (sres F (le_inf hu hv)) hab
    simp only [d,Z,T,map_sub,sres_sres] at hdread habread
    have h := sub_swap _ _ _ _ (hdread.symm.trans habread.symm)
    simpa only [tU,tV,map_sub,sres_sres] using! h
  have hWi (i : ι) : W i ≤ (W i ⊓ U) ⊔ (W i ⊓ V) := by
    rw [← inf_sup_left,← hcover]
    exact le_inf le_rfl (le_iSup W i)
  have hglue (i : ι) : ∃ z : F.obj.obj (op (W i)),
      sres F inf_le_left z = tU i ∧ sres F inf_le_left z = tV i :=
    sres_pair_glue F inf_le_left inf_le_left (hWi i) (tU i) (tV i) (ht i)
  choose bW hleft hright using hglue
  have readU (i : ι) (T : Opens X) (hi : T ≤ W i) (hu : T ≤ U) :
      sres F hi (bW i) = sres F (le_inf hi hu) (bU i) - sres F hu a := by
    have h := congrArg (sres F (le_inf hi hu)) (hleft i)
    simpa only [tU,map_sub,sres_sres] using! h
  have readV (i : ι) (T : Opens X) (hi : T ≤ W i) (hv : T ≤ V) :
      sres F hi (bW i) = sres F (le_inf hi hv) (bV i) - sres F hv b := by
    have h := congrArg (sres F (le_inf hi hv)) (hright i)
    simpa only [tV,map_sub,sres_sres] using! h
  refine ⟨bW,?_⟩
  intro i j
  apply sres_pair_ext F (U := (W i ⊓ W j) ⊓ U) (V := (W i ⊓ W j) ⊓ V)
    inf_le_left inf_le_left (by
      rw [← inf_sup_left,← hcover]
      exact le_inf le_rfl (inf_le_left.trans (le_iSup W i)))
  · simp only [map_sub,sres_sres]
    rw [readU j _ (inf_le_left.trans inf_le_right) inf_le_right,
      readU i _ (inf_le_left.trans inf_le_left) inf_le_right]
    have h := hbU i j ((W i ⊓ W j) ⊓ U)
      (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right
    rw [← h]
    abel
  · simp only [map_sub,sres_sres]
    rw [readV j _ (inf_le_left.trans inf_le_right) inf_le_right,
      readV i _ (inf_le_left.trans inf_le_left) inf_le_right]
    have h := hbV i j ((W i ⊓ W j) ⊓ V)
      (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right
    rw [← h]
    abel

end ArithCoh.SheafCoh
#print axioms ArithCoh.SheafCoh.cechH1Trivial_of_two_open
