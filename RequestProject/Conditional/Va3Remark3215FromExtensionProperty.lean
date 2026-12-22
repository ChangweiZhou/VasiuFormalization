import RequestProject.Conditional.Va3ComponentNormalization

/-!
# Va3 Remark 3.2.15 as a theorem of the extension property

Informal source references.

* `Va3_src/Va3_2003.tex`, Remark 3.2.14: at a compact level the generic
  finite-Shimura morphism is an open **and** closed immersion into the ambient
  generic Shimura variety.
* `Va3_src/Va3_2003.tex`, Remark 3.2.15: the generic open-and-closed immersion
  between two integral canonical models continues to an open-and-closed
  immersion of the *integral* models.
* `Va3_src/Va3_2003.tex`, 3.2.3 3) (the extension property) and 3.2.4
  (uniqueness of integral canonical models).
* `Va3_src/Va3_2003.tex`, Lemma 6.2.3, field `V`
  (`Va3Remark3215CompactLevelOpenClosed`): the clause whose content is
  Remark 3.2.15 applied to the constructed compact-level morphism.

## What is proved here

Remark 3.2.15 is **derived**, not assumed.  Let `φ : M_c ⟶ M_a` be a morphism
of integral models over `Spec O` (`φ ≫ f_a = f_c`) whose generic fibre `φ_K` is
an open and a closed immersion, and assume

* `N` — Va3's normal-flat generic-clopen extension theorem for the test class
  (already a field of Va3 6.2.3);
* generic-fibre density on healthy regular test schemes (already proved in the
  repository for the actual target test class);
* the extension property for `f_c` and for `f_a`, both healthy regular — i.e.
  both models are integral canonical models.

Then `φ` itself is an open immersion and a closed immersion
(`isOpenImmersion_of_generic_clopen`, `isClosedImmersion_of_generic_clopen`).

The argument is Vasiu's: the generic fibre of the ambient model decomposes as
`φ_K(M_{c,K}) ⊔ (complement)`; `N` extends that decomposition to a decomposition
`M_a = U ⊔ U'` into disjoint opens; density of the generic fibre forces `φ` to
land in `U`; the extension property of `f_c` produces a morphism `U ⟶ M_c`
backwards, and the uniqueness halves of the extension properties of `f_c` and
`f_a` show that the two are mutually inverse.  Hence `φ` is, up to an
isomorphism, the inclusion of the clopen piece `U`.
-/

noncomputable section

namespace VasiuICM
namespace ICMGeometry

open AlgebraicGeometry CategoryTheory Limits

/-! ## 1. Points of generic fibres -/

/-- **A point of the generic fibre lifts through a morphism of models whenever
its image does.**  The generic fibre square is an actual pullback square of
schemes (`isPullback_genericFibreMap`), and the underlying set of a pullback of
schemes surjects onto the set-theoretic fibre product. -/
theorem mem_range_genericFibreMap_of_mem_range
    {O : Type} [CommRing O] {M N : Scheme.{0}}
    {fM : M ⟶ baseScheme O} {fN : N ⟶ baseScheme O}
    (v : M ⟶ N) (hv : v ≫ fN = fM) (y : genericFibre fN) (x : M)
    (hx : (genericFibreProj fN).base y = v.base x) :
    y ∈ Set.range (genericFibreMap v hv).base := by
  have h := ICMGeometry.isPullback_genericFibreMap v hv
  obtain ⟨z, hz₁, -⟩ :=
    Scheme.Pullback.exists_preimage_pullback
      (f := genericFibreProj fN) (g := v) y x hx
  refine ⟨h.isoPullback.inv.base z, ?_⟩
  have hfst : h.isoPullback.inv ≫ genericFibreMap v hv =
      pullback.fst (genericFibreProj fN) v := h.isoPullback_inv_fst
  calc (genericFibreMap v hv).base (h.isoPullback.inv.base z)
      = (h.isoPullback.inv ≫ genericFibreMap v hv).base z := rfl
    _ = (pullback.fst (genericFibreProj fN) v).base z := by rw [hfst]
    _ = y := hz₁

/-! ## 2. The two-piece generic decomposition attached to `φ` -/

namespace Remark3215

variable {O : Type} [CommRing O] {T : HealthyRegularTestClass O}
  {Mc Ma : Scheme.{0}} {fc : Mc ⟶ baseScheme O} {fa : Ma ⟶ baseScheme O}
  (φ : Mc ⟶ Ma) (hφ : φ ≫ fa = fc)
  [hoi : IsOpenImmersion (genericFibreMap φ hφ)]
  [hci : IsClosedImmersion (genericFibreMap φ hφ)]

/-- The open complement of the generic image of `φ`, available because `φ_K` is
a closed immersion ([Va3, 3.2.14]). -/
def complementOpens : (genericFibre fa).Opens :=
  ⟨(Set.range (genericFibreMap φ hφ).base)ᶜ,
    (IsClosedImmersion.isClosedEmbedding
      (genericFibreMap φ hφ)).isClosed_range.isOpen_compl⟩

omit hoi in
theorem range_complementOpens_ι :
    Set.range (complementOpens φ hφ).ι.base =
      (Set.range (genericFibreMap φ hφ).base)ᶜ :=
  (complementOpens φ hφ).range_ι

/-- The two generic pieces: the generic fibre of the source model, and the
complement of its image. -/
def pieces : Bool → Scheme.{0} :=
  fun b => cond b (genericFibre fc) (complementOpens φ hφ : Scheme.{0})

/-- The two inclusions of the generic pieces into the ambient generic fibre. -/
def piecesMap : (b : Bool) → pieces φ hφ b ⟶ genericFibre fa
  | true => genericFibreMap φ hφ
  | false => (complementOpens φ hφ).ι

instance instIsOpenImmersionPiecesMap (b : Bool) :
    IsOpenImmersion (piecesMap φ hφ b) := by
  cases b with
  | false => exact inferInstanceAs (IsOpenImmersion (complementOpens φ hφ).ι)
  | true => exact hoi

/-- The ambient generic fibre, written as the disjoint union of the two generic
pieces. -/
def piecesDesc : (∐ pieces φ hφ) ⟶ genericFibre fa :=
  Limits.Sigma.desc (piecesMap φ hφ)

omit hoi in
@[reassoc]
theorem piecesDesc_ι_true :
    Limits.Sigma.ι (pieces φ hφ) true ≫ piecesDesc φ hφ =
      genericFibreMap φ hφ :=
  Limits.Sigma.ι_desc _ _

omit hoi in
@[reassoc]
theorem piecesDesc_ι_false :
    Limits.Sigma.ι (pieces φ hφ) false ≫ piecesDesc φ hφ =
      (complementOpens φ hφ).ι :=
  Limits.Sigma.ι_desc _ _

instance instIsIsoPiecesDesc : IsIso (piecesDesc φ hφ) := by
  haveI hopen : IsOpenImmersion (piecesDesc φ hφ) := by
    apply isOpenImmersion_sigmaDesc
    have haux : Disjoint (Set.range (piecesMap φ hφ true).base)
        (Set.range (piecesMap φ hφ false).base) := by
      show Disjoint (Set.range (genericFibreMap φ hφ).base)
        (Set.range (complementOpens φ hφ).ι.base)
      rw [range_complementOpens_ι]
      exact disjoint_compl_right
    intro i j hij
    cases i <;> cases j <;> simp only [ne_eq, not_true_eq_false] at hij ⊢
    · simpa [Function.onFun] using! haux.symm
    · simpa [Function.onFun] using! haux
  haveI hsurj : Surjective (piecesDesc φ hφ) := by
    apply Surjective.sigmaDesc_of_union_range_eq_univ
    rw [Set.eq_univ_iff_forall]
    intro y
    by_cases hy : y ∈ Set.range (genericFibreMap φ hφ).base
    · exact Set.mem_iUnion.2 ⟨true, hy⟩
    · refine Set.mem_iUnion.2 ⟨false, ?_⟩
      show y ∈ Set.range (complementOpens φ hφ).ι.base
      rw [range_complementOpens_ι]
      exact hy
  exact (isIso_iff_isOpenImmersion_and_surjective (piecesDesc φ hφ)).2
    ⟨hopen, hsurj⟩

/-- The generic clopen splitting of the ambient generic fibre. -/
def splitting : genericFibre fa ⟶ ∐ pieces φ hφ := inv (piecesDesc φ hφ)

@[reassoc (attr := simp)]
theorem splitting_piecesDesc :
    splitting φ hφ ≫ piecesDesc φ hφ = 𝟙 _ := by
  simp [splitting]

@[reassoc (attr := simp)]
theorem piecesDesc_splitting :
    piecesDesc φ hφ ≫ splitting φ hφ = 𝟙 _ := by
  simp [splitting]

/-- The structure morphisms of the two generic pieces over `Spec K`. -/
def piecesStruct (b : Bool) : pieces φ hφ b ⟶ genericBase O :=
  piecesMap φ hφ b ≫ genericFibreStruct fa

omit hoi in
theorem piecesStruct_true :
    piecesStruct φ hφ true = genericFibreStruct fc :=
  genericFibreMap_struct φ hφ

theorem splitting_desc_piecesStruct :
    splitting φ hφ ≫ Limits.Sigma.desc (piecesStruct φ hφ) =
      genericFibreStruct fa := by
  have h : Limits.Sigma.desc (piecesStruct φ hφ) =
      piecesDesc φ hφ ≫ genericFibreStruct fa := by
    refine Limits.Sigma.hom_ext _ _ fun b => ?_
    rw [Limits.Sigma.ι_desc, piecesDesc, Limits.Sigma.ι_desc_assoc]
    rfl
  rw [h, ← Category.assoc, splitting_piecesDesc, Category.id_comp]

/-! ## 3. The integral clopen decomposition supplied by Va3's field `N` -/

variable (N : NormalFlatGenericClopenExtensionTheorem T)
  (haH : T.IsHealthyRegular fa)

/-- The integral clopen decomposition of the ambient model extending the generic
one, supplied by Va3's normal-flat generic-clopen extension theorem. -/
def ambientOpens : Bool → Ma.Opens :=
  N.opens fa haH (pieces φ hφ) (splitting φ hφ)

theorem ambientOpens_cover (x : Ma) :
    ∃ b, x ∈ ambientOpens φ hφ N haH b :=
  (N.opens_cover fa haH (pieces φ hφ) (splitting φ hφ)).exists_mem x

theorem ambientOpens_disjoint :
    Disjoint ((ambientOpens φ hφ N haH true : Ma.Opens) : Set Ma)
      ((ambientOpens φ hφ N haH false : Ma.Opens) : Set Ma) := by
  have h := N.opens_pairwise fa haH (pieces φ hφ) (splitting φ hφ)
    (show (true : Bool) ≠ false by decide)
  simpa [← TopologicalSpace.Opens.coe_disjoint] using! h

theorem ambientOpens_true_eq_compl :
    ((ambientOpens φ hφ N haH true : Ma.Opens) : Set Ma) =
      ((ambientOpens φ hφ N haH false : Ma.Opens) : Set Ma)ᶜ := by
  ext x
  constructor
  · intro hx
    exact Set.disjoint_left.mp (ambientOpens_disjoint φ hφ N haH) hx
  · intro hx
    obtain ⟨b, hb⟩ := ambientOpens_cover φ hφ N haH x
    cases b with
    | true => exact hb
    | false => exact absurd hb hx

theorem isClosed_ambientOpens_true :
    IsClosed ((ambientOpens φ hφ N haH true : Ma.Opens) : Set Ma) := by
  rw [ambientOpens_true_eq_compl]
  exact (ambientOpens φ hφ N haH false).isOpen.isClosed_compl

theorem isClosed_range_ambientOpens_true_ι :
    IsClosed (Set.range (ambientOpens φ hφ N haH true).ι.base) := by
  rw [(ambientOpens φ hφ N haH true).range_ι]
  exact isClosed_ambientOpens_true φ hφ N haH

/-! ## 4. The image of `φ` lies in the selected clopen piece -/

theorem generic_image_mem_ambientOpens_true (xi : genericFibre fc) :
    (genericFibreProj fa).base ((genericFibreMap φ hφ).base xi) ∈
      ambientOpens φ hφ N haH true := by
  set y : genericFibre fa := (genericFibreMap φ hφ).base xi with hy
  obtain ⟨b, hb⟩ := ambientOpens_cover φ hφ N haH ((genericFibreProj fa).base y)
  cases b with
  | true => exact hb
  | false =>
      exfalso
      have hmem : y ∈ Set.range
          (genericFibreMap (ambientOpens φ hφ N haH false).ι rfl).base :=
        mem_range_genericFibreMap_of_mem_range _ rfl y
          ⟨(genericFibreProj fa).base y, hb⟩ rfl
      obtain ⟨eta, heta⟩ := hmem
      have hrange := N.generic_range fa haH (pieces φ hφ) (splitting φ hφ) false
      have hfalse : (splitting φ hφ).base y ∈
          Set.range (Limits.Sigma.ι (pieces φ hφ) false).base := by
        have hcomp : (genericFibreMap (ambientOpens φ hφ N haH false).ι rfl ≫
            splitting φ hφ).base eta = (splitting φ hφ).base y := by
          simp only [Scheme.Hom.comp_apply, heta]
        exact hcomp ▸ hrange ⟨eta, rfl⟩
      have htrue : (splitting φ hφ).base y =
          (Limits.Sigma.ι (pieces φ hφ) true).base xi := by
        have hiso : (piecesDesc φ hφ).base
            ((Limits.Sigma.ι (pieces φ hφ) true).base xi) = y := by
          rw [show (piecesDesc φ hφ).base
              ((Limits.Sigma.ι (pieces φ hφ) true).base xi) =
            (Limits.Sigma.ι (pieces φ hφ) true ≫ piecesDesc φ hφ).base xi from rfl,
            piecesDesc_ι_true]
          exact hy.symm
        rw [← hiso,
          show (splitting φ hφ).base ((piecesDesc φ hφ).base
              ((Limits.Sigma.ι (pieces φ hφ) true).base xi)) =
            (piecesDesc φ hφ ≫ splitting φ hφ).base
              ((Limits.Sigma.ι (pieces φ hφ) true).base xi) from rfl,
          piecesDesc_splitting]
        rfl
      obtain ⟨zeta, hzeta⟩ := hfalse
      have hcontra : (complementOpens φ hφ).ι.base zeta =
          (genericFibreMap φ hφ).base xi := by
        have h1 : (Limits.Sigma.ι (pieces φ hφ) false ≫ piecesDesc φ hφ).base zeta =
            (Limits.Sigma.ι (pieces φ hφ) true ≫ piecesDesc φ hφ).base xi := by
          show (piecesDesc φ hφ).base ((Limits.Sigma.ι (pieces φ hφ) false).base zeta) =
            (piecesDesc φ hφ).base ((Limits.Sigma.ι (pieces φ hφ) true).base xi)
          rw [hzeta, ← htrue]
        rwa [piecesDesc_ι_false, piecesDesc_ι_true] at h1
      have hmem2 : (genericFibreMap φ hφ).base xi ∈
          Set.range (complementOpens φ hφ).ι.base := ⟨zeta, hcontra⟩
      rw [range_complementOpens_ι] at hmem2
      exact hmem2 ⟨xi, rfl⟩

theorem range_subset_ambientOpens_true
    (genericDense : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O),
      T.IsHealthyRegular fY → DenseRange (genericFibreProj fY).base)
    (hcH : T.IsHealthyRegular fc) :
    Set.range φ.base ⊆ Set.range (ambientOpens φ hφ N haH true).ι.base := by
  apply range_subset_closed_of_denseRange (genericDense fc hcH) φ.continuous
    (isClosed_range_ambientOpens_true_ι φ hφ N haH)
  rintro _ ⟨xi, rfl⟩
  rw [(ambientOpens φ hφ N haH true).range_ι]
  show φ.base ((genericFibreProj fc).base xi) ∈
    ((ambientOpens φ hφ N haH true : Ma.Opens) : Set Ma)
  have hcomm : φ.base ((genericFibreProj fc).base xi) =
      (genericFibreProj fa).base ((genericFibreMap φ hφ).base xi) := by
    have := genericFibreMap_proj φ hφ
    calc φ.base ((genericFibreProj fc).base xi)
        = (genericFibreProj fc ≫ φ).base xi := rfl
      _ = (genericFibreMap φ hφ ≫ genericFibreProj fa).base xi := by rw [this]
      _ = (genericFibreProj fa).base ((genericFibreMap φ hφ).base xi) := rfl
  rw [hcomm]
  exact generic_image_mem_ambientOpens_true φ hφ N haH xi

/-! ## 5. The morphism is the inclusion of the clopen piece -/

variable (genericDense : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O),
    T.IsHealthyRegular fY → DenseRange (genericFibreProj fY).base)
  (hcH : T.IsHealthyRegular fc)

/-- The factorization of `φ` through the selected clopen piece of the ambient
model. -/
def pieceLift : Mc ⟶ (ambientOpens φ hφ N haH true : Scheme.{0}) :=
  IsOpenImmersion.lift (ambientOpens φ hφ N haH true).ι φ
    (range_subset_ambientOpens_true φ hφ N haH genericDense hcH)

theorem pieceLift_fac :
    pieceLift φ hφ N haH genericDense hcH ≫
        (ambientOpens φ hφ N haH true).ι = φ :=
  IsOpenImmersion.lift_fac _ _ _

theorem pieceLift_over :
    pieceLift φ hφ N haH genericDense hcH ≫
        ((ambientOpens φ hφ N haH true).ι ≫ fa) = fc := by
  rw [← Category.assoc, pieceLift_fac, hφ]

/-- The generic comparison morphism of the selected clopen piece, produced by
Va3's clopen extension theorem. -/
def uPiece : genericFibre ((ambientOpens φ hφ N haH true).ι ≫ fa) ⟶
    genericFibre fc :=
  N.genericPieceMap fa haH (pieces φ hφ) (splitting φ hφ) true

theorem uPiece_struct :
    uPiece φ hφ N haH ≫ genericFibreStruct fc =
      genericFibreStruct ((ambientOpens φ hφ N haH true).ι ≫ fa) := by
  have h := N.genericPieceMap_over fa haH (pieces φ hφ) (piecesStruct φ hφ)
    (splitting φ hφ) (splitting_desc_piecesStruct φ hφ) true
  rwa [piecesStruct_true] at h

theorem uPiece_comp_generic :
    uPiece φ hφ N haH ≫ genericFibreMap φ hφ =
      genericFibreMap (ambientOpens φ hφ N haH true).ι rfl := by
  have h := N.genericPieceMap_sigma_ι fa haH (pieces φ hφ) (splitting φ hφ) true
  have h2 := congrArg (fun z => z ≫ piecesDesc φ hφ) h
  simp only [Category.assoc, piecesDesc_ι_true, splitting_piecesDesc,
    Category.comp_id] at h2
  exact h2

/-- **Va3 Remark 3.2.15, the key step**: the factorization of `φ` through the
selected clopen piece is an isomorphism.  Both directions are produced by the
extension property, and their composites are the identity by the uniqueness
halves of the two extension properties. -/
theorem isIso_pieceLift (hc : HasExtensionProperty T fc)
    (ha : HasExtensionProperty T fa) :
    IsIso (pieceLift φ hφ N haH genericDense hcH) := by
  set L := pieceLift φ hφ N haH genericDense hcH with hLdef
  have hLfac : L ≫ (ambientOpens φ hφ N haH true).ι = φ :=
    pieceLift_fac φ hφ N haH genericDense hcH
  have hLover : L ≫ ((ambientOpens φ hφ N haH true).ι ≫ fa) = fc :=
    pieceLift_over φ hφ N haH genericDense hcH
  have hUH : T.IsHealthyRegular ((ambientOpens φ hφ N haH true).ι ≫ fa) :=
    N.opens_healthy fa haH (pieces φ hφ) (splitting φ hφ) true
  obtain ⟨psi, hpsi, hpsigen⟩ :=
    hc.exists_extension ((ambientOpens φ hφ N haH true).ι ≫ fa) hUH
      (uPiece φ hφ N haH) (uPiece_struct φ hφ N haH)
  have hkey : uPiece φ hφ N haH ≫ genericFibreMap φ hφ =
      genericFibreMap (ambientOpens φ hφ N haH true).ι rfl :=
    uPiece_comp_generic φ hφ N haH
  have h1 : L ≫ psi = 𝟙 Mc := by
    refine hc.hom_ext hcH (by rw [Category.assoc, hpsi]; exact hLover)
      (Category.id_comp fc) ?_
    rw [genericFibreMap_comp L hLover psi hpsi, hpsigen, genericFibreMap_id]
    apply (cancel_mono (genericFibreMap φ hφ)).mp
    rw [Category.assoc, hkey, Category.id_comp,
      ← genericFibreMap_comp L hLover (ambientOpens φ hφ N haH true).ι rfl]
    exact genericFibreMap_congr _ _ hLfac
  have h2 : psi ≫ L = 𝟙 (ambientOpens φ hφ N haH true : Scheme.{0}) := by
    apply (cancel_mono (ambientOpens φ hφ N haH true).ι).mp
    rw [Category.assoc, hLfac, Category.id_comp]
    refine ha.hom_ext hUH (by rw [Category.assoc, hφ]; exact hpsi) rfl ?_
    rw [genericFibreMap_comp psi hpsi φ hφ, hpsigen, hkey]
  exact ⟨psi, h1, h2⟩

include hφ N haH genericDense hcH in
/-- **Va3 Remark 3.2.15 (open immersion).**  A morphism of integral canonical
models which is an open and closed immersion on generic fibres is an open
immersion. -/
theorem isOpenImmersion_of_generic_clopen (hc : HasExtensionProperty T fc)
    (ha : HasExtensionProperty T fa) : IsOpenImmersion φ := by
  haveI := isIso_pieceLift φ hφ N haH genericDense hcH hc ha
  have h : IsOpenImmersion (pieceLift φ hφ N haH genericDense hcH ≫
      (ambientOpens φ hφ N haH true).ι) := inferInstance
  rwa [pieceLift_fac] at h

include hφ N haH genericDense hcH in
/-- **Va3 Remark 3.2.15 (closed immersion).**  The same morphism is a closed
immersion, because the clopen piece it identifies with is closed. -/
theorem isClosedImmersion_of_generic_clopen (hc : HasExtensionProperty T fc)
    (ha : HasExtensionProperty T fa) : IsClosedImmersion φ := by
  haveI := isIso_pieceLift φ hφ N haH genericDense hcH hc ha
  haveI hci' : IsClosedImmersion (ambientOpens φ hφ N haH true).ι :=
    IsClosedImmersion.of_isPreimmersion _
      (isClosed_range_ambientOpens_true_ι φ hφ N haH)
  have h : IsClosedImmersion (pieceLift φ hφ N haH genericDense hcH ≫
      (ambientOpens φ hφ N haH true).ι) := inferInstance
  rwa [pieceLift_fac] at h

end Remark3215

end ICMGeometry
end VasiuICM

/-! ## Soundness check -/

#print axioms VasiuICM.ICMGeometry.mem_range_genericFibreMap_of_mem_range
#print axioms VasiuICM.ICMGeometry.Remark3215.isIso_pieceLift
#print axioms VasiuICM.ICMGeometry.Remark3215.isOpenImmersion_of_generic_clopen
#print axioms VasiuICM.ICMGeometry.Remark3215.isClosedImmersion_of_generic_clopen
