import Mathlib.AlgebraicGeometry.Gluing

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
namespace VasiuICM

/-- Actual scheme morphisms glue uniquely over two opens when their genuine
restrictions to the intersection agree. No pointwise equality is used. -/
theorem existsUnique_scheme_morphism_of_two_open_cover
    {X Z : Scheme.{u}} (U V : X.Opens) (hcover : U ⊔ V = ⊤)
    (φU : U.toScheme ⟶ Z) (φV : V.toScheme ⟶ Z)
    (hUV : X.homOfLE (show U ⊓ V ≤ U from inf_le_left) ≫ φU =
      X.homOfLE (show U ⊓ V ≤ V from inf_le_right) ≫ φV) :
    ∃! φ : X ⟶ Z, U.ι ≫ φ = φU ∧ V.ι ≫ φ = φV := by
  classical
  let W : Bool → X.Opens := fun b => if b then V else U
  have hc : IsOpenCover W := by
    apply top_unique
    intro x _
    have hx : x ∈ U ⊔ V := by rw [hcover]; trivial
    rcases hx with hx | hx
    · exact Opens.mem_iSup.mpr ⟨false,hx⟩
    · exact Opens.mem_iSup.mpr ⟨true,hx⟩
  let C := X.openCoverOfIsOpenCover W hc
  let f : ∀ b : Bool, C.X b ⟶ Z := fun b => by
    cases b
    · exact φU
    · exact φV
  have hcompat : ∀ i j : Bool,
      pullback.fst (C.f i) (C.f j) ≫ f i = pullback.snd _ _ ≫ f j := by
    intro i j
    dsimp only [C,Scheme.openCoverOfIsOpenCover_f]
    rw [← cancel_epi (isPullback_opens_inf (W i) (W j)).isoPullback.hom]
    simp only [Category.assoc,IsPullback.isoPullback_hom_fst_assoc,
      IsPullback.isoPullback_hom_snd_assoc]
    cases i <;> cases j
    · rfl
    · exact hUV
    · have hh := congrArg (fun k =>
        X.homOfLE (show V ⊓ U ≤ U ⊓ V from (inf_comm V U).le) ≫ k) hUV
      simpa only [← Category.assoc,Scheme.homOfLE_homOfLE] using! hh.symm
    · rfl
  refine ⟨C.glueMorphisms f hcompat,?_,?_⟩
  · exact ⟨C.ι_glueMorphisms f hcompat false,C.ι_glueMorphisms f hcompat true⟩
  · intro ψ hψ
    apply C.hom_ext
    intro b
    cases b
    · exact hψ.1.trans (C.ι_glueMorphisms f hcompat false).symm
    · exact hψ.2.trans (C.ι_glueMorphisms f hcompat true).symm

end VasiuICM
#print axioms VasiuICM.existsUnique_scheme_morphism_of_two_open_cover
