import RequestProject.Reuse.RootsOfUnityColimitStageHom

/-! The universal property of the actual prime-power colimit in internal commutative groups. -/
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped MonObj
namespace VasiuICM
variable (R : Type u) [CommRing R]

/-- The descent is the literal existing underlying sheaf-colimit descent. -/
def rootsUnityCommGroupColimitUnderlyingDesc (p : ℕ) [NeZero p]
    (c : Cocone (rootsUnityPrimePowerSheafDiagram R p)) :
    (rootsUnityPrimePowerColimitCommGroup R p).X ⟶ c.pt.X :=
  colimit.desc (rootsUnityPrimePowerUnderlyingDiagram R p)
    ((CommGrp.forget _).mapCocone c)

/-- The underlying descent factors every original stage inclusion. -/
theorem rootsUnityCommGroupColimitUnderlyingDesc_fac (p : ℕ) [NeZero p]
    (c : Cocone (rootsUnityPrimePowerSheafDiagram R p)) (r : ℕ) :
    rootsUnityPrimePowerColimitι R p r ≫ rootsUnityCommGroupColimitUnderlyingDesc R p c =
      (CommGrp.forget _).map (c.ι.app r) :=
  colimit.ι_desc ((CommGrp.forget _).mapCocone c) r

/-- Group compatibility of the actual descent follows from the stage laws and product comparison. -/
theorem rootsUnityCommGroupColimitUnderlyingDesc_isMonHom (p : ℕ) [NeZero p]
    (c : Cocone (rootsUnityPrimePowerSheafDiagram R p)) :
    IsMonHom (rootsUnityCommGroupColimitUnderlyingDesc R p c) := by
  let d : (rootsUnityPrimePowerColimitCommGroup R p).X ⟶ c.pt.X :=
    rootsUnityCommGroupColimitUnderlyingDesc R p c
  have hfac (r : ℕ) : rootsUnityPrimePowerColimitι R p r ≫ d =
      (c.ι.app r).hom.hom.hom := rootsUnityCommGroupColimitUnderlyingDesc_fac R p c r
  refine ⟨?_, ?_⟩
  · let i : (rootsUnityCommGroupSheaf R (p ^ 0)).X ⟶
        (rootsUnityPrimePowerColimitCommGroup R p).X := rootsUnityPrimePowerColimitι R p 0
    let a : (rootsUnityCommGroupSheaf R (p ^ 0)).X ⟶ c.pt.X :=
      (c.ι.app 0).hom.hom.hom
    haveI : IsMonHom i := rootsUnityPrimePowerColimitι_isMonHom R p 0
    haveI : IsMonHom a := (c.ι.app 0).hom.hom.isMonHom_hom
    change η[(rootsUnityPrimePowerColimitCommGroup R p).X] ≫ d = η[c.pt.X]
    rw [← IsMonHom.one_hom i, Category.assoc]
    change η[(rootsUnityCommGroupSheaf R (p ^ 0)).X] ≫
      (rootsUnityPrimePowerColimitι R p 0 ≫ d) = _
    rw [hfac 0]
    exact IsMonHom.one_hom a
  · let A := rootsUnityPrimePowerUnderlyingDiagram R p
    apply (cancel_epi (rootsUnityNatColimitProductIso R A A).hom).1
    apply colimit.hom_ext
    intro r
    let i : (rootsUnityCommGroupSheaf R (p ^ r)).X ⟶
        (rootsUnityPrimePowerColimitCommGroup R p).X := rootsUnityPrimePowerColimitι R p r
    let a : (rootsUnityCommGroupSheaf R (p ^ r)).X ⟶ c.pt.X :=
      (c.ι.app r).hom.hom.hom
    haveI : IsMonHom i := rootsUnityPrimePowerColimitι_isMonHom R p r
    haveI : IsMonHom a := (c.ι.app r).hom.hom.isMonHom_hom
    simp only [← Category.assoc, rootsUnityNatColimitProductIso_stage]
    change ((i ⊗ₘ i) ≫ μ[(rootsUnityPrimePowerColimitCommGroup R p).X]) ≫ d =
      ((i ⊗ₘ i) ≫ (d ⊗ₘ d)) ≫ μ[c.pt.X]
    rw [← IsMonHom.mul_hom i, tensorHom_comp_tensorHom, Category.assoc]
    have hi : i ≫ d = a := hfac r
    rw [hi]
    exact IsMonHom.mul_hom a

/-- The derived underlying descent bundled with its proved homomorphism property. -/
def rootsUnityCommGroupColimitDesc (p : ℕ) [NeZero p]
    (c : Cocone (rootsUnityPrimePowerSheafDiagram R p)) :
    rootsUnityPrimePowerColimitCommGroup R p ⟶ c.pt := by
  let d : (rootsUnityPrimePowerColimitCommGroup R p).X ⟶ c.pt.X :=
    rootsUnityCommGroupColimitUnderlyingDesc R p c
  letI : IsMonHom d := rootsUnityCommGroupColimitUnderlyingDesc_isMonHom R p c
  exact InducedCategory.homMk (Grp.homMk d)

/-- Bundling does not change the original underlying descent map. -/
theorem rootsUnityCommGroupColimitDesc_underlying (p : ℕ) [NeZero p]
    (c : Cocone (rootsUnityPrimePowerSheafDiagram R p)) :
    (CommGrp.forget _).map (rootsUnityCommGroupColimitDesc R p c) =
      rootsUnityCommGroupColimitUnderlyingDesc R p c := rfl

/-- The constructed cocone is an actual colimit in the unchanged internal group category. -/
def rootsUnityPrimePowerCommGroupIsColimit (p : ℕ) [NeZero p] :
    IsColimit (rootsUnityPrimePowerCommGroupCocone R p) where
  desc c := rootsUnityCommGroupColimitDesc R p c
  fac c r := by
    apply CommGrp.hom_ext
    exact rootsUnityCommGroupColimitUnderlyingDesc_fac R p c r
  uniq c m hm := by
    apply CommGrp.hom_ext
    apply colimit.hom_ext
    intro r
    have h := congrArg (fun f => (CommGrp.forget _).map f) (hm r)
    change rootsUnityPrimePowerColimitι R p r ≫ (CommGrp.forget _).map m = _
    exact h.trans (rootsUnityCommGroupColimitUnderlyingDesc_fac R p c r).symm
end VasiuICM
