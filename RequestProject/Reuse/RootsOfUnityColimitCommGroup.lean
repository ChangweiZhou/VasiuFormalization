import RequestProject.Reuse.RootsOfUnityUnderlyingSheafColimit

/-! Pointwise internal groups on the actual stage diagram and their left-exact colimit transport. -/
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped MonObj
namespace VasiuICM
variable (R : Type u) [CommRing R]

/-- Canonical Cartesian braiding on the unchanged sheaf diagram category. -/
instance rootsUnityDiagramBraided :
    BraidedCategory (ℕ ⥤ Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))) :=
  BraidedCategory.ofCartesianMonoidalCategory

private theorem rootsUnity_diagram_tensor_app
    {A B C D : ℕ ⥤ Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))}
    (f : A ⟶ B) (g : C ⟶ D) (r : ℕ) :
    (f ⊗ₘ g).app r = f.app r ⊗ₘ g.app r := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

private theorem rootsUnity_diagram_whiskerRight_app
    {A B : ℕ ⥤ Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))}
    (f : A ⟶ B) (C : ℕ ⥤ Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))) (r : ℕ) :
    (f ▷ C).app r = f.app r ▷ C.obj r := by
  rw [← tensorHom_id, rootsUnity_diagram_tensor_app]
  exact tensorHom_id _ _

private theorem rootsUnity_diagram_whiskerLeft_app
    (A : ℕ ⥤ Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)))
    {B C : ℕ ⥤ Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))}
    (f : B ⟶ C) (r : ℕ) :
    (A ◁ f).app r = A.obj r ◁ f.app r := by
  rw [← id_tensorHom, rootsUnity_diagram_tensor_app]
  exact id_tensorHom _ _

private theorem rootsUnity_diagram_lift_app
    {A B C : ℕ ⥤ Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))}
    (f : A ⟶ B) (g : A ⟶ C) (r : ℕ) :
    (CartesianMonoidalCategory.lift f g).app r =
      CartesianMonoidalCategory.lift (f.app r) (g.app r) := by
  apply CartesianMonoidalCategory.hom_ext
  · change (CartesianMonoidalCategory.lift f g).app r ≫ (fst B C).app r = _
    rw [← NatTrans.comp_app, lift_fst, CartesianMonoidalCategory.lift_fst]
  · change (CartesianMonoidalCategory.lift f g).app r ≫ (snd B C).app r = _
    rw [← NatTrans.comp_app, lift_snd, CartesianMonoidalCategory.lift_snd]

private theorem rootsUnity_diagram_braiding_app
    (A B : ℕ ⥤ Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))) (r : ℕ) :
    (β_ A B).hom.app r = (β_ (A.obj r) (B.obj r)).hom := by
  apply CartesianMonoidalCategory.hom_ext
  · change (β_ A B).hom.app r ≫ (fst B A).app r = _
    rw [← NatTrans.comp_app, braiding_hom_fst, braiding_hom_fst]
    rfl
  · change (β_ A B).hom.app r ≫ (snd B A).app r = _
    rw [← NatTrans.comp_app, braiding_hom_snd, braiding_hom_snd]
    rfl

/-- The pointwise group operations are the original stage operations, not a supplied structure. -/
def rootsUnityPrimePowerDiagramGrpObj (p : ℕ) [NeZero p] :
    GrpObj (rootsUnityPrimePowerUnderlyingDiagram R p) where
  one :=
    { app r := η[(rootsUnityCommGroupSheaf R (p ^ r)).X]
      naturality := by
        intro r s f
        let g : (rootsUnityCommGroupSheaf R (p ^ r)).X ⟶
            (rootsUnityCommGroupSheaf R (p ^ s)).X :=
          ((rootsUnityPrimePowerSheafDiagram R p).map f).hom.hom.hom
        haveI : IsMonHom g :=
          ((rootsUnityPrimePowerSheafDiagram R p).map f).hom.hom.isMonHom_hom
        simpa using! (IsMonHom.one_hom g).symm }
  mul :=
    { app r := μ[(rootsUnityCommGroupSheaf R (p ^ r)).X]
      naturality := by
        intro r s f
        let g : (rootsUnityCommGroupSheaf R (p ^ r)).X ⟶
            (rootsUnityCommGroupSheaf R (p ^ s)).X :=
          ((rootsUnityPrimePowerSheafDiagram R p).map f).hom.hom.hom
        haveI : IsMonHom g :=
          ((rootsUnityPrimePowerSheafDiagram R p).map f).hom.hom.isMonHom_hom
        simpa using! (IsMonHom.mul_hom g).symm }
  one_mul := by
    apply NatTrans.ext
    funext r
    simp only [NatTrans.comp_app, rootsUnity_diagram_whiskerRight_app, Functor.Monoidal.leftUnitor_hom_app]
    exact MonObj.one_mul (rootsUnityCommGroupSheaf R (p ^ r)).X
  mul_one := by
    apply NatTrans.ext
    funext r
    simp only [NatTrans.comp_app, rootsUnity_diagram_whiskerLeft_app, Functor.Monoidal.rightUnitor_hom_app]
    exact MonObj.mul_one (rootsUnityCommGroupSheaf R (p ^ r)).X
  mul_assoc := by
    apply NatTrans.ext
    funext r
    simp only [NatTrans.comp_app, rootsUnity_diagram_whiskerRight_app,
      rootsUnity_diagram_whiskerLeft_app,
      Functor.Monoidal.associator_hom_app]
    exact MonObj.mul_assoc (rootsUnityCommGroupSheaf R (p ^ r)).X
  inv :=
    { app r := ι[(rootsUnityCommGroupSheaf R (p ^ r)).X]
      naturality := by
        intro r s f
        let g : (rootsUnityCommGroupSheaf R (p ^ r)).X ⟶
            (rootsUnityCommGroupSheaf R (p ^ s)).X :=
          ((rootsUnityPrimePowerSheafDiagram R p).map f).hom.hom.hom
        haveI : IsMonHom g :=
          ((rootsUnityPrimePowerSheafDiagram R p).map f).hom.hom.isMonHom_hom
        exact (GrpObj.inv_hom g).symm }
  left_inv := by
    apply NatTrans.ext
    funext r
    simp only [NatTrans.comp_app, rootsUnity_diagram_lift_app, NatTrans.id_app]
    convert GrpObj.left_inv (rootsUnityCommGroupSheaf R (p ^ r)).X using 1 <;> rfl
  right_inv := by
    apply NatTrans.ext
    funext r
    simp only [NatTrans.comp_app, rootsUnity_diagram_lift_app, NatTrans.id_app]
    convert GrpObj.right_inv (rootsUnityCommGroupSheaf R (p ^ r)).X using 1 <;> rfl

/-- Commutativity is inherited componentwise from the fixed original stage groups. -/
theorem rootsUnityPrimePowerDiagram_comm (p : ℕ) [NeZero p] :
    letI := rootsUnityPrimePowerDiagramGrpObj R p
    IsCommMonObj (rootsUnityPrimePowerUnderlyingDiagram R p) := by
  letI := rootsUnityPrimePowerDiagramGrpObj R p
  refine ⟨?_⟩
  apply NatTrans.ext
  funext r
  simp only [NatTrans.comp_app, rootsUnity_diagram_braiding_app]
  exact IsCommMonObj.mul_comm (rootsUnityCommGroupSheaf R (p ^ r)).X

/-- The exact original underlying diagram, bundled as an internal commutative group. -/
def rootsUnityPrimePowerDiagramCommGroup (p : ℕ) [NeZero p] :
    CommGrp (ℕ ⥤ Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))) := by
  letI := rootsUnityPrimePowerDiagramGrpObj R p
  letI := rootsUnityPrimePowerDiagram_comm R p
  exact ⟨rootsUnityPrimePowerUnderlyingDiagram R p⟩

/-- The actual internal group on the underlying sheaf colimit, using its derived left exactness. -/
def rootsUnityPrimePowerColimitCommGroup (p : ℕ) [NeZero p] :
    CommGrp (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))) :=
  (Functor.mapCommGrpFunctor.obj (rootsUnityNatSheafColimitLeftExact R)).obj
    (rootsUnityPrimePowerDiagramCommGroup R p)

/-- The construction retains literally the previously constructed underlying sheaf colimit. -/
theorem rootsUnityPrimePowerColimitCommGroup_carrier (p : ℕ) [NeZero p] :
    (rootsUnityPrimePowerColimitCommGroup R p).X =
      rootsUnityPrimePowerUnderlyingColimit R p := rfl

/-- The diagram unit retains the native unit at each stage. -/
theorem rootsUnityPrimePowerDiagram_one_app (p : ℕ) [NeZero p] (r : ℕ) :
    η[(rootsUnityPrimePowerDiagramCommGroup R p).X].app r =
      η[(rootsUnityCommGroupSheaf R (p ^ r)).X] := rfl

/-- The diagram multiplication retains the native multiplication at each stage. -/
theorem rootsUnityPrimePowerDiagram_mul_app (p : ℕ) [NeZero p] (r : ℕ) :
    μ[(rootsUnityPrimePowerDiagramCommGroup R p).X].app r =
      μ[(rootsUnityCommGroupSheaf R (p ^ r)).X] := rfl

/-- The diagram inversion retains the native inversion at each stage. -/
theorem rootsUnityPrimePowerDiagram_inv_app (p : ℕ) [NeZero p] (r : ℕ) :
    ι[(rootsUnityPrimePowerDiagramCommGroup R p).X].app r =
      ι[(rootsUnityCommGroupSheaf R (p ^ r)).X] := rfl
end VasiuICM
