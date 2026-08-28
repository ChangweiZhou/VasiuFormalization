import RequestProject.Crystalline.VectorGroupModuleBaseChange

/-!
# The source-facing class of vector groups (round M-CRYS 6D, §7)

Informal source references.

* B. Mazur and W. Messing, *Universal extensions and one dimensional
  crystalline cohomology*, LNM 370, Ch. I §1: a vector group is the group
  scheme `V(M)` attached to a (finite locally free) `O_S`-module `M`, *together
  with its `O_S`-module structure*; its isomorphisms are the `O_S`-linear ones.
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264,
  Ch. I §1.

## Why this file exists

`VasiuICM.IsVectorGroup` (round M-CRYS 6C,
`RequestProject/Crystalline/VectorGroupPredicate.lean`) only says that the
underlying **group scheme** is isomorphic to `V(O_S^n)`.  That forgets the
module structure: by
`RequestProject/Crystalline/VectorGroupFrobeniusTest.lean` an isomorphism of
group schemes between vector groups need not be `O_S`-linear.  The predicates
below are the source-facing ones: the comparison isomorphism is required to be
an actual isomorphism of `O_S`-module objects.

* `VasiuICM.IsLinearVectorGroup` — global (finite free) version;
* `VasiuICM.IsLinearVectorGroupLocally` — Zariski-local (finite locally free)
  version;
* `VasiuICM.IsLinearVectorGroup.isVectorGroup` — the source notion implies the
  old group-only notion.  There is **no** implication in the other direction.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AffineSpace

noncomputable section

namespace VasiuICM

variable {S T : Scheme.{u}}

/-! ## 1. Forgetting the linearity -/

/-- The underlying isomorphism of group schemes of a linear isomorphism of
vector groups.  There is no map in the other direction. -/
def LinearVectorGroupIsoOver.toGroupSchemeIsoOver {V W : VectorGroupSchemeOver S}
    (e : LinearVectorGroupIsoOver V W) :
    GroupSchemeIsoOver V.toCommGroupSchemeOver W.toCommGroupSchemeOver where
  toGroupSchemeHomOver := e.toGroupSchemeHomOver
  isIso_toHom := e.isIso_toHom

/-! ## 2. The standard vector group is compatible with base change, linearly -/

namespace VectorGroup

variable {n : Type u}

/-- The scalar multiplication of `V(O_T^n)` is compatible with the base-change
morphism `𝔸(n; T) ⟶ 𝔸(n; S)`. -/
lemma lift_scalarMul_comp_map {X : Scheme.{u}} (g : T ⟶ S) (a : X ⟶ 𝔸(lineIdx.{u}; T))
    (x : X ⟶ 𝔸(n; T)) (h : a ≫ proj lineIdx.{u} T = x ≫ proj n T) :
    (pullback.lift a x h ≫ scalarMul n T) ≫ AffineSpace.map n g
      = pullback.lift (a ≫ AffineSpace.map lineIdx.{u} g) (x ≫ AffineSpace.map n g)
          (by rw [Category.assoc, Category.assoc, AffineSpace.map_over,
            AffineSpace.map_over, ← Category.assoc, ← Category.assoc, h])
        ≫ scalarMul n S := by
  refine hom_ext ?_ ?_
  · simp only [Category.assoc, AffineSpace.map_over, lift_scalarMul_proj_assoc]
    conv_rhs => rw [← Category.assoc, lift_scalarMul_proj, Category.assoc,
      AffineSpace.map_over]
  · intro i
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord,
      coord_lift_scalarMul, coord_lift_scalarMul, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      AffineSpace.map_appTop_coord, AffineSpace.map_appTop_coord]

/-- **`V(O_T^n)` is the base change of `V(O_S^n)` as a vector group**, i.e. by
an actual **linear** isomorphism of `O_T`-module objects (round M-CRYS 6D, §7).
The group-scheme statement is `VasiuICM.VectorGroup.baseChangeIso`. -/
def stdBaseChangeLinearIso (n : Type u) (g : T ⟶ S) :
    LinearVectorGroupIsoOver (stdVectorGroup n T) ((stdVectorGroup n S).baseChange g) where
  toLinearVectorGroupHomOver :=
    LinearVectorGroupHomOver.ofPtSmul (baseChangeIso n g).toGroupSchemeHomOver (by
      intro X a x hax
      have hfst : (baseChangeIso n g).toHom
            ≫ pullback.fst (stdVectorGroup n S).toCommGroupSchemeOver.hom g
          = AffineSpace.map n g :=
        (AffineSpace.isPullback_map (n := n) g).isoPullback_hom_fst
      have hsnd : (baseChangeIso n g).toHom
            ≫ pullback.snd (stdVectorGroup n S).toCommGroupSchemeOver.hom g = proj n T :=
        (AffineSpace.isPullback_map (n := n) g).isoPullback_hom_snd
      simp only [VectorGroupSchemeOver.baseChange_action]
      refine bcHomExt ?_ ?_
      · rw [Category.assoc, hfst, ScalarActionData.baseChange_ptSmul_comp_fst]
        show (pullback.lift a x hax ≫ scalarMul n T) ≫ AffineSpace.map n g
          = pullback.lift (a ≫ AffineSpace.map lineIdx.{u} g)
              (x ≫ (baseChangeIso n g).toHom ≫ pullback.fst (proj n S) g) _
            ≫ scalarMul n S
        have hfst' : (baseChangeIso n g).toHom ≫ pullback.fst (proj n S) g
            = AffineSpace.map n g :=
          (AffineSpace.isPullback_map (n := n) g).isoPullback_hom_fst
        refine hom_ext ?_ (fun i => ?_)
        · simp [hfst']
        · simp only [hfst']
          exact congrArg (fun f : X ⟶ 𝔸(n; S) => f.appTop (coord S i))
            (lift_scalarMul_comp_map g a x hax)
      · rw [Category.assoc, hsnd, ScalarActionData.baseChange_ptSmul_comp_snd,
          Category.assoc, hsnd]
        show (pullback.lift a x hax ≫ scalarMul n T) ≫ proj n T = _
        rw [lift_scalarMul_proj])
  isIso_toHom := (baseChangeIso n g).isIso_toHom

end VectorGroup

/-! ## 3. The source-facing predicates -/

/-- **Vector group (source-facing, `O_S`-module version).**

`V` is a vector group if it is isomorphic *as an `O_S`-module object*, i.e. by
an actual linear isomorphism, to the standard free vector group
`V(O_S^n) = 𝔸(n; S)` of a finite-rank free module.  This is the notion of
Mazur–Messing I §1; the older `VasiuICM.IsVectorGroup` only records an
isomorphism of the underlying group schemes. -/
def IsLinearVectorGroup (V : VectorGroupSchemeOver S) : Prop :=
  ∃ n : Type u, Finite n ∧ Nonempty (LinearVectorGroupIsoOver V (VectorGroup.stdVectorGroup n S))

/-- The standard free vector group is a vector group in the source sense. -/
theorem isLinearVectorGroup_std (n : Type u) [Finite n] (S : Scheme.{u}) :
    IsLinearVectorGroup (VectorGroup.stdVectorGroup n S) :=
  ⟨n, ‹Finite n›, ⟨LinearVectorGroupIsoOver.refl _⟩⟩

/-- `𝔾ₐ` is a vector group in the source sense. -/
theorem isLinearVectorGroup_Ga (S : Scheme.{u}) :
    IsLinearVectorGroup (VectorGroup.GaVectorGroup S) :=
  isLinearVectorGroup_std _ S

/-- **A source vector group is a group-only vector group** (round M-CRYS 6D,
§7).  The converse fails: an isomorphism of the underlying group schemes need
not be linear (`VasiuICM.VectorGroup.not_isLinear_frob`). -/
theorem IsLinearVectorGroup.isVectorGroup {V : VectorGroupSchemeOver S}
    (hV : IsLinearVectorGroup V) : IsVectorGroup V.toCommGroupSchemeOver := by
  obtain ⟨n, hn, ⟨e⟩⟩ := hV
  exact ⟨n, hn, ⟨e.toGroupSchemeIsoOver⟩⟩

/-- **Source vector groups are stable under base change.** -/
theorem IsLinearVectorGroup.baseChange {V : VectorGroupSchemeOver S}
    (hV : IsLinearVectorGroup V) (g : T ⟶ S) : IsLinearVectorGroup (V.baseChange g) := by
  obtain ⟨n, hn, ⟨e⟩⟩ := hV
  exact ⟨n, hn, ⟨(e.baseChange g).trans (VectorGroup.stdBaseChangeLinearIso n g).symm⟩⟩

/-- **A Zariski-local variant** (finite locally free modules): `V` is locally a
vector group if its base changes along the members of some open cover of `S`
are vector groups *with their module structure*. -/
def IsLinearVectorGroupLocally (V : VectorGroupSchemeOver S) : Prop :=
  ∃ 𝒰 : Scheme.OpenCover.{u, u} S, ∀ i, IsLinearVectorGroup (V.baseChange (𝒰.f i))

/-- A source vector group is locally a source vector group. -/
theorem IsLinearVectorGroup.isLinearVectorGroupLocally {V : VectorGroupSchemeOver S}
    (hV : IsLinearVectorGroup V) : IsLinearVectorGroupLocally V :=
  ⟨S.affineCover, fun _ => hV.baseChange _⟩

/-- **A locally source-vectorial group is locally a group-only vector group.**
Again there is no converse. -/
theorem IsLinearVectorGroupLocally.isVectorGroupLocally {V : VectorGroupSchemeOver S}
    (hV : IsLinearVectorGroupLocally V) :
    IsVectorGroupLocally V.toCommGroupSchemeOver := by
  obtain ⟨𝒰, h⟩ := hV
  exact ⟨𝒰, fun i => (h i).isVectorGroup⟩

end VasiuICM
