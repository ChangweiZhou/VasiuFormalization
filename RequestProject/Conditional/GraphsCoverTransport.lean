import RequestProject.Conditional.AffineTorsorGraphsCover

/-!
# Transport of the graph-covering property along isomorphisms

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.4.5: quotients by finite groups and their torsor
  property.
* `Va3_src/Va3_2003.tex`, 6.1.2 and Lemma 6.2.3: the degree-two Hodge-cover
  morphism and the compact quotient built from it.

## What is proved here

The property "the graph sections `x ↦ (x, φ x)`, for `φ` in a prescribed set of
endomorphisms, cover the fibre square `M ×_Q M`" is introduced as
`GraphsCoverBy`, and is shown to be invariant under isomorphisms of the whole
situation (`GraphsCoverBy.transport`): an isomorphism `a : M ≅ M'`, an
isomorphism `b : Q ≅ Q'` making the square commute, and a matching of the
endomorphisms by conjugation.

`TwoGraphsCover π τ` is the order-two case, where the prescribed set is
`{𝟙, τ}`; `TwoGraphsCover.transport` is the transport lemma actually used, and
`TwoGraphsCover.exists_torsorGraph` converts the property into the form in
which `RequestProject/Concrete/GlobalFpqcTorsorQuotient.lean` consumes it.

`twoGraphsCover_quotientProj` is the base case: an affine fpqc torsor by an
order-two group.
-/

universe u

namespace VasiuICM.FiniteGroupQuotient

open AlgebraicGeometry CategoryTheory Limits VasiuICM.FiniteLevel

/-! ## 1. The covering property -/

/-- **The graph sections indexed by `T` cover the fibre square of `π`.**

A section `s` with `s ≫ pr₁ = 𝟙` and `s ≫ pr₂ = φ` is exactly the graph of `φ`;
the property says that every point of `M ×_Q M` lies on the graph of some
`φ ∈ T`.  The graphs are described by their two projections rather than by
`torsorGraph` so that the property transports along isomorphisms without
carrying invariance proofs. -/
def GraphsCoverBy {M Q : Scheme.{u}} (π : M ⟶ Q) (T : Set (M ⟶ M)) : Prop :=
  ∀ z : ↥(pullback π π), ∃ φ ∈ T, ∃ s : M ⟶ pullback π π,
    s ≫ pullback.fst π π = 𝟙 M ∧ s ≫ pullback.snd π π = φ ∧ z ∈ Set.range s.base

/-- A section of the first projection with second projection `φ` forces `φ` to
preserve `π`. -/
theorem comp_eq_of_section {M Q : Scheme.{u}} {π : M ⟶ Q} {φ : M ⟶ M}
    {s : M ⟶ pullback π π} (h₁ : s ≫ pullback.fst π π = 𝟙 M)
    (h₂ : s ≫ pullback.snd π π = φ) : φ ≫ π = π := by
  rw [← h₂, Category.assoc, ← pullback.condition, ← Category.assoc, h₁, Category.id_comp]

/-- Such a section is the graph of `φ`. -/
theorem eq_torsorGraph_of_section {M Q : Scheme.{u}} {π : M ⟶ Q} {φ : M ⟶ M}
    {s : M ⟶ pullback π π} (h₁ : s ≫ pullback.fst π π = 𝟙 M)
    (h₂ : s ≫ pullback.snd π π = φ) :
    s = torsorGraph π φ (comp_eq_of_section h₁ h₂) := by
  refine pullback.hom_ext ?_ ?_
  · rw [h₁, torsorGraph_fst]
  · rw [h₂, torsorGraph_snd]

/-- The covering property, expressed through `torsorGraph`. -/
theorem GraphsCoverBy.exists_mem_range_torsorGraph {M Q : Scheme.{u}} {π : M ⟶ Q}
    {T : Set (M ⟶ M)} (H : GraphsCoverBy π T) (z : ↥(pullback π π)) :
    ∃ φ ∈ T, ∃ h : φ ≫ π = π, z ∈ Set.range (torsorGraph π φ h).base := by
  obtain ⟨φ, hφ, s, h₁, h₂, hz⟩ := H z
  exact ⟨φ, hφ, comp_eq_of_section h₁ h₂, by rwa [← eq_torsorGraph_of_section h₁ h₂]⟩

/-! ## 2. Transport along isomorphisms -/

/-- **The covering property is invariant under isomorphisms of the situation.**

If `a : M ≅ M'` and `b : Q ≅ Q'` identify `π` with `π'`, and every prescribed
endomorphism of `M` is conjugated by `a` into a prescribed endomorphism of
`M'`, then the graph sections cover the fibre square of `π'` as soon as they
cover the fibre square of `π`. -/
theorem GraphsCoverBy.transport {M Q M' Q' : Scheme.{u}} {π : M ⟶ Q} {π' : M' ⟶ Q'}
    (a : M ≅ M') (b : Q ≅ Q') (hcomm : π ≫ b.hom = a.hom ≫ π')
    {T : Set (M ⟶ M)} {T' : Set (M' ⟶ M')}
    (hT : ∀ φ ∈ T, a.inv ≫ φ ≫ a.hom ∈ T')
    (H : GraphsCoverBy π T) : GraphsCoverBy π' T' := by
  have hw : a.hom ≫ π' = π ≫ b.hom := hcomm.symm
  have hw' : a.inv ≫ π = π' ≫ b.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hcomm, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  set m : pullback π π ⟶ pullback π' π' :=
    pullback.map π π π' π' a.hom a.hom b.hom hw.symm hw.symm with hm
  set m' : pullback π' π' ⟶ pullback π π :=
    pullback.map π' π' π π a.inv a.inv b.inv hw'.symm hw'.symm with hm'
  have hmfst : m ≫ pullback.fst π' π' = pullback.fst π π ≫ a.hom := by
    rw [hm, pullback.lift_fst]
  have hmsnd : m ≫ pullback.snd π' π' = pullback.snd π π ≫ a.hom := by
    rw [hm, pullback.lift_snd]
  have hmm' : m ≫ m' = 𝟙 _ := by
    refine pullback.hom_ext ?_ ?_ <;>
      simp [hm, hm']
  have hm'm : m' ≫ m = 𝟙 _ := by
    refine pullback.hom_ext ?_ ?_ <;>
      simp [hm, hm']
  intro z'
  obtain ⟨φ, hφ, s, h₁, h₂, x, hx⟩ := H (m'.base z')
  refine ⟨a.inv ≫ φ ≫ a.hom, hT φ hφ, a.inv ≫ s ≫ m, ?_, ?_, a.hom.base x, ?_⟩
  · rw [Category.assoc, Category.assoc, hmfst, ← Category.assoc s, h₁, Category.id_comp,
      Iso.inv_hom_id]
  · rw [Category.assoc, Category.assoc, hmsnd, ← Category.assoc s, h₂]
  · have hz : (s ≫ m).base x = z' := by
      rw [Scheme.Hom.comp_base]
      show m.base (s.base x) = z'
      rw [hx]
      have : (m' ≫ m).base z' = z' := by rw [hm'm]; rfl
      rw [Scheme.Hom.comp_base] at this
      exact this
    rw [Scheme.Hom.comp_base]
    show (s ≫ m).base (a.inv.base (a.hom.base x)) = z'
    have : (a.hom ≫ a.inv).base x = x := by rw [Iso.hom_inv_id]; rfl
    rw [Scheme.Hom.comp_base] at this
    rw [show a.inv.base (a.hom.base x) = x from this]
    exact hz

/-! ## 3. The order-two case -/

/-- **The two graph sections `𝟙` and `τ` cover the fibre square of `π`.** -/
def TwoGraphsCover {M Q : Scheme.{u}} (π : M ⟶ Q) (τ : M ⟶ M) : Prop :=
  GraphsCoverBy π {𝟙 M, τ}

/-- Transport of the order-two covering property along isomorphisms. -/
theorem TwoGraphsCover.transport {M Q M' Q' : Scheme.{u}} {π : M ⟶ Q} {π' : M' ⟶ Q'}
    {τ : M ⟶ M} {τ' : M' ⟶ M'} (a : M ≅ M') (b : Q ≅ Q')
    (hcomm : π ≫ b.hom = a.hom ≫ π') (hτ : a.inv ≫ τ ≫ a.hom = τ')
    (H : TwoGraphsCover π τ) : TwoGraphsCover π' τ' := by
  refine GraphsCoverBy.transport a b hcomm ?_ H
  rintro φ (rfl | rfl)
  · left
    rw [Category.id_comp, Iso.inv_hom_id]
  · right
    exact hτ

/-- Transport along an isomorphism of the target only. -/
theorem TwoGraphsCover.comp_iso {M Q Q' : Scheme.{u}} {π : M ⟶ Q} {τ : M ⟶ M} (b : Q ≅ Q')
    (H : TwoGraphsCover π τ) : TwoGraphsCover (π ≫ b.hom) τ :=
  H.transport (Iso.refl M) b (by simp) (by simp)

/-- Transport along an isomorphism of the source only. -/
theorem TwoGraphsCover.iso_comp {M M' Q : Scheme.{u}} {π : M ⟶ Q} {τ : M ⟶ M} (a : M ≅ M')
    (H : TwoGraphsCover π τ) : TwoGraphsCover (a.inv ≫ π) (a.inv ≫ τ ≫ a.hom) :=
  H.transport a (Iso.refl Q) (by simp) rfl

/-- Transport along equalities of the projection and of the involution. -/
theorem TwoGraphsCover.congr {M Q : Scheme.{u}} {π π' : M ⟶ Q} {τ τ' : M ⟶ M}
    (hπ : π = π') (hτ : τ = τ') (H : TwoGraphsCover π τ) : TwoGraphsCover π' τ' := by
  subst hπ; subst hτ; exact H

/-! ## 4. The affine base case -/

section Affine

variable {O A : Type u} [CommRing O] [CommRing A] [Algebra O A]
variable {Γ : Type u} [Group Γ] [MulSemiringAction Γ A] [SMulCommClass Γ O A]

/-- **An affine fpqc torsor by an arbitrary finite group has covering graph
sections**, in the `GraphsCoverBy` form. -/
theorem graphsCoverBy_quotientProj [Finite Γ] (h : IsFpqcFreeQuotientAction O A Γ) :
    GraphsCoverBy (quotientProj O A Γ) (Set.range fun γ : Γ => (specAction O A Γ γ).toHom) := by
  intro z
  obtain ⟨γ, w, hw⟩ := exists_mem_range_torsorGraph_quotientProj h z
  refine ⟨(specAction O A Γ γ).toHom, ⟨γ, rfl⟩, _, torsorGraph_fst _ _ _,
    torsorGraph_snd _ _ _, w, hw⟩

end Affine

end VasiuICM.FiniteGroupQuotient
