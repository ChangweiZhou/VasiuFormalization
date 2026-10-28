import Mathlib.AlgebraicGeometry.Restrict

/-! The inverse coordinate chart of an actual open immersion, with the
literal common-source lift and its structural/coordinate readbacks. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X I Z P T S : Scheme.{u}}

theorem exists_coordinateOpen_inverse_bridge
    (p : X ⟶ S) (q : Z ⟶ S) (r : P ⟶ S)
    (i : I ⟶ X) (j : I ⟶ Z) [IsOpenImmersion j]
    (hij : i ≫ p = j ≫ q) (ρ : P ⟶ Z) (hρ : ρ ≫ q = r)
    (d : T ⟶ P) (b : T ⟶ I) (u : T ⟶ X)
    (hd : d ≫ ρ = b ≫ j) (hb : b ≫ i = u) :
    let V := ρ ⁻¹ᵁ j.opensRange
    ∃ (c : V.toScheme ⟶ X) (aV : T ⟶ V.toScheme),
      c ≫ p = V.ι ≫ r ∧ aV ≫ V.ι = d ∧ aV ≫ c = u ∧
      c = (ρ ∣_ j.opensRange) ≫ j.isoOpensRange.inv ≫ i := by
  let V := ρ ⁻¹ᵁ j.opensRange
  let c : V.toScheme ⟶ X := (ρ ∣_ j.opensRange) ≫ j.isoOpensRange.inv ≫ i
  have hc : c ≫ p = V.ι ≫ r := by
    dsimp only [c]
    rw [Category.assoc,Category.assoc,hij,← Category.assoc j.isoOpensRange.inv,
      Scheme.Hom.isoOpensRange_inv_comp,← Category.assoc,morphismRestrict_ι,
      Category.assoc,hρ]
  have hdV : Set.range d ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    change ρ (d x) ∈ Set.range j
    exact ⟨b x,(congrArg (fun f : T ⟶ Z => f x) hd).symm⟩
  let aV : T ⟶ V.toScheme := IsOpenImmersion.lift V.ι d hdV
  have haV : aV ≫ V.ι = d := IsOpenImmersion.lift_fac _ _ _
  have hcoord : aV ≫ (ρ ∣_ j.opensRange) ≫ j.isoOpensRange.inv = b := by
    apply (cancel_mono j).mp
    rw [Category.assoc,Category.assoc,Scheme.Hom.isoOpensRange_inv_comp,
      morphismRestrict_ι,← Category.assoc,haV,hd]
  refine ⟨c,aV,hc,haV,?_,rfl⟩
  change aV ≫ ((ρ ∣_ j.opensRange) ≫ j.isoOpensRange.inv ≫ i) = u
  calc
    _ = (aV ≫ (ρ ∣_ j.opensRange) ≫ j.isoOpensRange.inv) ≫ i := by simp only [Category.assoc]
    _ = b ≫ i := congrArg (fun f => f ≫ i) hcoord
    _ = u := hb

end VasiuICM
#print axioms VasiuICM.exists_coordinateOpen_inverse_bridge
