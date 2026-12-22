import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Limits

/-! Pull an actual quotient graph back to the fibre of the image of a
specified zero section. Each identity-first graph gives one literal copy
of the base. Cartesianness is proved by the universal property, not points. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
variable {S X Y : Scheme} (q : X ⟶ Y) (z : S ⟶ X)
variable {I : Type} (l : I → (X ⟶ pullback q q))
variable (hf : ∀ i, l i ≫ pullback.fst q q = 𝟙 X)

abbrev kernelZeroFibre := pullback q (z ≫ q)

def kernelZeroFibreRelation : kernelZeroFibre q z ⟶ pullback q q :=
  pullback.lift (pullback.snd q (z ≫ q) ≫ z) (pullback.fst q (z ≫ q))
    (by simpa only [Category.assoc] using! (pullback.condition (f := q) (g := z ≫ q)).symm)

@[reassoc] theorem kernelZeroFibreRelation_fst :
    kernelZeroFibreRelation q z ≫ pullback.fst q q = pullback.snd q (z ≫ q) ≫ z :=
  pullback.lift_fst _ _ _
@[reassoc] theorem kernelZeroFibreRelation_snd :
    kernelZeroFibreRelation q z ≫ pullback.snd q q = pullback.fst q (z ≫ q) :=
  pullback.lift_snd _ _ _

def kernelZeroFibreSection (i : I) : S ⟶ kernelZeroFibre q z :=
  pullback.lift (z ≫ l i ≫ pullback.snd q q) (𝟙 S) (by
    have hi : l i ≫ pullback.snd q q ≫ q = q := by
      calc
        _ = l i ≫ pullback.fst q q ≫ q :=
          (congrArg (fun f => l i ≫ f) (pullback.condition (f := q) (g := q))).symm
        _ = q := by rw [← Category.assoc,hf,Category.id_comp]
    simpa only [Category.assoc,Category.id_comp] using! congrArg (fun f => z ≫ f) hi)

@[reassoc] theorem kernelZeroFibreSection_fst (i : I) :
    kernelZeroFibreSection q z l hf i ≫ pullback.fst q (z ≫ q) =
      z ≫ l i ≫ pullback.snd q q := pullback.lift_fst _ _ _
@[reassoc] theorem kernelZeroFibreSection_snd (i : I) :
    kernelZeroFibreSection q z l hf i ≫ pullback.snd q (z ≫ q) = 𝟙 S :=
  pullback.lift_snd _ _ _

@[reassoc] theorem kernelZeroFibreSection_relation (i : I) :
    kernelZeroFibreSection q z l hf i ≫ kernelZeroFibreRelation q z = z ≫ l i := by
  apply pullback.hom_ext
  · simp only [Category.assoc,kernelZeroFibreRelation_fst,
      kernelZeroFibreSection_snd_assoc,hf,Category.comp_id,Category.id_comp]
  · simp only [Category.assoc,kernelZeroFibreRelation_snd,kernelZeroFibreSection_fst]

theorem kernelZeroFibreSection_isPullback (i : I) :
    IsPullback (kernelZeroFibreSection q z l hf i) z (kernelZeroFibreRelation q z) (l i) := by
  have hfst (t : PullbackCone (kernelZeroFibreRelation q z) (l i)) :
      (t.fst ≫ pullback.snd q (z ≫ q)) ≫ z = t.snd := by
    have h := congrArg (fun f => f ≫ pullback.fst q q) t.condition
    simpa only [Category.assoc,kernelZeroFibreRelation_fst,hf,Category.comp_id] using! h
  have hsnd (t : PullbackCone (kernelZeroFibreRelation q z) (l i)) :
      t.fst ≫ pullback.fst q (z ≫ q) = t.snd ≫ l i ≫ pullback.snd q q := by
    have h := congrArg (fun f => f ≫ pullback.snd q q) t.condition
    simpa only [Category.assoc,kernelZeroFibreRelation_snd] using! h
  refine ⟨⟨kernelZeroFibreSection_relation q z l hf i⟩,
    ⟨PullbackCone.IsLimit.mk _ (fun t => t.fst ≫ pullback.snd q (z ≫ q)) ?_ ?_ ?_⟩⟩
  · intro t
    apply pullback.hom_ext
    · rw [Category.assoc,kernelZeroFibreSection_fst]
      calc
        _ = t.snd ≫ l i ≫ pullback.snd q q := by
          rw [← Category.assoc (t.fst ≫ pullback.snd q (z ≫ q)) z, hfst]
        _ = t.fst ≫ pullback.fst q (z ≫ q) := (hsnd t).symm
    · simp only [Category.assoc,kernelZeroFibreSection_snd,Category.comp_id]
  · exact hfst
  · intro t m h₁ h₂
    have h := congrArg (fun f => f ≫ pullback.snd q (z ≫ q)) h₁
    simpa only [Category.assoc,kernelZeroFibreSection_snd,Category.comp_id] using! h

theorem kernelZeroFibreSection_range (i : I) :
    Set.range (kernelZeroFibreSection q z l hf i) =
      (kernelZeroFibreRelation q z) ⁻¹' Set.range (l i) := by
  simpa only [Set.preimage_univ,Set.image_univ] using!
    (Scheme.image_preimage_eq_of_isPullback
      (kernelZeroFibreSection_isPullback q z l hf i).flip Set.univ)

end VasiuICM
#print axioms VasiuICM.kernelZeroFibreSection_isPullback
#print axioms VasiuICM.kernelZeroFibreSection_range
