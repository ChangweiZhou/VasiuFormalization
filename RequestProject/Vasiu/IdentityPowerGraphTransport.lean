import RequestProject.Crystalline.DrinfeldCarrierGraphTransport

/-! # Repeated identity graphs and literal powers of the identity ideal

The graph-product divisor over the identity base change lives on X ×[S] S.
The inverse of its first projection identifies its repeated graph ideal
with the literal power of the original section ideal on X.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace VasiuICM

variable {X S : Scheme.{u}} (p : X ⟶ S)

def identityBaseChangeInv : X ⟶ pullback p (𝟙 S) :=
  inv (pullback.fst p (𝟙 S))

instance identityBaseChangeInv_isIso : IsIso (identityBaseChangeInv p) := by
  unfold identityBaseChangeInv
  infer_instance

@[reassoc (attr := simp)]
theorem identityBaseChangeInv_fst :
    identityBaseChangeInv p ≫ pullback.fst p (𝟙 S) = 𝟙 X := by
  exact IsIso.inv_hom_id _

@[reassoc (attr := simp)]
theorem identityBaseChangeInv_snd :
    identityBaseChangeInv p ≫ pullback.snd p (𝟙 S) = p := by
  have hp : pullback.fst p (𝟙 S) ≫ p = pullback.snd p (𝟙 S) := by
    simpa using! (pullback.condition (f := p) (g := 𝟙 S))
  rw [← hp, ← Category.assoc, identityBaseChangeInv_fst, Category.id_comp]

theorem section_comp_identityBaseChangeInv
    (e : S ⟶ X) (he : e ≫ p = 𝟙 S) :
    e ≫ identityBaseChangeInv p = graphOver p e he := by
  apply (cancel_mono (pullback.fst p (𝟙 S))).1
  simp

theorem graphKer_comap_identityBaseChangeInv [IsSeparated p]
    (e : S ⟶ X) (he : e ≫ p = 𝟙 S) :
    (graphOver p e he).ker.comap (identityBaseChangeInv p) = e.ker := by
  apply DrinfeldCarrierTransport.ker_comap_of_isPullback (a := 𝟙 S)
  exact IsPullback.of_vert_isIso
    ⟨by simpa using! section_comp_identityBaseChangeInv p e he⟩

/-- This equality retains the original section and the original ideal power;
it does not replace either by a pointwise support statement. -/
theorem repeatedGraphIdeal_comap_identityBaseChangeInv [IsSeparated p]
    (e : S ⟶ X) (he : e ≫ p = 𝟙 S) (n : ℕ) :
    (prodKerGraph p (fun _ : Fin n => e) (fun _ => he)).comap
        (identityBaseChangeInv p) = e.ker ^ n := by
  simp only [prodKerGraph_eq_prod, DrinfeldCarrierTransport.comap_finsetProd,
    graphKer_comap_identityBaseChangeInv]
  -- (Mathlib v4.31.0) `simp` now closes the product-of-constants goal by itself; the
  -- old manual finish is kept as a fallback.
  first
    | simp; done
    | (simp
       apply Scheme.IdealSheafData.ext
       funext U
       let ρ : X.IdealSheafData →* Ideal Γ(X, U.1) :=
         { toFun := fun I => I.ideal U
           map_one' := by simp
           map_mul' := fun _ _ => rfl }
       exact map_pow ρ e.ker n)

end VasiuICM

#print axioms VasiuICM.graphKer_comap_identityBaseChangeInv
#print axioms VasiuICM.repeatedGraphIdeal_comap_identityBaseChangeInv
