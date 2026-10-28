import RequestProject.Vasiu.CoefficientAdicCochainFunctor

/-! Right exactness of the LITERAL coefficient-adic quotient functor, by
representatives and actual ideal-multiple lifts. No flatness is assumed and
no preservation of injectivity is asserted. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] (I : Ideal R)

lemma ideal_smul_top_lift_of_surjective
    (M V : ModuleCat.{u} R) (f : M ⟶ V) (hf : Function.Surjective f)
    (y : V) (hy : y ∈ I • (⊤ : Submodule R V)) :
    ∃ x : M, x ∈ I • (⊤ : Submodule R M) ∧ f x = y := by
  refine Submodule.smul_induction_on hy ?_ ?_
  · intro r hr y hy
    obtain ⟨x,rfl⟩ := hf y
    exact ⟨r • x,Submodule.smul_mem_smul hr Submodule.mem_top,f.hom.map_smul r x⟩
  · intro a b ha hb
    obtain ⟨x,hx,he⟩ := ha
    obtain ⟨z,hz,hf⟩ := hb
    refine ⟨x+z,Submodule.add_mem _ hx hz,?_⟩
    rw [map_add,he,hf]

theorem coefficientAdicQuotientFunctor_map_surjective
    (a : ℕ) (M V : ModuleCat.{u} R) (f : M ⟶ V) (hf : Function.Surjective f) :
    Function.Surjective ((coefficientAdicQuotientFunctor R I a).map f) := by
  intro z
  refine Submodule.Quotient.induction_on _ z ?_
  intro y
  obtain ⟨x,rfl⟩ := hf y
  exact ⟨Submodule.Quotient.mk x,rfl⟩

theorem coefficientAdicQuotientFunctor_map_exact_of_exact_surjective
    (a : ℕ) (M V W : ModuleCat.{u} R) (f : M ⟶ V) (g : V ⟶ W)
    (hex : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Exact ((coefficientAdicQuotientFunctor R I a).map f)
      ((coefficientAdicQuotientFunctor R I a).map g) := by
  intro z
  refine Submodule.Quotient.induction_on _ z ?_
  intro y
  constructor
  · intro hy
    change (Submodule.Quotient.mk (g y) : CoefficientAdicModuleQuotient R I W a) = 0 at hy
    have hyg : g y ∈ I ^ a • (⊤ : Submodule R W) :=
      (Submodule.Quotient.mk_eq_zero _).mp hy
    obtain ⟨v,hv,hgv⟩ := ideal_smul_top_lift_of_surjective R (I ^ a) V W g hg (g y) hyg
    have hz : g (y-v) = 0 := by rw [map_sub,hgv,sub_self]
    obtain ⟨x,hfx⟩ := (hex (y-v)).mp hz
    refine ⟨Submodule.Quotient.mk x,?_⟩
    change (Submodule.Quotient.mk (f x) : CoefficientAdicModuleQuotient R I V a) =
      Submodule.Quotient.mk y
    apply (Submodule.Quotient.eq' _).mpr
    rw [hfx,neg_sub,sub_add_cancel]
    exact hv
  · rintro ⟨x,hx⟩
    rw [← hx]
    refine Submodule.Quotient.induction_on _ x ?_
    intro t
    change (Submodule.Quotient.mk (g (f t)) : CoefficientAdicModuleQuotient R I W a) = 0
    have hzero : g (f t) = 0 := (hex (f t)).mpr ⟨t,rfl⟩
    rw [hzero]
    rfl

end VasiuICM
#print axioms VasiuICM.coefficientAdicQuotientFunctor_map_surjective
#print axioms VasiuICM.coefficientAdicQuotientFunctor_map_exact_of_exact_surjective
