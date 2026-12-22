import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! Localization along the inverse image of a prime under a surjective ring
map. Both module actions and their compatibility are explicit. The compatibility
hypotheses are algebraic intermediates, discharged for native differentials by
the tensor-conormal action theorem. -/
noncomputable section
namespace VasiuICM
variable {C B M N : Type*} [CommRing C] [CommRing B]
  [AddCommGroup M] [AddCommGroup N]
  [Module C M] [Module B M] [Module C N] [Module B N]

def scalarCompatibleLinearMap (f : C →+* B)
    (hM : ∀ c m, (c • m : M) = f c • m)
    (hN : ∀ c n, (c • n : N) = f c • n)
    (g : M →ₗ[B] N) : M →ₗ[C] N where
  toFun := g
  map_add' := g.map_add
  map_smul' c m := by
    rw [hM, g.map_smul, hN, RingHom.id_apply]

theorem isLocalizedModule_comap_surjective
    (f : C →+* B) (hf : Function.Surjective f)
    (hM : ∀ c m, (c • m : M) = f c • m)
    (hN : ∀ c n, (c • n : N) = f c • n)
    (q : Ideal B) [q.IsPrime] (g : M →ₗ[B] N)
    [IsLocalizedModule q.primeCompl g] :
    IsLocalizedModule (q.comap f).primeCompl (scalarCompatibleLinearMap f hM hN g) where
  map_units c := by
    have hu := IsLocalizedModule.map_units g
      (⟨f c, c.property⟩ : q.primeCompl)
    rw [Module.End.isUnit_iff] at hu ⊢
    change Function.Bijective (fun n : N => f (c : C) • n) at hu
    change Function.Bijective (fun n : N => (c : C) • n)
    simpa only [hN] using! hu
  surj y := by
    obtain ⟨⟨m,s⟩,hs⟩ := IsLocalizedModule.surj q.primeCompl g y
    obtain ⟨c,hc⟩ := hf (s : B)
    have hcq : c ∈ (q.comap f).primeCompl := by
      change f c ∉ q
      rw [hc]
      exact s.property
    refine ⟨⟨m,⟨c,hcq⟩⟩,?_⟩
    change c • y = g m
    rw [hN,hc]
    exact hs
  exists_of_eq {x y} h := by
    obtain ⟨s,hs⟩ := IsLocalizedModule.exists_of_eq
      (S := q.primeCompl) (f := g) h
    obtain ⟨c,hc⟩ := hf (s : B)
    have hcq : c ∈ (q.comap f).primeCompl := by
      change f c ∉ q
      rw [hc]
      exact s.property
    refine ⟨⟨c,hcq⟩,?_⟩
    change c • x = c • y
    rw [hM,hM,hc]
    exact hs

end VasiuICM
#print axioms VasiuICM.isLocalizedModule_comap_surjective

