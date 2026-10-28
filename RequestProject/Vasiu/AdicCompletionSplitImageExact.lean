import RequestProject.Vasiu.OrderedLaurentCompletedMiddleContraction
import Mathlib.RingTheory.AdicCompletion.Exactness

/-! Native completion preserves this explicit split image row. Arbitrary
modules are allowed; the supplied splitting and surjective range factor are
real linear maps, not finiteness or a cohomology hypothesis. -/
noncomputable section
universe u
namespace VasiuICM
variable {R M V B P : Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]
  [AddCommGroup B] [Module R B] [AddCommGroup P] [Module R P]

theorem adicCompletion_split_image_exact (I : Ideal R)
    (f : M →ₗ[R] V) (p : V →ₗ[R] P) (a : M →ₗ[R] B) (i : B →ₗ[R] V)
    (r : V →ₗ[R] B) (s : P →ₗ[R] V)
    (ha : Function.Surjective a) (hfactor : i.comp a = f)
    (hsplit : i.comp r + s.comp p = LinearMap.id) (hzero : p.comp f = 0) :
    Function.Exact (AdicCompletion.map I f) (AdicCompletion.map I p) := by
  have hsplitHat := congrArg (AdicCompletion.map I) hsplit
  rw [adicCompletion_map_add_linear, ← AdicCompletion.map_comp,
    ← AdicCompletion.map_comp, AdicCompletion.map_id] at hsplitHat
  intro x
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := AdicCompletion.map_surjective I ha (AdicCompletion.map I r x)
    refine ⟨y,?_⟩
    have he := LinearMap.congr_fun hsplitHat x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hx,
      map_zero, add_zero] at he
    rw [← hfactor, ← AdicCompletion.map_comp, LinearMap.comp_apply, hy]
    exact he
  · rintro ⟨y,rfl⟩
    rw [AdicCompletion.map_comp_apply, hzero, AdicCompletion.map_zero, LinearMap.zero_apply]

end VasiuICM
#print axioms VasiuICM.adicCompletion_split_image_exact
