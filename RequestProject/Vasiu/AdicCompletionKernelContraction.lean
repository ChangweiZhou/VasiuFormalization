import RequestProject.Vasiu.OrderedLaurentCompletedMiddleContraction

/-! A supplied literal linear kernel contraction extends to native adic
completion. No finiteness and no general cohomology-completion assertion. -/
noncomputable section
universe u
namespace VasiuICM
variable {R A M V : Type u} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup M] [Module R M]
  [AddCommGroup V] [Module R V]

def adicCompletionKernelEquivOfContraction (I : Ideal R)
    (f : A →ₗ[R] M) (g : M →ₗ[R] V) (h : M →ₗ[R] A) (t : V →ₗ[R] M)
    (hf : h.comp f = LinearMap.id) (hm : f.comp h + t.comp g = LinearMap.id)
    (hz : g.comp f = 0) :
    AdicCompletion I A ≃ₗ[AdicCompletion I R] LinearMap.ker (AdicCompletion.map I g) := by
  let F : AdicCompletion I A →ₗ[AdicCompletion I R] LinearMap.ker (AdicCompletion.map I g) :=
    LinearMap.codRestrict _ (AdicCompletion.map I f) (by
      intro x
      change AdicCompletion.map I g (AdicCompletion.map I f x) = 0
      rw [AdicCompletion.map_comp_apply, hz, AdicCompletion.map_zero, LinearMap.zero_apply])
  let H := (AdicCompletion.map I h).comp (LinearMap.ker (AdicCompletion.map I g)).subtype
  refine LinearEquiv.ofLinear F H ?_ ?_
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    have hmhat := congrArg (AdicCompletion.map I) hm
    rw [adicCompletion_map_add_linear, ← AdicCompletion.map_comp,
      ← AdicCompletion.map_comp, AdicCompletion.map_id] at hmhat
    have he := LinearMap.congr_fun hmhat x.val
    have hx : AdicCompletion.map I g x.val = 0 := x.property
    change AdicCompletion.map I f (AdicCompletion.map I h x.val) = x.val
    simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      hx, map_zero, add_zero] using he
  · apply LinearMap.ext
    intro x
    change AdicCompletion.map I h (AdicCompletion.map I f x) = x
    rw [AdicCompletion.map_comp_apply, hf, AdicCompletion.map_id, LinearMap.id_apply]

end VasiuICM
#print axioms VasiuICM.adicCompletionKernelEquivOfContraction
