import RequestProject.Reuse.PrincipalNormalBlockMaps

noncomputable section
namespace VasiuICM
variable (A L T L' T' : Type*) [CommRing A]
  [AddCommGroup L] [Module A L] [AddCommGroup T] [Module A T]
  [AddCommGroup L'] [Module A L'] [AddCommGroup T'] [Module A T'] (E : A)
  (g : (L × T) →ₗ[A] (L' × T'))
  (hg : ∀ z ∈ LinearMap.range (principalNormalMap A L T E),
    g z ∈ LinearMap.range (principalNormalMap A L' T' E))

def principalNormalPreservingLeftLift :
    L →ₗ[A] LinearMap.range (principalNormalMap A L' T' E) :=
  (g.comp (LinearMap.inl A L T)).codRestrict _ (by
    intro l
    apply hg (l,0)
    rw [principalNormalMap_mem_range]
    exact ⟨0,smul_zero E⟩)

def principalNormalPreservingLowerBlock (hE' : IsSMulRegular T' E) : L →ₗ[A] T' :=
  (LinearMap.snd A L' T').comp
    ((principalNormalCoordinateEquiv A L' T' E hE').symm.toLinearMap.comp
      (principalNormalPreservingLeftLift A L T L' T' E g hg))

theorem principalNormalPreservingLowerBlock_readback (hE' : IsSMulRegular T' E) (l : L) :
    E • principalNormalPreservingLowerBlock A L T L' T' E g hg hE' l = (g (l,0)).2 :=
  (principalNormalCoordinateEquiv_inverse A L' T' E hE'
    (principalNormalPreservingLeftLift A L T L' T' E g hg l)).2

include hg in
theorem principalNormalPreserving_exists_blocks (hE' : IsSMulRegular T' E) :
    ∃ (a : L →ₗ[A] L') (b : T →ₗ[A] L') (c : L →ₗ[A] T') (d : T →ₗ[A] T'),
      g = principalNormalBlockMap A L T L' T' E a b c d := by
  let a := (LinearMap.fst A L' T').comp (g.comp (LinearMap.inl A L T))
  let b := (LinearMap.fst A L' T').comp (g.comp (LinearMap.inr A L T))
  let c := principalNormalPreservingLowerBlock A L T L' T' E g hg hE'
  let d := (LinearMap.snd A L' T').comp (g.comp (LinearMap.inr A L T))
  refine ⟨a,b,c,d,?_⟩
  apply LinearMap.ext
  intro z
  have hz : g z = g (z.1,0) + g (0,z.2) := by
    rw [← map_add]
    simp
  rw [principalNormalBlockMap_readback]
  apply Prod.ext
  · have hfst := congrArg Prod.fst hz
    exact hfst
  · change (g z).2 = E • c z.1 + (g (0,z.2)).2
    rw [show E • c z.1 = (g (z.1,0)).2 from
      principalNormalPreservingLowerBlock_readback A L T L' T' E g hg hE' z.1]
    exact congrArg Prod.snd hz

end VasiuICM
