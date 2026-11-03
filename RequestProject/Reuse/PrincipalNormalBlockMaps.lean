import RequestProject.Reuse.PrincipalNormalOperators

noncomputable section
namespace VasiuICM
variable (A L T L' T' : Type*) [CommRing A]
  [AddCommGroup L] [Module A L] [AddCommGroup T] [Module A T]
  [AddCommGroup L'] [Module A L'] [AddCommGroup T'] [Module A T'] (E : A)
  (a : L →ₗ[A] L') (b : T →ₗ[A] L') (c : L →ₗ[A] T') (d : T →ₗ[A] T')

def principalNormalBlockMap : (L × T) →ₗ[A] (L' × T') :=
  ((a.comp (LinearMap.fst A L T)) + (b.comp (LinearMap.snd A L T))).prod
    (((E • c).comp (LinearMap.fst A L T)) + (d.comp (LinearMap.snd A L T)))

def principalNormalBlockCoordinateMap : (L × T) →ₗ[A] (L' × T') :=
  ((a.comp (LinearMap.fst A L T)) + ((E • b).comp (LinearMap.snd A L T))).prod
    ((c.comp (LinearMap.fst A L T)) + (d.comp (LinearMap.snd A L T)))

theorem principalNormalBlockMap_readback (z : L × T) :
    principalNormalBlockMap A L T L' T' E a b c d z =
      (a z.1 + b z.2, E • c z.1 + d z.2) := rfl

theorem principalNormalBlockCoordinateMap_readback (z : L × T) :
    principalNormalBlockCoordinateMap A L T L' T' E a b c d z =
      (a z.1 + E • b z.2, c z.1 + d z.2) := rfl

theorem principalNormalBlockMap_intertwine (z : L × T) :
    principalNormalBlockMap A L T L' T' E a b c d (principalNormalMap A L T E z) =
      principalNormalMap A L' T' E (principalNormalBlockCoordinateMap A L T L' T' E a b c d z) := by
  change (a z.1 + b (E • z.2), E • c z.1 + d (E • z.2)) =
    (a z.1 + E • b z.2, E • (c z.1 + d z.2))
  simp only [map_smul, smul_add]

def principalNormalBlockRestriction :
    LinearMap.range (principalNormalMap A L T E) →ₗ[A]
      LinearMap.range (principalNormalMap A L' T' E) :=
  ((principalNormalBlockMap A L T L' T' E a b c d).comp
    (LinearMap.range (principalNormalMap A L T E)).subtype).codRestrict _ (by
      intro q
      obtain ⟨z,hz⟩ := q.property
      refine ⟨principalNormalBlockCoordinateMap A L T L' T' E a b c d z, ?_⟩
      change principalNormalMap A L' T' E _ = principalNormalBlockMap A L T L' T' E a b c d q.val
      rw [← hz]
      exact (principalNormalBlockMap_intertwine A L T L' T' E a b c d z).symm)

theorem principalNormalBlockRestriction_val
    (q : LinearMap.range (principalNormalMap A L T E)) :
    (principalNormalBlockRestriction A L T L' T' E a b c d q : L' × T') =
      principalNormalBlockMap A L T L' T' E a b c d q.val := rfl

theorem principalNormalBlockRestriction_coordinate
    (hE : IsSMulRegular T E) (hE' : IsSMulRegular T' E) (z : L × T) :
    principalNormalBlockRestriction A L T L' T' E a b c d
      (principalNormalCoordinateEquiv A L T E hE z) =
    principalNormalCoordinateEquiv A L' T' E hE'
      (principalNormalBlockCoordinateMap A L T L' T' E a b c d z) := by
  apply Subtype.ext
  exact principalNormalBlockMap_intertwine A L T L' T' E a b c d z

end VasiuICM
