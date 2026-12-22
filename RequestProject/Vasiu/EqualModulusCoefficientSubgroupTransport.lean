import RequestProject.Vasiu.DrinfeldIndexHomEqualModulus

namespace VasiuICM

theorem equalModulusCoefficientMap_self (n : ℕ) :
    equalModulusCoefficientMap (rfl : n=n) = AddMonoidHom.id (ZMod n × ZMod n) := by
  apply AddMonoidHom.ext
  intro z
  exact equalModulusCoefficientMap_refl n z

theorem equalModulusCoefficientSubgroup_reverse {n m : ℕ} (h : n=m)
    (S : AddSubgroup (ZMod n × ZMod n)) (T : AddSubgroup (ZMod m × ZMod m))
    (hST : S.map (equalModulusCoefficientMap h.symm) = T) :
    T.map (equalModulusCoefficientMap h) = S := by
  subst m
  simpa only [equalModulusCoefficientMap_self, AddSubgroup.map_id] using! hST.symm

end VasiuICM
#print axioms VasiuICM.equalModulusCoefficientSubgroup_reverse
