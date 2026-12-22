import RequestProject.Vasiu.DoubleWeightedMatrixRelation
import RequestProject.Vasiu.GeneralLinearResidueMapComposition

noncomputable section
namespace VasiuICM

theorem scalarWeightedDiagonalTwo_map
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (b e d : ℕ) (F : Matrix (Fin 2) (Fin 2) R) :
    ((b:R) • (weightedDiagonalTwo e * F * weightedDiagonalTwo d)).map f =
      (b:S) • (weightedDiagonalTwo e * F.map f * weightedDiagonalTwo d) := by
  have hm := weightedDiagonalTwo_double_map f e d F
  ext i j
  simpa only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul,map_natCast] using!
    congrArg (fun M : Matrix (Fin 2) (Fin 2) S => (b:S)*M i j) hm

theorem scalarWeightedDiagonalTwo_relation_map
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (b e d b' e' d' : ℕ) (F F' : Matrix (Fin 2) (Fin 2) R)
    (h : (b:R) • (weightedDiagonalTwo e * F * weightedDiagonalTwo d) =
      (b':R) • (weightedDiagonalTwo e' * F' * weightedDiagonalTwo d')) :
    (b:S) • (weightedDiagonalTwo e * F.map f * weightedDiagonalTwo d) =
      (b':S) • (weightedDiagonalTwo e' * F'.map f * weightedDiagonalTwo d') := by
  simpa only [scalarWeightedDiagonalTwo_map] using! congrArg (fun M => M.map f) h

theorem scalarWeightedDiagonalTwo_relation_of_map
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (hf : Function.Injective f)
    (b e d b' e' d' : ℕ) (F F' : Matrix (Fin 2) (Fin 2) R)
    (h : (b:S) • (weightedDiagonalTwo e * F.map f * weightedDiagonalTwo d) =
      (b':S) • (weightedDiagonalTwo e' * F'.map f * weightedDiagonalTwo d')) :
    (b:R) • (weightedDiagonalTwo e * F * weightedDiagonalTwo d) =
      (b':R) • (weightedDiagonalTwo e' * F' * weightedDiagonalTwo d') := by
  rw [← scalarWeightedDiagonalTwo_map,← scalarWeightedDiagonalTwo_map] at h
  ext i j
  exact hf (congrArg (fun M : Matrix (Fin 2) (Fin 2) S => M i j) h)

theorem scalarWeighted_relation_sameIndex {n a a' : ℕ}
    (hn : n=a) (hn' : n=a') (haa' : a=a')
    (b e d b' e' d' : ℕ)
    (F F' : Matrix.GeneralLinearGroup (Fin 2) (ZMod n))
    (hW : (b:ZMod n) • (weightedDiagonalTwo e*F.val*weightedDiagonalTwo d) =
      (b':ZMod n) • (weightedDiagonalTwo e'*F'.val*weightedDiagonalTwo d')) :
    ((b:ZMod a) • (weightedDiagonalTwo e *
      (Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hn.symm) (ZMod a)) F).val *
      weightedDiagonalTwo d)).map (ZMod.castHom (dvd_of_eq haa'.symm) (ZMod a')) =
      (b':ZMod a') • (weightedDiagonalTwo e' *
      (Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hn'.symm) (ZMod a')) F').val *
      weightedDiagonalTwo d') := by
  subst a
  subst a'
  simpa only [ZMod.castHom_self, Matrix.GeneralLinearGroup.map_id, MonoidHom.id_apply,
    RingHom.coe_id,Matrix.map_id] using hW

end VasiuICM
#print axioms VasiuICM.scalarWeightedDiagonalTwo_relation_map
#print axioms VasiuICM.scalarWeightedDiagonalTwo_relation_of_map
#print axioms VasiuICM.scalarWeighted_relation_sameIndex
