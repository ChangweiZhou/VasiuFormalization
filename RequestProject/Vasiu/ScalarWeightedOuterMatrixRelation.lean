import RequestProject.Vasiu.ScalarWeightedDoubleMatrixRelation

noncomputable section
namespace VasiuICM

theorem scalarWeightedOuterDiagonalTwo_map
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (b e d : ℕ) (P F Q : Matrix (Fin 2) (Fin 2) R) :
    ((b:R) • (P*weightedDiagonalTwo e*F*weightedDiagonalTwo d*Q)).map f =
      (b:S) • (P.map f*weightedDiagonalTwo e*F.map f*weightedDiagonalTwo d*Q.map f) := by
  have hdg (a : ℕ) : (weightedDiagonalTwo a : Matrix (Fin 2) (Fin 2) R).map f = weightedDiagonalTwo a := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [weightedDiagonalTwo]
  have hm : (P*weightedDiagonalTwo e*F*weightedDiagonalTwo d*Q).map f =
      P.map f*weightedDiagonalTwo e*F.map f*weightedDiagonalTwo d*Q.map f := by
    simp only [Matrix.map_mul, hdg]
  ext i j
  simpa only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_natCast] using!
    congrArg (fun M : Matrix (Fin 2) (Fin 2) S => (b:S)*M i j) hm

theorem scalarWeightedOuterDiagonalTwo_relation_map
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (b e d b' e' d' : ℕ) (P F Q P' F' Q' : Matrix (Fin 2) (Fin 2) R)
    (h : (b:R) • (P*weightedDiagonalTwo e*F*weightedDiagonalTwo d*Q) =
      (b':R) • (P'*weightedDiagonalTwo e'*F'*weightedDiagonalTwo d'*Q')) :
    (b:S) • (P.map f*weightedDiagonalTwo e*F.map f*weightedDiagonalTwo d*Q.map f) =
      (b':S) • (P'.map f*weightedDiagonalTwo e'*F'.map f*weightedDiagonalTwo d'*Q'.map f) := by
  simpa only [scalarWeightedOuterDiagonalTwo_map] using! congrArg (fun M => M.map f) h

theorem scalarWeightedOuterDiagonalTwo_relation_of_map
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (hf : Function.Injective f)
    (b e d b' e' d' : ℕ) (P F Q P' F' Q' : Matrix (Fin 2) (Fin 2) R)
    (h : (b:S) • (P.map f*weightedDiagonalTwo e*F.map f*weightedDiagonalTwo d*Q.map f) =
      (b':S) • (P'.map f*weightedDiagonalTwo e'*F'.map f*weightedDiagonalTwo d'*Q'.map f)) :
    (b:R) • (P*weightedDiagonalTwo e*F*weightedDiagonalTwo d*Q) =
      (b':R) • (P'*weightedDiagonalTwo e'*F'*weightedDiagonalTwo d'*Q') := by
  rw [← scalarWeightedOuterDiagonalTwo_map, ← scalarWeightedOuterDiagonalTwo_map] at h
  ext i j
  exact hf (congrArg (fun M : Matrix (Fin 2) (Fin 2) S => M i j) h)

theorem scalarWeightedOuter_relation_sameIndex {n a a' : ℕ}
    (hn : n=a) (hn' : n=a') (haa' : a=a') (b e d b' e' d' : ℕ)
    (P F Q P' F' Q' : Matrix.GeneralLinearGroup (Fin 2) (ZMod n))
    (hW : (b:ZMod n) • (P.val*weightedDiagonalTwo e*F.val*weightedDiagonalTwo d*Q.val) =
      (b':ZMod n) • (P'.val*weightedDiagonalTwo e'*F'.val*weightedDiagonalTwo d'*Q'.val)) :
    ((b:ZMod a) •
      ((Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hn.symm) (ZMod a)) P).val *
        weightedDiagonalTwo e *
        (Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hn.symm) (ZMod a)) F).val *
        weightedDiagonalTwo d *
        (Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hn.symm) (ZMod a)) Q).val)).map
      (ZMod.castHom (dvd_of_eq haa'.symm) (ZMod a')) =
    (b':ZMod a') •
      ((Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hn'.symm) (ZMod a')) P').val *
        weightedDiagonalTwo e' *
        (Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hn'.symm) (ZMod a')) F').val *
        weightedDiagonalTwo d' *
        (Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_of_eq hn'.symm) (ZMod a')) Q').val) := by
  subst a
  subst a'
  simpa only [ZMod.castHom_self, Matrix.GeneralLinearGroup.map_id, MonoidHom.id_apply,
    RingHom.coe_id, Matrix.map_id] using hW

end VasiuICM
#print axioms VasiuICM.scalarWeightedOuterDiagonalTwo_map
#print axioms VasiuICM.scalarWeightedOuterDiagonalTwo_relation_map
#print axioms VasiuICM.scalarWeightedOuterDiagonalTwo_relation_of_map
#print axioms VasiuICM.scalarWeightedOuter_relation_sameIndex
