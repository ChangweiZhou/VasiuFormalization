import RequestProject.Vasiu.EqualModulusMatrixImageTransport

namespace VasiuICM

theorem weightedMatrixTwo_map_of_scalarWeighted_eq {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (e d b e' d' b' s : ℕ)
    (A : Matrix (Fin 2) (Fin 2) R) (B : Matrix (Fin 2) (Fin 2) S)
    (hAB : ((b:R) • (weightedDiagonalTwo e*A*weightedDiagonalTwo d)).map f =
      (b':S) • (weightedDiagonalTwo e'*B*weightedDiagonalTwo d')) :
    (weightedMatrixTwo e d (b*s) A).map f = weightedMatrixTwo e' d' (b'*s) B := by
  ext i j
  have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) S => M i j) hAB
  simpa only [weightedMatrixTwo,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,
    Nat.cast_mul,map_mul,map_natCast,mul_assoc,mul_left_comm,mul_comm] using
    congrArg (fun x : S => (s:S)*x) hh

end VasiuICM
#print axioms VasiuICM.weightedMatrixTwo_map_of_scalarWeighted_eq
