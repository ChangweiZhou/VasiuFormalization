/-
Adapted from anthropics/fermats-last-theorem, Apache-2.0.
Pinned commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
Upstream path: P2M/Sol/S_WeierstrassCurve_card_torsion_of_isAlgClosed.lean
Upstream lines: 937-1335
Modified 2026-10-08: Split into bounded modules; replace compatibility import with Mathlib 4.28 aliases.
Copyright/attribution notices: LICENSE, NOTICE, ATTRIBUTION.md in this directory.
-/
import RequestProject.Reuse.AffinePointNotationCompat
import RequestProject.External.FLT.DivisionPolynomialTorsion.TorsionFibers

namespace VasiuFLT.DivisionPolynomialTorsion

section PortGenCardAll

namespace Deep
namespace Gen

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

open scoped WeierstrassCurve.Affine

noncomputable section

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K]
variable (W : WeierstrassCurve F)

section AlgClosed

variable [IsAlgClosed K]

theorem smul_surjective_all [W.IsElliptic] {n : ℕ} (hn : (n : K) ≠ 0) :
    Function.Surjective (fun P : W.toAffine⟮K⟯ => n • P) := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  intro Q
  rcases Q with _ | @⟨xQ, yQ, hQ⟩
  · refine ⟨0, ?_⟩
    show n • (0 : W.toAffine⟮K⟯) = Point.zero
    rw [nsmul_zero]
    exact Point.zero_def
  set F' := (W.baseChange K).Φ n with hFdef
  set G := (W.baseChange K).ΨSq n with hGdef
  have hnQ : ((n : ℕ) : K) ≠ 0 := hn
  have hnZ : (((n : ℕ) : ℤ) : K) ≠ 0 := by exact_mod_cast hnQ
  have hFdeg : F'.natDegree = n ^ 2 := by
    have h := WeierstrassCurve.natDegree_Φ (W.baseChange K) (n : ℤ)
    rw [Int.natAbs_natCast] at h
    rw [hFdef, h]
  have hGdeg : G.natDegree = n ^ 2 - 1 := by
    have h := WeierstrassCurve.natDegree_ΨSq (W.baseChange K) hnZ
    rw [Int.natAbs_natCast] at h
    rw [hGdef, h]
  have h1n : 1 ≤ n ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 hpos.ne')
  set p : K[X] := F' - C xQ * G with hpdef
  have hpdeg : p.natDegree = n ^ 2 := by
    rw [hpdef]
    rw [natDegree_sub_eq_left_of_natDegree_lt, hFdeg]
    refine lt_of_le_of_lt (natDegree_C_mul_le xQ G) ?_
    rw [hFdeg, hGdeg]
    omega
  have hpdegne : p.degree ≠ 0 := by
    have hpos' : 0 < p.natDegree := by rw [hpdeg]; omega
    exact (natDegree_pos_iff_degree_pos.mp hpos').ne'
  obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root p hpdegne
  have hpx : p.eval x₀ = 0 := hx₀
  have hroot : F'.eval x₀ = xQ * G.eval x₀ := by
    rw [hpdef, eval_sub, eval_mul, eval_C, sub_eq_zero] at hpx
    exact hpx
  have hGx : G.eval x₀ ≠ 0 := by
    intro hG0
    have hF0 : F'.eval x₀ = 0 := by rw [hroot, hG0, mul_zero]
    obtain ⟨a, b, hab⟩ := isCoprime_Φ_ΨSq W (K := K) hpos
    rw [← hFdef, ← hGdef] at hab
    have h1 := congrArg (Polynomial.eval x₀) hab
    rw [eval_add, eval_mul, eval_mul, eval_one, hF0, hG0, mul_zero, mul_zero,
      add_zero] at h1
    exact zero_ne_one h1
  obtain ⟨y₀, hy₀⟩ : ∃ y : K, (W.baseChange K).toAffine.Equation x₀ y := by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root
      (C 1 * X ^ 2 + C ((W.baseChange K).a₁ * x₀ + (W.baseChange K).a₃) * X
        + C (-(x₀ ^ 3 + (W.baseChange K).a₂ * x₀ ^ 2 + (W.baseChange K).a₄ * x₀ +
            (W.baseChange K).a₆)))
      (by rw [degree_quadratic one_ne_zero]; norm_num)
    refine ⟨y, ?_⟩
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_C, eval_X, one_mul] at hy
    linear_combination hy
  have h₀ : (W.baseChange K).toAffine.Nonsingular x₀ y₀ :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp hy₀
  obtain ⟨x', y', h', hsmul, hx'⟩ := smul_x_eq W hpos h₀ hGx
  rw [← hFdef, ← hGdef] at hx'
  have hx'Q : x' = xQ := by
    rw [hroot] at hx'
    exact mul_right_cancel₀ hGx hx'
  subst hx'Q
  rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h'.1 hQ.1 rfl with rfl | rfl
  · exact ⟨Point.some (x := x₀) (y := y₀) h₀, hsmul⟩
  · have hnegQ : -(Point.some (x := x') (y := yQ) hQ : W.toAffine⟮K⟯) =
        Point.some (x := x') (y := ((W.baseChange K).toAffine.negY x' yQ))
          ((WeierstrassCurve.Affine.nonsingular_neg ..).mpr hQ) := Point.neg_some hQ
    have hprev : n • (Point.some (x := x₀) (y := y₀) h₀ : W.toAffine⟮K⟯) =
        -(Point.some (x := x') (y := yQ) hQ) := by
      rw [hnegQ]
      exact hsmul
    have hsn : n • -(Point.some (x := x₀) (y := y₀) h₀ : W.toAffine⟮K⟯) =
        -(n • (Point.some (x := x₀) (y := y₀) h₀ : W.toAffine⟮K⟯)) :=
      neg_nsmul (Point.some (x := x₀) (y := y₀) h₀ : W.toAffine⟮K⟯) n
    refine ⟨-(Point.some (x := x₀) (y := y₀) h₀), ?_⟩
    show n • -(Point.some (x := x₀) (y := y₀) h₀ : W.toAffine⟮K⟯) = Point.some (x := x') (y := yQ) hQ
    rw [hsn, hprev, neg_neg]

theorem card_smul_fiber_all [W.IsElliptic] {n : ℕ} (hn : (n : K) ≠ 0)
    (Q : W.toAffine⟮K⟯) :
    Nat.card {P : W.toAffine⟮K⟯ // n • P = Q} = Nat.card (nTorsion W (K := K) n) := by
  obtain ⟨P₀, hP₀⟩ := smul_surjective_all W hn Q
  have hP₀' : n • P₀ = Q := hP₀
  have e : nTorsion W (K := K) n ≃ {P : W.toAffine⟮K⟯ // n • P = Q} := by
    refine Equiv.subtypeEquiv (Equiv.addRight P₀) fun P => ?_
    show (P ∈ nTorsion W n) ↔ n • (P + P₀) = Q
    have hsa : n • (P + P₀) = n • P + n • P₀ := nsmul_add P P₀ n
    rw [hsa, hP₀']
    constructor
    · intro h
      have h' : n • P = 0 := h
      rw [h', zero_add]
    · intro h
      show n • P = 0
      exact add_right_cancel (h.trans (zero_add Q).symm)
  exact (Nat.card_congr e).symm

theorem card_nTorsion_two [W.IsElliptic] (h2 : (2 : K) ≠ 0) :
    Nat.card (nTorsion W (K := K) 2) = 4 := by
  classical
  set E := W.baseChange K with hE

  have ha : E.twoTorsionPolynomial.a ≠ 0 := by
    show (4 : K) ≠ 0
    rw [show (4 : K) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have hd : E.twoTorsionPolynomial.discr ≠ 0 :=
    E.twoTorsionPolynomial_discr_ne_zero_of_isElliptic (isUnit_iff_ne_zero.mpr h2)
  have hsplits : (E.twoTorsionPolynomial.toPoly.map (RingHom.id K)).Splits := by
    rw [Polynomial.map_id]; exact IsAlgClosed.splits _
  have hmap : Cubic.map (RingHom.id K) E.twoTorsionPolynomial = E.twoTorsionPolynomial := rfl
  have hcard3 : E.twoTorsionPolynomial.roots.toFinset.card = 3 := by
    have h := Cubic.card_roots_of_discr_ne_zero ha hsplits hd
    rwa [hmap] at h

  have hroot_iff : ∀ x : K, x ∈ E.twoTorsionPolynomial.roots ↔
      4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ = 0 :=
    fun x => Cubic.mem_roots_iff (Cubic.ne_zero_of_a_ne_zero ha) x

  set yy : K → K := fun x => -(E.a₁ * x + E.a₃) / 2 with hyy
  have hyneg : ∀ x : K, yy x = E.toAffine.negY x (yy x) := by
    intro x
    simp only [hyy, negY]
    field_simp
    ring

  have hEq : ∀ x : K, 4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ = 0 →
      E.toAffine.Equation x (yy x) := by
    intro x hx
    rw [equation_iff]
    simp only [hyy]
    simp only [b₂, b₄, b₆] at hx
    field_simp
    linear_combination -hx

  have hEval : ∀ x y : K, E.toAffine.Equation x y → y = E.toAffine.negY x y →
      (4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ = 0 ∧ y = yy x) := by
    intro x y heq hy
    rw [equation_iff] at heq
    simp only [negY] at hy
    have hy2 : 2 * y + E.a₁ * x + E.a₃ = 0 := by linear_combination hy
    constructor
    · simp only [b₂, b₄, b₆]
      linear_combination (-4 : K) * heq + (2 * y + E.a₁ * x + E.a₃) * hy2
    · simp only [hyy]
      field_simp
      linear_combination hy2

  have hns : ∀ x ∈ E.twoTorsionPolynomial.roots.toFinset, E.toAffine.Nonsingular x (yy x) :=
    fun x hx =>
      equation_iff_nonsingular.mp (hEq x ((hroot_iff x).mp (Multiset.mem_toFinset.mp hx)))

  -- Mathlib Dec 2026: elaborating the point map inline times out, so it gets an explicit type;
  -- and `set` times out abstracting the finset, so it is named by an equation.
  let g : {x // x ∈ E.twoTorsionPolynomial.roots.toFinset} → W.toAffine⟮K⟯ :=
    fun p => Point.some p.1 (yy p.1) (hns p.1 p.2)
  obtain ⟨T, hT⟩ : ∃ T : Finset (W.toAffine⟮K⟯), T =
      insert 0 ((E.twoTorsionPolynomial.roots.toFinset.attach).image g) := ⟨_, rfl⟩
  have hsetEq : ((nTorsion W (K := K) 2 : AddSubgroup (W.toAffine⟮K⟯)) :
      Set (W.toAffine⟮K⟯)) = ↑T := by
    ext P
    rw [SetLike.mem_coe, Finset.mem_coe, hT, Finset.mem_insert, Finset.mem_image]
    cases P with
    | zero =>
      exact iff_of_true (AddSubgroup.zero_mem _) (Or.inl rfl)
    | @some x y h =>
      rw [mem_nTorsion_two_iff]
      constructor
      · intro hy
        obtain ⟨hx0, hyx⟩ := hEval x y h.left hy
        refine Or.inr ⟨⟨x, Multiset.mem_toFinset.mpr ((hroot_iff x).mpr hx0)⟩,
          Finset.mem_attach _ _, ?_⟩
        subst hyx
        rfl
      · rintro (h0 | ⟨⟨x', hx'⟩, -, hPeq⟩)
        · exact absurd h0 (Point.some_ne_zero h)
        · rw [Point.some.injEq] at hPeq
          obtain ⟨hxx, hyy'⟩ := hPeq
          subst hxx
          rw [← hyy']
          exact hyneg x'
  have hcount : Nat.card (nTorsion W (K := K) 2) =
      ((nTorsion W (K := K) 2 : Set (W.toAffine⟮K⟯))).ncard :=
    Nat.card_coe_set_eq _
  rw [hcount, hsetEq, Set.ncard_coe_finset]
  have h0T : (0 : W.toAffine⟮K⟯) ∉
      (E.twoTorsionPolynomial.roots.toFinset.attach).image
        g := by
    simp only [Finset.mem_image]
    rintro ⟨p, -, hp⟩
    exact Point.some_ne_zero _ hp
  rw [hT, Finset.card_insert_of_notMem h0T, Finset.card_image_of_injOn, Finset.card_attach,
    hcard3]
  intro p _ q _ hpq
  rw [Point.some.injEq] at hpq
  exact Subtype.ext hpq.left

omit [IsAlgClosed K] in

theorem card_nTorsion_one : Nat.card (nTorsion W (K := K) 1) = 1 := by
  have hbot : nTorsion W (K := K) 1 = ⊥ := by
    ext P
    rw [AddSubgroup.mem_bot]
    show 1 • P = 0 ↔ P = 0
    rw [one_nsmul]
  rw [hbot]
  exact AddSubgroup.card_bot

theorem card_nTorsion_prime [W.IsElliptic] {p : ℕ} (hp : p.Prime) (hn : (p : K) ≠ 0) :
    Nat.card (nTorsion W (K := K) p) = p ^ 2 := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · rw [card_nTorsion_two W (by exact_mod_cast hn)]
    norm_num
  · exact card_nTorsion_odd_fibers W hodd hn

theorem card_nTorsion_prime_pow [W.IsElliptic] {p : ℕ} (hp : p.Prime)
    (hn : (p : K) ≠ 0) (k : ℕ) :
    Nat.card (nTorsion W (K := K) (p ^ k)) = p ^ (2 * k) := by
  induction k with
  | zero => simpa using! card_nTorsion_one W (K := K)
  | succ k ih =>
    have hpk : ((p ^ k : ℕ) : K) ≠ 0 := by push_cast; exact pow_ne_zero _ hn
    have hpfin : Finite (nTorsion W (K := K) p) := by
      refine Nat.finite_of_card_ne_zero ?_
      rw [card_nTorsion_prime W hp hn]
      exact pow_ne_zero 2 hp.pos.ne'
    haveI := Fintype.ofFinite (nTorsion W (K := K) p)
    have hfib : ∀ Q : W.toAffine⟮K⟯, Nat.card {P : W.toAffine⟮K⟯ // p ^ k • P = Q} =
        Nat.card (nTorsion W (K := K) (p ^ k)) := fun Q => card_smul_fiber_all W hpk Q
    haveI hfibfin : ∀ Q : nTorsion W (K := K) p,
        Finite {P : W.toAffine⟮K⟯ // p ^ k • P = (Q : W.toAffine⟮K⟯)} := by
      intro Q
      refine Nat.finite_of_card_ne_zero ?_
      rw [hfib, ih]
      exact pow_ne_zero _ hp.pos.ne'

    have e : nTorsion W (K := K) (p ^ (k + 1)) ≃
        Σ Q : nTorsion W (K := K) p,
          {P : W.toAffine⟮K⟯ // p ^ k • P = (Q : W.toAffine⟮K⟯)} := by
      refine ⟨fun P => ⟨⟨p ^ k • (P : W.toAffine⟮K⟯), ?_⟩, ⟨(P : W.toAffine⟮K⟯), rfl⟩⟩,
        fun x => ⟨x.2.1, ?_⟩, fun P => ?_, fun x => ?_⟩
      · show p • (p ^ k • (P : W.toAffine⟮K⟯)) = 0
        rw [smul_smul, ← pow_succ']
        exact P.2
      · show p ^ (k + 1) • (x.2.1 : W.toAffine⟮K⟯) = 0
        rw [pow_succ', ← smul_smul, x.2.2]
        exact x.1.2
      · exact Subtype.ext rfl
      · obtain ⟨⟨Qv, hQ⟩, ⟨P, hP⟩⟩ := x
        dsimp only at hP
        subst hP
        rfl
    rw [Nat.card_congr e, Nat.card_sigma]
    have hsum : ∀ Q : nTorsion W (K := K) p,
        Nat.card {P : W.toAffine⟮K⟯ // p ^ k • P = (Q : W.toAffine⟮K⟯)} = p ^ (2 * k) :=
      fun Q => (hfib _).trans ih
    rw [Finset.sum_congr rfl (fun Q _ => hsum Q), Finset.sum_const, smul_eq_mul,
      Finset.card_univ, ← Nat.card_eq_fintype_card, card_nTorsion_prime W hp hn,
      ← pow_add]
    congr 1
    omega

end AlgClosed

theorem card_nTorsion_mul_of_coprime {m n : ℕ} (hmn : Nat.Coprime m n) :
    Nat.card (nTorsion W (K := K) (m * n)) =
      Nat.card (nTorsion W (K := K) m) * Nat.card (nTorsion W (K := K) n) := by
  set a : ℤ := Nat.gcdA m n with ha
  set b : ℤ := Nat.gcdB m n with hb
  have hBez : (m : ℤ) * a + (n : ℤ) * b = 1 := by
    have h := Nat.gcd_eq_gcd_ab m n
    rw [hmn.gcd_eq_one] at h
    exact_mod_cast h.symm
  have e : nTorsion W (K := K) (m * n) ≃
      nTorsion W (K := K) m × nTorsion W (K := K) n := by
    refine ⟨fun P => (⟨((n : ℤ) * b) • (P : W.toAffine⟮K⟯), ?_⟩,
        ⟨((m : ℤ) * a) • (P : W.toAffine⟮K⟯), ?_⟩),
      fun x => ⟨(x.1 : W.toAffine⟮K⟯) + (x.2 : W.toAffine⟮K⟯), ?_⟩,
      fun P => ?_, fun x => ?_⟩
    ·
      show m • (((n : ℤ) * b) • (P : W.toAffine⟮K⟯)) = 0
      have hP : ((m : ℤ) * (n : ℤ)) • (P : W.toAffine⟮K⟯) = 0 := by
        have h := P.2
        show _ = _
        rw [show (m : ℤ) * (n : ℤ) = ((m * n : ℕ) : ℤ) by push_cast; ring,
          natCast_zsmul]
        exact h
      rw [← natCast_zsmul, smul_smul,
        show (m : ℤ) * ((n : ℤ) * b) = b * ((m : ℤ) * (n : ℤ)) by ring,
        ← smul_smul, hP, smul_zero]
    ·
      show n • (((m : ℤ) * a) • (P : W.toAffine⟮K⟯)) = 0
      have hP : ((m : ℤ) * (n : ℤ)) • (P : W.toAffine⟮K⟯) = 0 := by
        have h := P.2
        rw [show (m : ℤ) * (n : ℤ) = ((m * n : ℕ) : ℤ) by push_cast; ring,
          natCast_zsmul]
        exact h
      rw [← natCast_zsmul, smul_smul,
        show (n : ℤ) * ((m : ℤ) * a) = a * ((m : ℤ) * (n : ℤ)) by ring,
        ← smul_smul, hP, smul_zero]
    ·
      show (m * n) • ((x.1 : W.toAffine⟮K⟯) + (x.2 : W.toAffine⟮K⟯)) = 0
      have hx1 : m • (x.1 : W.toAffine⟮K⟯) = 0 := x.1.2
      have hx2 : n • (x.2 : W.toAffine⟮K⟯) = 0 := x.2.2
      rw [smul_add]
      have h1 : (m * n) • (x.1 : W.toAffine⟮K⟯) = 0 := by
        rw [mul_comm, ← smul_smul, hx1, smul_zero]
      have h2 : (m * n) • (x.2 : W.toAffine⟮K⟯) = 0 := by
        rw [← smul_smul, hx2, smul_zero]
      rw [h1, h2, add_zero]
    ·
      apply Subtype.ext
      show ((n : ℤ) * b) • (P : W.toAffine⟮K⟯) + ((m : ℤ) * a) • (P : W.toAffine⟮K⟯) =
        (P : W.toAffine⟮K⟯)
      rw [← add_zsmul, show (n : ℤ) * b + (m : ℤ) * a = 1 by linarith [hBez], one_zsmul]
    ·
      have hm1 : (m : ℤ) • (x.1 : W.toAffine⟮K⟯) = 0 := by
        rw [natCast_zsmul]; exact x.1.2
      have hn2 : (n : ℤ) • (x.2 : W.toAffine⟮K⟯) = 0 := by
        rw [natCast_zsmul]; exact x.2.2
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · show ((n : ℤ) * b) • ((x.1 : W.toAffine⟮K⟯) + (x.2 : W.toAffine⟮K⟯)) =
          (x.1 : W.toAffine⟮K⟯)
        rw [smul_add]
        have e2 : ((n : ℤ) * b) • (x.2 : W.toAffine⟮K⟯) = 0 := by
          rw [show (n : ℤ) * b = b * (n : ℤ) by ring, ← smul_smul, hn2, smul_zero]
        have e1 : ((n : ℤ) * b) • (x.1 : W.toAffine⟮K⟯) = (x.1 : W.toAffine⟮K⟯) := by
          rw [show (n : ℤ) * b = 1 - (m : ℤ) * a by linarith [hBez], sub_smul, one_zsmul,
            show (m : ℤ) * a = a * (m : ℤ) by ring, ← smul_smul, hm1, smul_zero, sub_zero]
        rw [e1, e2, add_zero]
      · show ((m : ℤ) * a) • ((x.1 : W.toAffine⟮K⟯) + (x.2 : W.toAffine⟮K⟯)) =
          (x.2 : W.toAffine⟮K⟯)
        rw [smul_add]
        have e1 : ((m : ℤ) * a) • (x.1 : W.toAffine⟮K⟯) = 0 := by
          rw [show (m : ℤ) * a = a * (m : ℤ) by ring, ← smul_smul, hm1, smul_zero]
        have e2 : ((m : ℤ) * a) • (x.2 : W.toAffine⟮K⟯) = (x.2 : W.toAffine⟮K⟯) := by
          rw [show (m : ℤ) * a = 1 - (n : ℤ) * b by linarith [hBez], sub_smul, one_zsmul,
            show (n : ℤ) * b = b * (n : ℤ) by ring, ← smul_smul, hn2, smul_zero, sub_zero]
        rw [e1, e2, zero_add]
  rw [Nat.card_congr e, Nat.card_prod]

theorem card_nTorsion [IsAlgClosed K] [W.IsElliptic] (n : ℕ) (hn : (n : K) ≠ 0) :
    Nat.card (nTorsion W (K := K) n) = n ^ 2 := by
  revert hn
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hn
    have hpK : (p : K) ≠ 0 := by
      intro h0
      apply hn
      push_cast
      rw [h0]
      exact zero_pow hk.ne'
    rw [card_nTorsion_prime_pow W hp hpK k, ← pow_mul,
      Nat.mul_comm]
  | zero =>
    intro hn
    simp at hn
  | one =>
    intro _
    simpa using! card_nTorsion_one W (K := K)
  | coprime a b ha hb hab iha ihb =>
    intro hn
    have haK : (a : K) ≠ 0 := by
      intro h0; apply hn; push_cast; rw [h0, zero_mul]
    have hbK : (b : K) ≠ 0 := by
      intro h0; apply hn; push_cast; rw [h0, mul_zero]
    rw [card_nTorsion_mul_of_coprime W hab, iha haK, ihb hbK, mul_pow]

end

end Deep.Gen

end PortGenCardAll

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

theorem card_torsion_of_isAlgClosed {F : Type*} {K : Type*} [Field F] [Field K] [Algebra F K] [IsAlgClosed K] [DecidableEq K] (W : WeierstrassCurve F) [W.IsElliptic] {n : ℕ} (hn : (n : K) ≠ 0) : Nat.card (Submodule.torsionBy ℤ (W.baseChange K).toAffine.Point n) = n ^ 2 := by
  rw [← Deep.Gen.card_nTorsion W (K := K) n hn]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun P => ?_)
  change P ∈ Submodule.torsionBy ℤ (W.baseChange K).toAffine.Point (n : ℤ) ↔ P ∈ Deep.Gen.nTorsion W (K := K) n
  rw [Submodule.mem_torsionBy_iff, natCast_zsmul]
  rfl

end VasiuFLT.DivisionPolynomialTorsion
