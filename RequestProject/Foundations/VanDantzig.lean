import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Van Dantzig's theorem

In a locally compact, totally disconnected Hausdorff topological group, every neighbourhood of `1`
contains a compact open subgroup. Pinned Mathlib has this only for compact groups
(`IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one`). Used for Va3 §2.1 and Lemma 6.2.3:
the compact open subgroups of `G(𝔸_f^{(p)})` form a basis of neighbourhoods of `1`.

The proof is the one of the compact case, run inside a compact open neighbourhood `W` of `1`.
-/

namespace VasiuICM.Foundations

open Topology Pointwise Set Filter

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Inside a compact open `W ∋ 1` there is an open `V ∋ 1` with `W * V ⊆ W`. -/
theorem exists_mul_subset_of_isCompact_isOpen {W : Set G} (hWc : IsCompact W) (hWo : IsOpen W) :
    ∃ V ∈ 𝓝 (1 : G), W * V ⊆ W := by
  apply hWc.induction_on (p := fun S ↦ ∃ T ∈ 𝓝 (1 : G), S * T ⊆ W)
    ⟨Set.univ, by simp only [univ_mem, empty_mul, empty_subset, and_true]⟩
    (fun _ _ huv ⟨T, hT, mem⟩ ↦ ⟨T, hT, (mul_subset_mul_right huv).trans mem⟩)
    fun U V ⟨T₁, hT₁, mem1⟩ ⟨T₂, hT₂, mem2⟩ ↦ ⟨T₁ ∩ T₂, inter_mem hT₁ hT₂, by
      rw [union_mul]
      exact union_subset (mul_subset_mul_left inter_subset_left |>.trans mem1)
        (mul_subset_mul_left inter_subset_right |>.trans mem2)⟩
  intro x memW
  have : (x, 1) ∈ (fun p ↦ p.1 * p.2) ⁻¹' W := by simp [memW]
  rcases isOpen_prod_iff.mp (continuous_mul.isOpen_preimage W hWo) x 1 this with
    ⟨U, V, Uopen, Vopen, xmemU, onememV, prodsub⟩
  have h6 : U * V ⊆ W := mul_subset_iff.mpr (fun _ hx _ hy ↦ prodsub (mk_mem_prod hx hy))
  exact ⟨U ∩ W, ⟨U, Uopen.mem_nhds xmemU, W, fun _ a ↦ a, rfl⟩,
    V, IsOpen.mem_nhds Vopen onememV, fun _ a ↦ h6 ((mul_subset_mul_right inter_subset_left) a)⟩

/-- A compact open `W ∋ 1` contains an open subgroup. -/
theorem exists_openSubgroup_subset_of_isCompact_isOpen {W : Set G} (hWc : IsCompact W)
    (hWo : IsOpen W) (h1 : (1 : G) ∈ W) : ∃ H : Subgroup G, IsOpen (H : Set G) ∧ (H : Set G) ⊆ W := by
  obtain ⟨V₀, hV₀, hWV⟩ := exists_mul_subset_of_isCompact_isOpen hWc hWo
  obtain ⟨V₁, hV₁s, hV₁o, h1V₁⟩ := mem_nhds_iff.mp hV₀
  set V : Set G := V₁ ∩ V₁⁻¹
  have hVo : IsOpen V := hV₁o.inter hV₁o.inv
  have h1V : (1 : G) ∈ V := ⟨h1V₁, by simpa using h1V₁⟩
  have hVinv : V⁻¹ = V := by
    simp only [V, Set.inter_inv, inv_inv, Set.inter_comm]
  have hWVsub : W * V ⊆ W :=
    (mul_subset_mul_left (inter_subset_left.trans hV₁s)).trans hWV
  let S : Subgroup G :=
    { carrier := ⋃ n : ℕ, V ^ (n + 1)
      mul_mem' := fun ha hb ↦ by
        rcases mem_iUnion.mp ha with ⟨k, hk⟩
        rcases mem_iUnion.mp hb with ⟨l, hl⟩
        apply mem_iUnion.mpr
        use k + 1 + l
        rw [add_assoc, pow_add]
        exact Set.mul_mem_mul hk hl
      one_mem' := by
        apply mem_iUnion.mpr
        use 0
        simpa using h1V
      inv_mem' := fun ha ↦ by
        rcases mem_iUnion.mp ha with ⟨k, hk⟩
        apply mem_iUnion.mpr
        use k
        rw [← hVinv]
        simpa only [inv_pow, Set.mem_inv, inv_inv] using hk }
  have hSo : IsOpen (⋃ n : ℕ, V ^ (n + 1)) := by
    refine isOpen_iUnion (fun n ↦ ?_)
    rw [pow_succ]
    exact hVo.mul_left
  refine ⟨S, hSo, ?_⟩
  have mulVpow (n : ℕ) : W * V ^ (n + 1) ⊆ W := by
    induction n with
    | zero => simpa using hWVsub
    | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      exact (mul_subset_mul_right ih).trans hWVsub
  intro x hx
  rcases mem_iUnion.mp hx with ⟨n, hn⟩
  have := mulVpow n (Set.mul_mem_mul h1 hn)
  simpa using this

/-- **Van Dantzig.** In a locally compact, totally disconnected Hausdorff topological group,
every neighbourhood of `1` contains a compact open subgroup. -/
theorem exists_compact_openSubgroup_subset [T2Space G] [TotallyDisconnectedSpace G]
    [LocallyCompactSpace G] {s : Set G} (hs : s ∈ 𝓝 (1 : G)) :
    ∃ H : Subgroup G, IsOpen (H : Set G) ∧ IsCompact (H : Set G) ∧ (H : Set G) ⊆ s := by
  obtain ⟨C, hCc, hC⟩ := exists_compact_mem_nhds (1 : G)
  have hsC : s ∩ C ∈ 𝓝 (1 : G) := inter_mem hs hC
  rcases (Filter.HasBasis.mem_iff' (nhds_basis_isClopen (1 : G)) _).mp hsC with ⟨W, hW, hWs⟩
  have hWc : IsCompact W := hCc.of_isClosed_subset hW.1.1 (hWs.trans inter_subset_right)
  obtain ⟨H, hHo, hHW⟩ := exists_openSubgroup_subset_of_isCompact_isOpen hWc hW.1.2 hW.2
  exact ⟨H, hHo, hWc.of_isClosed_subset (H.isClosed_of_isOpen hHo) hHW,
    hHW.trans (hWs.trans inter_subset_left)⟩

end VasiuICM.Foundations
