module
public import BKLOT.Vendor.ATPLib.Internal.WeightedBoundedEdges

/-! A token for each unit of the target quota prevents overshoot.
Weighted rounding then confines the large deficits to a small set of
labels. Their assignments can be discarded before a separate repair. -/

@[expose] public section

namespace RotaSmallExcess.Quota
open Finset Hypergraph
open scoped Classical

variable {V I : Type} [DecidableEq I]

def fill (owner : Finset V → I) (M : Finset (Finset V)) (i : I) : ℕ :=
  (M.filter (fun e => owner e = i)).card

theorem tokenBound {H M : Finset (Finset V)} (owner : Finset V → I)
    (tokens : I → Finset V) (hits : ∀ e ∈ H, ∃ v ∈ tokens (owner e), v ∈ e)
    (matchM : IsMatching H M) (i : I) : fill owner M i ≤ (tokens i).card := by
  let S := M.filter (fun e => owner e = i)
  have hit : ∀ e ∈ S, ∃ v ∈ tokens i, v ∈ e := by
    intro e he
    obtain ⟨h,r⟩ := mem_filter.mp he
    rw [← r]
    exact hits e (matchM.subset h)
  choose f mem inside using hit
  let F : S → tokens i := fun e => ⟨f e.val e.property,mem e.val e.property⟩
  apply card_le_card_of_injective (f := F)
  intro e g eq
  apply Subtype.ext
  by_contra ne
  have d := matchM.disjoint e.val (mem_filter.mp e.property).1
    g.val (mem_filter.mp g.property).1 ne
  have heq : f e.val e.property = f g.val g.property := congrArg Subtype.val eq
  exact disjoint_left.mp d (inside _ e.property) (heq.symm ▸ inside _ g.property)

/-- Discard the matches of every label with a large deficit. The number
of such labels is bounded by total shortfall divided by the tolerance. -/
theorem discard [Fintype I] {H M : Finset (Finset V)} (owner : Finset V → I)
    (q : I → ℕ) (matchM : IsMatching H M) (cap : ∀ i, fill owner M i ≤ q i)
    {d b : ℝ} (dp : 0 < d)
    (small : ∑ i, (q i : ℝ) - (M.card : ℝ) ≤ b*d) :
    ∃ B : Finset I, (B.card : ℝ) ≤ b ∧ ∃ A, IsMatching H A ∧
      (∀ e ∈ A, owner e ∉ B) ∧ ∀ i ∉ B, (q i : ℝ) ≤ fill owner A i + d := by
  let B := univ.filter (fun i => (fill owner M i : ℝ) + d < q i)
  let A := M.filter (fun e => owner e ∉ B)
  refine ⟨B,?_,A,⟨fun _ he => matchM.subset (mem_filter.mp he).1,
    fun e he g hg => matchM.disjoint e (mem_filter.mp he).1 g (mem_filter.mp hg).1⟩,
    fun _ he => (mem_filter.mp he).2,?_⟩
  · apply le_of_mul_le_mul_right _ dp
    have total : ∑ i, (fill owner M i : ℝ) = (M.card : ℝ) := by
      exact_mod_cast (show ∑ i, fill owner M i = M.card by
        unfold fill
        rw [sum_card_fiberwise_eq_card_filter]; simp)
    calc
      _ = ∑ _i ∈ B, d := by simp
      _ ≤ ∑ i ∈ B, ((q i : ℝ) - fill owner M i) := by
        apply sum_le_sum
        intro i hi
        exact le_sub_iff_add_le'.mpr (mem_filter.mp hi).2.le
      _ ≤ ∑ i, ((q i : ℝ) - fill owner M i) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ =>
          sub_nonneg.mpr (by exact_mod_cast cap i))
      _ ≤ b*d := by rw [sum_sub_distrib,total]; exact small
  · intro i hi
    have eq : fill owner A i = fill owner M i := by
      unfold fill A
      congr 1
      ext e
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by rw [h.2];exact hi⟩,h.2⟩⟩
    rw [eq]
    exact le_of_not_gt (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))

/-- Near-simultaneous rounding with a bounded exceptional set. The
number of vertices includes all token, request and cell vertices. -/
theorem nearSimultaneous (ε : ℝ) (ep : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
        (H : Finset (Finset V)) (owner : Finset V → I) (tokens : I → Finset V)
        (w : Finset V → ℝ),
      Fintype.card V ≤ 10*n^2 →
      (∀ e ∈ H, e.card ≤ 4) →
      (∀ e ∈ H, ∃ v ∈ tokens (owner e), v ∈ e) →
      (∀ e, 0 ≤ w e) → (∀ v, weightedLoad H w v ≤ 1) →
      (∀ u v, u ≠ v → weightedCodegree H w u v ≤ γ) →
      (∑ i, ((tokens i).card : ℝ)) = ∑ e ∈ H, w e →
      ∃ B : Finset I, (B.card : ℝ) ≤ ε*n ∧ ∃ A, IsMatching H A ∧
        (∀ e ∈ A, owner e ∉ B) ∧ ∀ i ∉ B, ((tokens i).card : ℝ) ≤ fill owner A i + ε*n := by
  let β := ε^2 / 21
  have bp : 0 < β := by unfold β; positivity
  obtain ⟨γ,gp,C,cp,rounding⟩ := Nibble.boundedEdgeWeightedRounding_holds 4 (by decide) β bp
  obtain ⟨N,hN⟩ := exists_nat_gt (C/β)
  refine ⟨γ,gp,N+1,?_⟩
  intro n hn V I _ _ _ _ H owner tokens w size bound hits pos load pair total
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have big : (N:ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have large : C ≤ (n:ℝ)^2 * β := (div_le_iff₀ bp).mp
    ((hN.le.trans big).trans (by nlinarith))
  have ne (e) (he : e ∈ H) : e.Nonempty := by
    obtain ⟨v,_,h⟩ := hits e he
    exact ⟨v,h⟩
  obtain ⟨M,matchM,amt⟩ := rounding H w (fun e he => ⟨ne e he,bound e he⟩) pos load pair
  apply discard owner (fun i => (tokens i).card) matchM (tokenBound owner tokens hits matchM)
    (mul_pos ep (by linarith))
  have ub : ∑ e ∈ H, w e ≤ (Fintype.card V : ℝ) := by
    calc
      _ ≤ ∑ e ∈ H, (e.card : ℝ) * w e := sum_le_sum fun e he =>
        le_mul_of_one_le_left (pos e) (by exact_mod_cast (ne e he).card_pos)
      _ = ∑ v, weightedLoad H w v := by
        simp_rw [weightedLoad,sum_filter]
        rw [sum_comm (s := univ) (t := H)]
        simp
      _ ≤ ∑ _ : V, (1:ℝ) := sum_le_sum fun v _ => load v
      _ = _ := by simp
  have sz : (Fintype.card V : ℝ) ≤ 10*(n:ℝ)^2 := by exact_mod_cast size
  rw [total]
  have eq : ε*n*(ε*n) = 21*β*(n:ℝ)^2 := by unfold β;ring
  nlinarith only [amt,large,eq,mul_le_mul_of_nonneg_left ub bp.le,
    mul_le_mul_of_nonneg_left sz bp.le]

end RotaSmallExcess.Quota
