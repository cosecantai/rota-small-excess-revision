module
public import RotaSmallExcess.Quota

@[expose] public section
namespace RotaSmallExcess.Quota
open Finset Hypergraph
open scoped Classical

variable {V I J : Type} [DecidableEq V] [DecidableEq I] [Fintype J] [Nonempty J]

private theorem findOption (F : J → Finset (Finset V)) (used : Finset V)
    (cell : Finset V → V) {d : ℝ} (cap : (used.card:ℝ) ≤ Fintype.card J * d)
    (unique : ∀ j, ∀ e ∈ F j, ∀ k, ∀ f ∈ F k, cell e = cell f → j = k ∧ e = f) :
    ∃ j, (((F j).filter fun e => cell e ∈ used).card:ℝ) ≤ d := by
  let bad j := (F j).filter (fun e => cell e ∈ used)
  have small : (univ.sigma bad).card ≤ used.card := by
    apply card_le_card_of_injOn (fun a => cell a.snd)
    · intro a ha
      exact (mem_filter.mp (mem_sigma.mp ha).2).2
    · rintro ⟨j,e⟩ he ⟨k,f⟩ hf eq
      obtain ⟨rfl,rfl⟩ := unique j e (mem_filter.mp (mem_sigma.mp he).2).1 k f
        (mem_filter.mp (mem_sigma.mp hf).2).1 eq
      rfl
  rw [card_sigma] at small
  have bound : ∑ j, ((bad j).card:ℝ) ≤ ∑ _j : J, d := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact le_trans (by exact_mod_cast small) cap
  obtain ⟨j,_,hj⟩ := exists_le_of_sum_le univ_nonempty bound
  exact ⟨j,hj⟩

private theorem join {H A B : Finset (Finset V)} (a : IsMatching H A) (b : IsMatching H B)
    (dis : ∀ e ∈ A, ∀ f ∈ B, Disjoint e f) : IsMatching H (A ∪ B) := by
  refine ⟨union_subset a.subset b.subset,?_⟩
  intro e he f hf ne
  rcases mem_union.mp he with h|h <;> rcases mem_union.mp hf with g|g
  · exact a.disjoint _ h _ g ne
  · exact dis e h f g
  · exact (dis f g e h).symm
  · exact b.disjoint _ h _ g ne

omit [DecidableEq V] in
private theorem monotone {A B : Finset (Finset V)} (owner : Finset V → I) (i : I)
    (h : A ⊆ B) : fill owner A i ≤ fill owner B i := card_le_card (filter_subset_filter _ h)

/-- Every exceptional label has a family of large matchings in reserve
cells. For a fixed label the options are cell-disjoint. A previous
assignment can therefore spoil only one edge across all those options. -/
theorem repair (R : Finset (Finset V)) (owner : Finset V → I) (cell : Finset V → V)
    (q : I → ℕ) (F : I → J → Finset (Finset V)) {n : ℕ}
    (valid : ∀ i j, IsMatching R (F i j)) (assigned : ∀ i j, ∀ e ∈ F i j, owner e = i)
    (sizes : ∀ i j, q i ≤ (F i j).card ∧ (F i j).card ≤ n)
    (unique : ∀ i j, ∀ e ∈ F i j, ∀ k, ∀ f ∈ F i k, cell e = cell f → j = k ∧ e = f)
    (safe : ∀ e ∈ R, ∀ f ∈ R, owner e ≠ owner f → cell e ≠ cell f → Disjoint e f)
    (B : Finset I) {d : ℝ} (cap : (B.card:ℝ)*n ≤ Fintype.card J * d) :
    ∃ M, IsMatching R M ∧ M.card ≤ B.card*n ∧ (∀ e ∈ M, owner e ∈ B) ∧
      ∀ i ∈ B, (q i : ℝ) ≤ fill owner M i + d := by
  induction B using Finset.induction_on with
  | empty => exact ⟨∅,⟨empty_subset _,by simp⟩,by simp,by simp,by simp⟩
  | @insert i B hi ih =>
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one] at cap
    have c : (B.card:ℝ)*n ≤ Fintype.card J * d := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    obtain ⟨A,a,sz,own,fillA⟩ := ih c
    have small : ((A.image cell).card:ℝ) ≤ Fintype.card J * d := by
      exact le_trans (by exact_mod_cast (card_image_le.trans sz : (A.image cell).card ≤ B.card*n)) c
    obtain ⟨j,hj⟩ := findOption (F i) (A.image cell) cell small (unique i)
    let P := (F i j).filter fun e => cell e ∉ A.image cell
    have sub : P ⊆ F i j := filter_subset _ _
    have matchP : IsMatching R P := ⟨sub.trans (valid i j).subset,fun e he f hf =>
      (valid i j).disjoint e (sub he) f (sub hf)⟩
    have pi : ∀ e ∈ P, owner e = i := fun e he => assigned i j e (sub he)
    refine ⟨P ∪ A,join matchP a ?_,?_,?_,?_⟩
    · intro e he f hf
      apply safe e (matchP.subset he) f (a.subset hf)
      · rw [pi e he]
        exact fun eq => hi (eq.symm ▸ own f hf)
      · exact fun eq => (mem_filter.mp he).2 (mem_image.mpr ⟨f,hf,eq.symm⟩)
    · rw [card_insert_of_notMem hi,add_mul,one_mul,add_comm]
      exact (card_union_le P A).trans (Nat.add_le_add ((card_le_card sub).trans (sizes i j).2) sz)
    · intro e he
      rcases mem_union.mp he with h|h
      · rw [pi e h]; simp
      exact mem_insert_of_mem (own e h)
    · intro l hl
      rcases mem_insert.mp hl with rfl|h
      · have eq : fill owner P l = P.card := by rw [fill,filter_eq_self.mpr pi]
        have enough : (q l:ℝ) ≤ P.card + d := by
          have h := card_filter_add_card_filter_not (s := F l j) (fun e => cell e ∈ A.image cell)
          have t : (q l:ℝ) ≤ (((F l j).filter fun e => cell e ∈ A.image cell).card:ℝ) + P.card := by
            exact_mod_cast ((sizes l j).1.trans h.symm.le)
          linarith
        rw [← eq] at enough
        exact enough.trans (add_le_add (Nat.cast_le.mpr (monotone owner l subset_union_left)) le_rfl)
      exact (fillA l h).trans (add_le_add (Nat.cast_le.mpr (monotone owner l subset_union_right)) le_rfl)

/-- Simultaneous quotas for a matching with sparse reserve options.
Only total-weight rounding is needed. Options may conflict across labels
on a common cell, but never conflict with the ordinary edges of another
label. The exceptional-label tolerance is the product of the desired
additive error and the fraction of reserve options. -/
theorem simultaneous {δ ρ : ℝ} (dp : 0 < δ) (rp : 0 < ρ) (ru : ρ ≤ 1) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ {V I J : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
        [Fintype J] [Nonempty J]
        (H R : Finset (Finset V)) (owner : Finset V → I) (cell : Finset V → V)
        (tokens : I → Finset V) (w : Finset V → ℝ) (F : I → J → Finset (Finset V)),
      Fintype.card V ≤ 10*n^2 →
      (∀ e ∈ H, e.card ≤ 4) →
      (∀ e ∈ H, ∃ v ∈ tokens (owner e), v ∈ e) →
      (∀ e, 0 ≤ w e) → (∀ v, weightedLoad H w v ≤ 1) →
      (∀ u v, u ≠ v → weightedCodegree H w u v ≤ γ) →
      (∑ i, ((tokens i).card : ℝ)) = ∑ e ∈ H, w e →
      ρ*n ≤ Fintype.card J →
      (∀ i j, IsMatching R (F i j)) → (∀ i j, ∀ e ∈ F i j, owner e = i) →
      (∀ i j, (tokens i).card ≤ (F i j).card ∧ (F i j).card ≤ n) →
      (∀ i j, ∀ e ∈ F i j, ∀ k, ∀ f ∈ F i k, cell e = cell f → j = k ∧ e = f) →
      (∀ e ∈ R, ∀ f ∈ R, owner e ≠ owner f → cell e ≠ cell f → Disjoint e f) →
      (∀ e ∈ R, ∀ f ∈ H, owner e ≠ owner f → Disjoint e f) →
      ∃ M, IsMatching (R ∪ H) M ∧ ∀ i, ((tokens i).card:ℝ) ≤ fill owner M i + δ*n := by
  obtain ⟨γ,gp,N,rounding⟩ := nearSimultaneous (ρ*δ) (mul_pos rp dp)
  refine ⟨γ,gp,N,?_⟩
  intro n hn V I J _ _ _ _ _ _ H R owner cell tokens w F size bound hits pos load pair total
    options valid assigned sizes unique safe compat
  obtain ⟨B,maxB,A,a,out,fillA⟩ := rounding n hn H owner tokens w size bound hits pos load pair total
  have cap : (B.card:ℝ)*n ≤ Fintype.card J * (δ*n) := by
    calc
      _ ≤ (ρ*δ*n)*n := mul_le_mul_of_nonneg_right maxB (by positivity)
      _ = ρ*n*(δ*n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right options (by positivity)
  obtain ⟨P,p,_,own,fillP⟩ := repair R owner cell (fun i => (tokens i).card)
    F valid assigned sizes unique safe B cap
  refine ⟨P ∪ A,join ⟨p.subset.trans subset_union_left,p.disjoint⟩
    ⟨a.subset.trans subset_union_right,a.disjoint⟩ ?_,?_⟩
  · intro e he f hf
    exact compat e (p.subset he) f (a.subset hf) (fun eq => out f hf (eq ▸ own e he))
  intro i
  by_cases h : i ∈ B
  · exact (fillP i h).trans (add_le_add (Nat.cast_le.mpr (monotone owner i subset_union_left)) le_rfl)
  exact (fillA i h).trans (add_le_add (Nat.cast_le.mpr (monotone owner i subset_union_right))
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left dp.le ru) (by positivity)))

end RotaSmallExcess.Quota
