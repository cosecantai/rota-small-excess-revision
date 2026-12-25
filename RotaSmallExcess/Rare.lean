module
public import RotaSmallExcess.Incidence

@[expose] public section
namespace RotaSmallExcess
open Finset
open scoped Classical
variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Match a large set of ordinary labels together with a bounded set
of rare labels. For small subsets, one ordinary label suffices. A
subset consisting only of rare labels has the better size bound b. -/
theorem rareMatching {r : X → Prop} {c : Y → Prop} {A : X → Y → Prop} {k b : ℕ}
    (size : num r = num c) (rare : X → Prop) (few : num rare ≤ b)
    (left : ∀ i, r i → Fintype.card Y + b ≤ num (A i) + num r)
    (ordinary : ∀ i, r i → ¬rare i → Fintype.card Y + k ≤ num (A i) + num r)
    (right : ∀ j, c j → Fintype.card X ≤ num (fun i => A i j) + k) :
    ∃ m, Matches r c A m := by
  let R := {i // r i}
  let C := {j // c j}
  let B (i : R) := univ.filter fun j : C => A i j
  let D (j : C) := univ.filter fun i : R => A i j
  have hR : Fintype.card R = num r := num_subtype _
  have hC : Fintype.card C = num c := num_subtype _
  have low (i : R) (e : ℕ) (h : Fintype.card Y + e ≤ num (A i) + num r) :
      e ≤ (B i).card := by
    have le : Fintype.card C ≤ (B i).card + (Fintype.card Y - num (A i)) :=
      num_degree (k:=Fintype.card Y - num (A i)) c (A i) (by omega)
    have := num_bound (A i)
    omega
  have hall : ∀ s : Finset R, s.card ≤ (s.biUnion B).card := by
    intro s
    by_cases small : s.card ≤ k
    · by_cases ex : ∃ i ∈ s, ¬rare i
      · obtain ⟨i,hi,h⟩ := ex
        exact (small.trans (low i k (ordinary i i.property h))).trans
          (card_le_card (fun j hj => mem_biUnion.mpr ⟨i,hi,hj⟩))
      have sb : s.card ≤ b := by
        apply le_trans _ few
        unfold num
        exact card_le_card_of_injOn Subtype.val
          (fun i hi => mem_filter.mpr ⟨mem_univ _,by
            by_contra h; exact ex ⟨i,hi,h⟩⟩) Subtype.val_injective.injOn
      rcases s.eq_empty_or_nonempty with rfl|⟨i,hi⟩
      · simp
      exact (sb.trans (low i b (left i i.property))).trans
        (card_le_card (fun j hj => mem_biUnion.mpr ⟨i,hi,hj⟩))
    have all : s.biUnion B = univ := by
      apply eq_univ_of_forall
      intro j
      by_contra none
      have sub : D j ⊆ sᶜ := fun i hi => mem_compl.mpr fun h =>
        none (mem_biUnion.mpr ⟨i,h,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩⟩)
      have le := card_le_card sub
      rw [card_compl] at le
      have rb : Fintype.card R ≤ (D j).card + k :=
        num_degree r (fun i => A i j) (right j j.property)
      have := card_le_univ s
      omega
    rw [all,card_univ,hC,← size,← hR]
    exact card_le_univ _
  obtain ⟨f,inj,hA⟩ := (all_card_le_biUnion_card_iff_existsInjective' B).mp hall
  have hf : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by omega⟩
  let m (i : X) (j : Y) := ∃ a : R, a.val = i ∧ (f a).val = j
  refine ⟨m,?_,?_,?_⟩
  · rintro i j ⟨a,rfl,rfl⟩
    exact (mem_filter.mp (hA a)).2
  · intro i
    by_cases hi : r i
    · simp only [hi,bit_true]
      refine num_of_unique (x := (f ⟨i,hi⟩).val) ⟨⟨i,hi⟩,rfl,rfl⟩ ?_
      rintro j ⟨a,ha,rfl⟩
      rw [show a = (⟨i,hi⟩ : R) from Subtype.ext ha]
    · have hn (j : Y) : ¬ m i j := by rintro ⟨a,rfl,_⟩; exact hi a.property
      simp [hi,num,hn]
  · intro j
    by_cases hj : c j
    · simp only [hj,bit_true]
      obtain ⟨a,ha⟩ := hf.2 ⟨j,hj⟩
      refine num_of_unique (x := a.val) ⟨a,rfl,congrArg Subtype.val ha⟩ ?_
      rintro i ⟨b,rfl,hb⟩
      rw [hf.1 (show f b = f a by rw [ha]; exact Subtype.ext hb)]
    · have hn (i : X) : ¬ m i j := by rintro ⟨a,_,rfl⟩; exact hj (f a).property
      simp [hj,hn]


end RotaSmallExcess
