module
public import RotaSmallExcess.Order
public import RotaSmallExcess.Schedule

@[expose] public section
namespace RotaSmallExcess.Crossing
open Finset
open scoped Classical
noncomputable section

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  {r : X → Prop} {s : Y → Prop} {A m : X → Y → Prop}

theorem requests (h : Matches r s A m) {i j} (use : m i j) : r i ∧ s j := by
  have hl : 0 < num (m i) := num_pos.mpr ⟨j,use⟩
  have hr : 0 < num (fun x => m x j) := num_pos.mpr ⟨i,use⟩
  rw [h.row] at hl
  rw [h.col] at hr
  constructor <;> by_contra bad
  · simp [bad] at hl
  · simp [bad] at hr

/-- The forbidden counts are only inside the active opposite set. -/
theorem blocked (size : num r = num s) (A : X → Y → Prop)
    (test : ∀ i, r i → ∀ j, s j →
      num (fun y => s y ∧ ¬A i y) + num (fun x => r x ∧ ¬A x j) ≤ num r) :
    ∃ m, Matches r s A m := by
  let E (i : X) (j : Y) := r i ∧ s j → A i j
  let D (j : Y) := num (fun x => ¬E x j)
  let k := univ.sup D
  have left (i) (hi : r i) : Fintype.card Y + k ≤ num (E i) + num r := by
    have co := num_not (E i)
    have low : num (fun y => ¬E i y) ≤ num s := by
      apply num_mono; intro y h; exact of_not_not fun b => h (fun p => False.elim (b p.2))
    have mul : num (fun y => ¬E i y) + k ≤ num r := by
      have low' : num (fun y => ¬E i y) ≤ num r := low.trans size.ge
      rw [Nat.add_comm,← Nat.le_sub_iff_add_le low']
      apply Finset.sup_le
      intro j _
      by_cases hj : s j
      · have x := test i hi j hj
        have a : num (fun y => ¬E i y) = num (fun y => s y ∧ ¬A i y) :=
          num_ext fun y => by simp [E,hi]
        have b : D j = num (fun x => r x ∧ ¬A x j) := num_ext fun x => by simp [E,hj]
        omega
      simp [D,E,hj]
    omega
  obtain ⟨m,h⟩ := rareMatching (k:=k) (A:=E) (b:=0) size (fun _ => False) (by simp)
    (fun i hi => by have := left i hi; omega) (fun i hi _ => left i hi)
    (fun j _ => by
      have le : D j ≤ k := le_sup (f:=D) (mem_univ j)
      have eq := num_not (fun x => E x j)
      unfold D at le
      omega)
  exact ⟨m,fun i j p => h.inside i j p (requests h p),h.row,h.col⟩


def gone (B r : X → Prop) (i : X) := B i ∧ r i
def kept (B r : X → Prop) (i : X) := B i ∧ ¬r i
def stay (B r b : X → Prop) (i : X) := kept B r i ∧ ¬b i

variable {B b : X → Prop} {C c : Y → Prop}

private theorem line_three (x y z : Y → Prop) (p d e : Prop)
    (sub : e → p ∧ ¬d)
    (a : num x = bit (p ∧ d)) (b : num y = bit e) (c : num z = bit ((p ∧ ¬d) ∧ ¬e)) :
    num (fun i => x i ∨ y i ∨ z i) = bit p := by
  have empty (f : Y → Prop) (h : num f = 0) (j) : ¬f j :=
    fun hj => (Nat.ne_of_gt (num_pos.mpr ⟨j,hj⟩)) h
  by_cases he : e
  · obtain ⟨hp,hd⟩ := sub he
    simp [he,hd] at a c
    simpa [empty x a,empty z c,hp,he] using (show num y = bit e from b)
  simp [he] at b
  by_cases hd : d
  · simp [hd] at c
    simpa [empty y b,empty z c,hd] using a
  simp [hd] at a
  simpa [empty x a,empty y b,hd,he] using c

theorem combine {l d e : X → Y → Prop}
    (sub : ∀ i, b i → kept B r i) (sub' : ∀ j, c j → kept C s j)
    (one : Matches (gone B r) c A l)
    (two : Matches b (gone C s) A d)
    (three : Matches (stay B r b) (stay C s c) A e) :
    ∃ m, Matches B C A m ∧ (∀ i, num (fun j => m i j ∧ s j) = bit (b i)) ∧
      (∀ j, num (fun i => m i j ∧ r i) = bit (c j)) := by
  let m (i : X) (j : Y) := l i j ∨ d i j ∨ e i j
  have a (i j) : m i j ∧ s j ↔ d i j := by
    constructor
    · rintro ⟨h|h|h,hj⟩
      · exact False.elim ((sub' j (requests one h).2).2 hj)
      · exact h
      exact False.elim ((requests three h).2.1.2 hj)
    exact fun h => ⟨Or.inr (Or.inl h),(requests two h).2.2⟩
  have a' (i j) : m i j ∧ r i ↔ l i j := by
    constructor
    · rintro ⟨h|h|h,hi⟩
      · exact h
      · exact False.elim ((sub i (requests two h).1).2 hi)
      exact False.elim ((requests three h).1.1.2 hi)
    exact fun h => ⟨Or.inl h,(requests one h).1.2⟩
  refine ⟨m,⟨?_,?_,?_⟩,fun i => (num_ext (a i)).trans (two.row i),
    fun j => (num_ext fun i => a' i j).trans (one.col j)⟩
  · intro i j h
    exact h.elim (one.inside i j) (fun p => p.elim (two.inside i j) (three.inside i j))
  · intro i
    exact line_three _ _ _ _ _ _ (sub i) (one.row i) (two.row i) (three.row i)
  · intro j
    exact (num_ext (q:=fun i => d i j ∨ l i j ∨ e i j) fun i => or_left_comm).trans
      (line_three _ _ _ _ _ _ (sub' j) (two.col j) (one.col j) (three.col j))

theorem staySize (sub : ∀ i, b i → kept B r i) :
    num (stay B r b) + num b + num (gone B r) = num B := by
  have eq := num_split (kept B r) b
  rw [num_ext (q:=b) fun i => ⟨And.right,fun hi => ⟨sub i hi,hi⟩⟩] at eq
  exact (congrArg (fun z => z + num (gone B r)) eq).trans (num_split B r)

end
end RotaSmallExcess.Crossing
