module
public import RotaSmallExcess.Grid

@[expose] public section
namespace RotaSmallExcess
open Finset
open scoped Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

/-- The preselected triangles have no repeated edges and are supported
inside the two designated sets of deleted vertices. -/
structure Preplaced (G : Graph X Y Z) (r : X → Prop) (s : Y → Prop)
    (P : X → Y → Z → Prop) : Prop where
  xy : ∀ i j, num (P i j) ≤ bit (G.xy i j)
  xz : ∀ i l, num (fun j => P i j l) ≤ bit (G.xz i l)
  yz : ∀ j l, num (fun i => P i j l) ≤ bit (G.yz j l)
  inside : ∀ i j l, P i j l → r i ∧ s j

def leftover (G : Graph X Y Z) (P : X → Y → Z → Prop) : Graph X Y Z where
  xy i j := G.xy i j ∧ num (P i j) = 0
  xz i l := G.xz i l ∧ num (fun j => P i j l) = 0
  yz j l := G.yz j l ∧ num (fun i => P i j l) = 0

private theorem addLine {p q : X → Prop} {a : Prop} (hp : num p ≤ bit a)
    (hq : num q = bit (a ∧ num p = 0)) : num (fun i => p i ∨ q i) = bit a := by
  have sep (i) (hi : p i) (hj : q i) : False := by
    have hg := num_pos.mpr ⟨i,hi⟩
    have hf := num_pos.mpr ⟨i,hj⟩
    rw [hq] at hf
    simp [hg.ne'] at hf
  rw [num_union sep,hq]
  by_cases h : num p = 0
  · simp [h]
  simp only [h,and_false,bit_false,add_zero]
  have := bit_le a
  omega

private theorem removeLine {a : X → Prop} {p : X → Y → Prop}
    (ok : ∀ i, num (p i) ≤ bit (a i)) :
    num (fun i => a i ∧ num (p i) = 0) + ∑ i, num (p i) = num a := by
  rw [num_sum,← sum_add_distrib,num_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : num (p i) = 0
  · simp [h]
  simp only [h,and_false,bit_false,zero_add]
  have := ok i
  have := bit_le (a i)
  omega

private theorem sameDegree {a : X → Prop} {b : Y → Prop} {p : X → Y → Prop}
    (ok : ∀ i, num (p i) ≤ bit (a i))
    (ok' : ∀ j, num (fun i => p i j) ≤ bit (b j))
    (same : num a = num b) :
    num (fun i => a i ∧ num (p i) = 0) =
    num (fun j => b j ∧ num (fun i => p i j) = 0) := by
  have h := removeLine ok
  rw [num_exchange p,same] at h
  exact Nat.add_right_cancel (h.trans (removeLine ok').symm)

variable {G : Graph X Y Z} {r : X → Prop} {s : Y → Prop} {P : X → Y → Z → Prop}

theorem Preplaced.restore (h : Preplaced G r s P)
    (sol : Decomposes (leftover G P)) : Decomposes G := by
  obtain ⟨Q,hQ⟩ := sol
  exact ⟨fun i j l => P i j l ∨ Q i j l,
    fun i j => addLine (h.xy i j) (hQ.xy i j),
    fun i l => addLine (h.xz i l) (hQ.xz i l),
    fun j l => addLine (h.yz j l) (hQ.yz j l)⟩

/-- A preselected cell saves exactly one of the incidences that the
row and column elimination estimates would otherwise charge twice. -/
theorem Preplaced.saving (h : Preplaced G r s P) (l : Z) :
    num (fun j => (leftover G P).yz j l ∧ s j) + (∑ j, num (fun i => P i j l)) =
    num (fun j => G.yz j l ∧ s j) := by
  have ok (j) : num (fun i => P i j l) ≤ bit (G.yz j l ∧ s j) := by
    by_cases hj : s j
    · simpa [hj] using h.yz j l
    have z : ∀ i, ¬ P i j l := fun i e => hj (h.inside i j l e).2
    simp [z]
  simpa only [leftover,and_right_comm] using removeLine ok

theorem Preplaced.reduce {n t D U N₀ e B : ℕ} {test : ℕ → ℕ → Prop}
    (h : Preplaced G r s P) (external : TriangleBound test N₀)
    (nx : Fintype.card X = n) (ny : Fintype.card Y = n)
    {c : Z → Prop} (nc : num c = n-t) (nr : num r = t) (ns : num s = t)
    (up : 0 < U) (dp : 0 < D) (cap : n-t ≤ U+e) (dense : 2*(n-t-D) ≤ U)
    (bound : test (n-t) D) (enough : N₀ ≤ n-t)
    (bal : Balanced G (fun _ => True) (fun _ => True) c 0 0 0)
    (x : ∀ i, U ≤ num (fun j => G.xy i j ∧ ¬s j))
    (x' : ∀ i, ¬r i → D ≤ num (fun j => G.xy i j ∧ ¬s j))
    (y : ∀ j, U ≤ num (fun i => G.xy i j ∧ ¬r i))
    (y' : ∀ j, ¬s j → D ≤ num (fun i => G.xy i j ∧ ¬r i))
    (z : ∀ l, c l → D + num (fun j => G.yz j l ∧ s j) ≤
      num (fun i => G.xz i l ∧ ¬r i) + ∑ j, num (fun i => P i j l))
    (rare : Z → Prop) (few : num rare ≤ B) (weak : n+B ≤ D+U)
    (strong : ∀ l, c l → ¬ rare l → n+e ≤ num (fun i => G.xz i l ∧ ¬r i) + U) :
    Decomposes G := by
  let H := leftover G P
  have sx i : num (fun j => H.xy i j ∧ ¬s j) = num (fun j => G.xy i j ∧ ¬s j) := by
    apply num_ext
    intro j
    refine ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,?_⟩,t.2⟩⟩
    have z : ∀ l, ¬ P i j l := fun l e => t.2 (h.inside i j l e).2
    exact Nat.eq_zero_of_not_pos (fun he => z _ (num_pos.mp he).choose_spec)
  have sy j : num (fun i => H.xy i j ∧ ¬r i) = num (fun i => G.xy i j ∧ ¬r i) := by
    apply num_ext
    intro i
    refine ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,?_⟩,t.2⟩⟩
    have z : ∀ l, ¬ P i j l := fun l e => t.2 (h.inside i j l e).1
    exact Nat.eq_zero_of_not_pos (fun he => z _ (num_pos.mp he).choose_spec)
  have sz l : num (fun i => H.xz i l ∧ ¬r i) = num (fun i => G.xz i l ∧ ¬r i) := by
    apply num_ext
    intro i
    refine ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,?_⟩,t.2⟩⟩
    have z : ∀ j, ¬ P i j l := fun j e => t.2 (h.inside i j l e).1
    simp [z]
  have zz l (hl : c l) : D + num (fun j => H.yz j l ∧ s j) ≤
      num (fun i => H.xz i l ∧ ¬r i) := by
    rw [sz]
    have a := z l hl
    rw [← h.saving,← add_assoc] at a
    exact Nat.le_of_add_le_add_right a
  have Y j : U ≤ num (fun i => H.xy i j ∧ ¬r i) := by rw [sy];exact y j
  have hb : Balanced H (fun _ => True) (fun _ => True) c U U D := by
    refine ⟨⟨fun i => sameDegree (h.xy i) (h.xz i) (bal.x.eq i),?_,by simp⟩,
      ⟨fun j => sameDegree (fun i => h.xy i j) (h.yz j) (bal.y.eq j),?_,by simp⟩,
      ⟨fun l => sameDegree (fun i => h.xz i l) (fun j => h.yz j l) (bal.z.eq l),?_,?_⟩⟩
    · intro i _
      have ux : U ≤ num (fun j => H.xy i j ∧ ¬s j) := by rw [sx];exact x i
      exact ux.trans (num_mono fun _ t => t.1)
    · exact fun j _ => (Y j).trans (num_mono fun _ t => t.1)
    · intro l hl
      exact ((Nat.le_add_right _ _).trans (zz l hl)).trans (num_mono fun _ t => t.1)
    intro l hl
    exact Nat.eq_zero_of_le_zero ((num_mono (fun i t => t.1)).trans (bal.z.off l hl).le)
  exact h.restore (rareReduction external nx ny nc r s nr ns up dp cap dense bound enough hb
    (fun i hi => by rw [sx];exact x' i hi) Y (fun j hj => by rw [sy];exact y' j hj) zz
    rare few weak (fun l hl hf => by rw [sz];exact strong l hl hf))

end RotaSmallExcess
