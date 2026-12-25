module
public import RotaSmallExcess.Order
public import RotaSmallExcess.FrequencyTest

@[expose] public section
namespace RotaSmallExcess
open Finset
open scoped Classical

def CrossingCase (n q t : ℕ) (d : ℕ → ℕ) : Prop :=
  2308*n < 10000*(q+t) ∧ 10000*(q+t) ≤ 2602*n ∧ 53*n < 1000*q ∧
    ∀ i < q+t, 2306*n < 10000*d i

def OrdinaryCase (n q t : ℕ) : Prop :=
  10000*(q+t) ≤ 2308*n ∧ 10000*t ≤ 1778*n

/-- Deterministic size bounds on a proposed pair of deletion sets. -/
structure GoodSplit {X Y Z : Type} [Fintype X] [Fintype Y]
    (n t : ℕ) (G : Graph X Y Z) (c : Z → Prop) (r : X → Prop) (s : Y → Prop) : Prop where
  nr : num r = t
  ns : num s = t
  dx : ∀ i, r i → 1000*num (fun j => ¬G.xy i j ∧ s j) ≤ 231*t
  dy : ∀ j, s j → 1000*num (fun i => ¬G.xy i j ∧ r i) ≤ 231*t
  sx : ∀ i, ¬r i → 769*(n-t) ≤ 1000*num (fun j => G.xy i j ∧ ¬s j)
  sy : ∀ j, ¬s j → 769*(n-t) ≤ 1000*num (fun i => G.xy i j ∧ ¬r i)
  rx : ∀ l, c l → |(num (fun i => G.xz i l ∧ r i):ℝ) -
    (num (fun i => G.xz i l):ℝ)*t/n| ≤ 0.000001*n
  ry : ∀ l, c l → |(num (fun j => G.yz j l ∧ s j):ℝ) -
    (num (fun j => G.yz j l):ℝ)*t/n| ≤ 0.000001*n

/-- Outside the next 14.5 percent of labels, one label is enough
for a small Hall subset. This holds at either type of cutoff. -/
theorem commonFrequency {n q t : ℕ} {d : ℕ → ℕ}
    (mono : Antitone d) (total : ∑ i ∈ range (n+q), d i = q*n)
    (large : 10^6 ≤ n) (budget : 50*q ≤ 3*n)
    (lo : 170799*n ≤ 1000000*t) (hi : 10000*t ≤ 2002*n)
    (kind : OrdinaryCase n q t ∨ CrossingCase n q t d)
    (j : ℕ) (late : q+t+145*n/1000 ≤ j) : d j + 2*(q+t+t) ≤ n := by
  let b := 145*n/1000
  have hb : 14499*n ≤ 100000*b := by omega
  have first : (∑ i ∈ range (q+t), d i) + b*d j ≤ q*n := by
    rw [← total]
    apply le_trans _ (sum_le_sum_of_subset (range_mono (show q+t+b ≤ n+q by omega)))
    rw [sum_range_add d (q+t) b]
    apply Nat.add_le_add_left
    rw [show b*d j = ∑ _ ∈ range b, d j by simp]
    exact sum_le_sum fun i hi => mono (by have := mem_range.mp hi;omega)
  rcases kind with h|h
  · unfold OrdinaryCase at h
    have cap : (q+t)*d j ≤ ∑ i ∈ range (q+t), d i := by
      calc
        _ = ∑ _ ∈ range (q+t), d j := by simp
        _ ≤ _ := sum_le_sum fun i hi => mono (by have := mem_range.mp hi;omega)
    have upper : 100*d j ≤ 16*n := by
      by_contra! bad
      have a := Nat.mul_le_mul_left n (show 100*q ≤ 16*(q+t+b) by omega)
      nlinarith only [a,cap,first,Nat.mul_lt_mul_of_pos_left bad
        (show 0 < q+t+b by omega)]
    omega
  unfold CrossingCase at h
  have low : (q+t)*(2306*n) ≤ 10000*∑ i ∈ range (q+t), d i := by
    rw [mul_sum]
    calc
      _ = ∑ _ ∈ range (q+t), 2306*n := by simp
      _ ≤ _ := sum_le_sum fun i hi => (h.2.2.2 i (mem_range.mp hi)).le
  have upper : 100*d j ≤ 7*n := by
    by_contra! bad
    have z : 10000*q ≤ 2306*(q+t)+700*b := by omega
    nlinarith only [first,low,Nat.mul_le_mul_right n z,
      Nat.mul_lt_mul_of_pos_left bad (show 0 < b by omega)]
  omega

end RotaSmallExcess
