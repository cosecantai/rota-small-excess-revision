module
public import RotaSmallExcess.Triple

@[expose] public section
namespace RotaSmallExcess.Crossing
open Finset
open scoped Classical
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y]

structure Side (u a t : ℝ) (n : ℕ) (w : X → ℝ) : Prop where
  nx : Fintype.card X = n
  large : 10^80 ≤ n
  regime : Regime u a t
  wt : ∀ i, t ≤ w i ∧ w i ≤ u
  mass : (∑ i, (w i - t)) ≤ (a-0.2306*u)*n

/-- Counts of occupied cells on the two sides of the cut. -/
structure Tracks (u a t : ℝ) (n k : ℕ) (w : X → ℝ) (r : X → Prop) (s : Y → Prop)
    (E : X → Y → Prop) (x : X → ℝ) : Prop where
  control : Controlled n k x
  deleted : ∀ i, r i → (num (gone (E i) s):ℝ) ≤ (0.03*t+0.000001)*n
  out : ∀ i, r i → (num (kept (E i) s):ℝ) ≤ (k:ℝ) - 0.03*t*n + 0.000002*n
  top : ∀ i, ¬r i → (num (gone (E i) s):ℝ) ≤
    0.03*t*n + cap u t*((k:ℝ)+1-0.03*n) + 0.000001*n + x i
  low : ∀ i, ¬r i → lower u a t (w i)*num (E i) -
    (lower u a t (w i)-t)*0.03*n - 0.000001*n + x i ≤ (num (gone (E i) s):ℝ)

variable {u a t : ℝ} {n k : ℕ} {w x : X → ℝ} {r : X → Prop} {s : Y → Prop}
    {E m : X → Y → Prop} {B b : X → Prop} {C : Y → Prop}

theorem splitNum (A s : Y → Prop) :
    (num (gone A s):ℝ) + num (kept A s) = num A := by
  exact_mod_cast ((Nat.add_comm _ _).trans (num_split A s) : num (gone A s)+num (kept A s)=num A)

theorem Side.start (h : Side u a t n w) (r : X → Prop) (s : Y → Prop)
    (E : X → Y → Prop) (start : (k:ℝ) ≤ 0.03*n) (near : 0.03*(n:ℝ) ≤ k+1)
    (numk : ∀ i, num (E i) ≤ k)
    (tests : ∀ i, |(num (gone (E i) s):ℝ) - t*num (E i)| ≤ 0.000001*n) :
    Tracks u a t n k w r s E (fun _ => 0) := by
  have tl := h.regime.params.1
  have tv := h.regime.top
  have upper (i) : (num (E i):ℝ) ≤ k := by exact_mod_cast numk i
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold Controlled
    have kn : (k:ℝ) ≤ n := by linarith [show (0:ℝ) ≤ n by positivity]
    have z : (16*((n:ℝ)-k))^2 ≤ (16*(n:ℝ))^2 :=
      pow_le_pow_left₀ (by linarith) (by linarith [show (0:ℝ) ≤ k by positivity]) 2
    simp [energy,h.nx]
    linarith only [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg n),
      show 0 ≤ (n:ℝ)^3 by positivity,show 0 ≤ (k:ℝ)*n^2 by positivity]
  · intro i _
    linarith only [(abs_le.mp (tests i)).2,mul_le_mul_of_nonneg_left ((upper i).trans start) (show 0 ≤ t by linarith)]
  · intro i _
    have big : (10:ℝ)^80 ≤ n := by exact_mod_cast h.large
    have hz := mul_le_mul_of_nonneg_left (upper i) (show 0 ≤ 1-t by linarith)
    linarith only [(abs_le.mp (tests i)).1,hz,splitNum (E i) s,
      mul_le_mul_of_nonneg_left near (show 0 ≤ t by linarith),big,tv]
  · intro i _
    linarith only [(abs_le.mp (tests i)).2,
      mul_le_mul_of_nonneg_left ((upper i).trans start) (show 0 ≤ t by linarith),
      mul_le_mul_of_nonneg_left near (show 0 ≤ cap u t by linarith [h.regime.params.2.1])]
  intro i _
  have hi := (h.regime.limits (h.wt i).1 (h.wt i).2).1
  linarith only [(abs_le.mp (tests i)).1,
    mul_le_mul_of_nonneg_left ((upper i).trans start) (sub_nonneg.mpr hi)]


theorem Tracks.advance (z : Tracks u a t n k w r s E x)
    {E' : X → Y → Prop} {p : X → ℝ}
    (cp : 0 ≤ cap u t) (move : Schedule u a t w (kept B r) p) (sub : ∀ i, b i → kept B r i)
    (control : Controlled n (k+1) (fun i => x i + (bit (b i)-p i)))
    (rows : ∀ i, num (E' i) = num (E i) + bit (B i))
    (del : ∀ i, num (gone (E' i) s) = num (gone (E i) s)+bit (b i)) :
    Tracks u a t n (k+1) w r s E' (fun i => x i + (bit (b i)-p i)) := by
  have dg (i) (hi : r i) : num (gone (E' i) s) = num (gone (E i) s) := by
    have no : ¬ b i := fun a => (sub i a).2 hi
    simp [del,no]
  refine ⟨control,fun i hi => by rw [dg i hi];exact z.deleted i hi,?_,?_,?_⟩
  · intro i hi
    have eq := splitNum (E' i) s
    rw [dg i hi,rows,Nat.cast_add] at eq
    have le : (bit (B i):ℝ) ≤ 1 := by exact_mod_cast bit_le (B i)
    rw [Nat.cast_succ]
    linarith only [eq,le,splitNum (E i) s,z.out i hi]
  · intro i hi
    have v := (move i).2
    rw [del,Nat.cast_add,Nat.cast_succ]
    have up : p i ≤ cap u t := by
      split at v
      · exact v
      next h =>
        exact v.trans cp
    linarith only [up,z.top i hi]
  · intro i hi
    have v := (move i).1
    rw [del,rows,Nat.cast_add,Nat.cast_add]
    have low : lower u a t (w i)*bit (B i) ≤ p i := by
      by_cases h : B i <;> simpa [kept,h,hi] using v
    linarith only [low,z.low i hi]

theorem Tracks.bounds (z : Tracks u a t n k w r s E x) (h : Side u a t n w)
    (near : 0.03*(n:ℝ) ≤ k+1) (endk : k ≤ n) (numk : ∀ i, num (E i) ≤ k)
    (i : X) (hi : ¬r i) :
    (num (gone (E i) s):ℝ) ≤ 0.03*t*n + cap u t*((k:ℝ)+1-0.03*n) + 0.000002*n ∧
    (num (kept (E i) s):ℝ) ≤ (1-t)*((k:ℝ)+1) + 0.000002*n := by
  have le := abs_le.mp (z.control.small h.large endk i)
  refine ⟨by linarith only [le.2,z.top i hi],?_⟩
  have s₁ : (num (E i):ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast (numk i).trans (Nat.le_succ k)
  have lim := h.regime.limits (h.wt i).1 (h.wt i).2
  have lt : lower u a t (w i) ≤ 1 := by linarith [lim.2,h.regime.params.2.2.1]
  linarith only [splitNum (E i) s,le.1,z.low i hi,
    mul_le_mul_of_nonneg_left s₁ (sub_nonneg.mpr lt),mul_le_mul_of_nonneg_left near (sub_nonneg.mpr lim.1)]

theorem Tracks.finish (z : Tracks u a t n k w r s E x) (h : Side u a t n w)
    (endk : k ≤ n) (size : ∀ i, (num (E i):ℝ) = w i*n)
    (i : X) (hi : ¬r i) :
    (num (kept (E i) s):ℝ) ≤ 0.231*(1-t)*n := by
  have le := abs_le.mp (z.control.small h.large endk i)
  have bound := h.regime.survive (h.wt i).1 (h.wt i).2 (le_refl _)
  have eq := splitNum (E i) s
  have lo := z.low i hi
  rw [size] at eq lo
  have np : (0:ℝ) ≤ n := by positivity
  linarith only [eq,lo,le.1,mul_le_mul_of_nonneg_right bound np,
    mul_le_mul_of_nonneg_right h.regime.top np,np]


structure Route (u a t : ℝ) (n k : ℕ) (w : X → ℝ) (r : X → Prop)
    (E : X → Y → Prop) (x : X → ℝ) (B b : X → Prop) (p : X → ℝ) (m : ℕ) : Prop where
  move : Schedule u a t w (kept B r) p
  sub : ∀ i, b i → kept B r i
  exactSize : num b = m
  control : Controlled n (k+1) (fun i => x i + (bit (b i)-p i))
  pick : ∀ j, (num (fun i => b i ∧ E i j):ℝ) ≤
    cap u t * num (kept (fun i => E i j) r) + 0.000001*n
  rest : ∀ j, (num (fun i => stay B r b i ∧ E i j):ℝ) ≤
    (1-t)*num (kept (fun i => E i j) r) + 0.000001*n

theorem Tracks.select (z : Tracks u a t n k w r s E x) (h : Side u a t n w)
    (ny : Fintype.card Y = n) (step : k+1 ≤ n)
    (freq : 0.543*n ≤ (num B:ℝ))
    (sample : |(num (gone B r):ℝ)-t*num B| ≤ 0.000001*n)
    {m : ℕ} (opposite : |(m:ℝ)-t*num B| ≤ 0.000001*n) :
    ∃ b p, Route u a t n k w r E x B b p m := by
  have rows : |(num (kept B r):ℝ)-(1-t)*num B| ≤ 0.000001*n := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp sample).1,(abs_le.mp sample).2,splitNum B r]
  obtain ⟨p,mov,tot⟩ := h.regime.interpolate (kept B r) w (by positivity) h.wt h.mass freq rows opposite
  let F (j : Y) := kept (fun i => E i j) r
  obtain ⟨b,hb,fix,tests,ctl⟩ := z.control.next h.large step h.nx (by omega : Fintype.card Y ≤ 3*n)
    F p (mov.box h.regime h.wt) tot
  have sub := mov.subset fix
  refine ⟨b,p,mov,sub,hb,ctl,?_,?_⟩
  · intro j
    have eq : num (fun i => b i ∧ E i j) = num (fun i => b i ∧ F j i) := by
      exact num_ext fun i => ⟨fun hi => ⟨hi.1,hi.2,(sub i hi.1).2⟩,fun hi => ⟨hi.1,hi.2.1⟩⟩
    rw [eq]
    exact (mov.tests h.regime h.wt (F j) sub (tests j)).1
  · intro j
    have eq : num (fun i => stay B r b i ∧ E i j) =
        num (fun i => (kept B r i ∧ ¬b i) ∧ F j i) := by
      exact num_ext fun i => ⟨fun hi => ⟨hi.1,hi.2,hi.1.1.2⟩,fun hi => ⟨hi.1,hi.2.1⟩⟩
    rw [eq]
    exact (mov.tests h.regime h.wt (F j) sub (tests j)).2

end
end RotaSmallExcess.Crossing
