module
public import RotaSmallExcess.Crossing
public import RotaSmallExcess.Incidence
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace RotaSmallExcess.Crossing
open Finset
open scoped Classical
noncomputable section

/-- The remaining rounds are counted by r. -/
def pot (r x : ℝ) := (x^2+16*r)^3
def slope (r x : ℝ) := 6*x*(x^2+16*r)^2

theorem pot_step {r d : ℝ} (x : ℝ) (hr : 0 ≤ r) (hd : |d| ≤ 1) :
    pot r (x+d) ≤ pot (r+1) x + slope r x*d := by
  have dd : d^2 ≤ 1 := by nlinarith [(abs_le.mp hd).1,(abs_le.mp hd).2]
  let a := x^2+16*r
  let u := 2*x*d+1
  have ha : 0 ≤ a := by unfold a; positivity
  have hu : u ≤ a + 4 := by unfold u a; nlinarith [sq_nonneg (x-d)]
  have h₂ : u^2 ≤ 8*a+2 := by
    unfold u a
    nlinarith only [hr, mul_le_mul_of_nonneg_left dd (sq_nonneg x), sq_nonneg (2*x*d-1)]
  have h : (x+d)^2 + 16*r ≤ a+u := by unfold a u; linarith
  apply le_trans (pow_le_pow_left₀ (by positivity) h 3)
  have m := mul_le_mul_of_nonneg_right hu (sq_nonneg u)
  have m' := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 4*(a+1) by positivity)
  rw [show pot (r+1) x = (a+16)^3 by unfold pot a; ring,
    show slope r x*d = 3*a^2*(u-1) by unfold slope a u; ring]
  linarith only [m,m',ha,sq_nonneg a]


variable {X I : Type} [Fintype X] [Fintype I]

def score (w p : X → ℝ) : ℝ := ∑ i, w i * p i

def line (p : X → ℝ) (i j : X) (d : ℝ) (k : X) : ℝ :=
  p k + (if k = i then d else 0) - (if k = j then d else 0)

theorem score_line (w p : X → ℝ) (i j : X) (d : ℝ) :
    score w (line p i j d) = score w p + (w i - w j)*d := by
  simp [score,line,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  ring

def err (F : I → X → Prop) (p q : X → ℝ) (a : I) : ℝ :=
  score (fun i => if F a i then 1 else 0) q - score (fun i => if F a i then 1 else 0) p

def testPot (F : I → X → Prop) (p q w : X → ℝ) (r : ℝ) : ℝ :=
  10^48 * (∑ a, pot r (err F p q a)) + score w q

def grad (F : I → X → Prop) (p q w : X → ℝ) (r : ℝ) (i : X) : ℝ :=
  10^48 * (∑ a, slope r (err F p q a) * (if F a i then 1 else 0)) + w i

theorem descent (F : I → X → Prop) (p q w : X → ℝ) {r : ℝ} (hr : 0 ≤ r)
    {i j : X} {d : ℝ} (hd : 0 ≤ d) (hi : d ≤ 1)
    (le : grad F p q w r i ≤ grad F p q w r j) :
    testPot F p (line q i j d) w r ≤ testPot F p q w (r+1) := by
  have h (a : I) : pot r (err F p (line q i j d) a) ≤
      pot (r+1) (err F p q a) +
        ((slope r (err F p q a) * (if F a i then 1 else 0)) -
        (slope r (err F p q a) * (if F a j then 1 else 0)))*d := by
    let b : ℝ := ((if F a i then (1:ℝ) else 0) - (if F a j then 1 else 0))*d
    have hb : |b| ≤ 1 := by
      unfold b
      rw [abs_le]
      split_ifs <;> constructor <;> linarith
    have hstep : err F p (line q i j d) a = err F p q a + b := by
      unfold err b
      rw [score_line]
      ring
    rw [hstep,← mul_sub,mul_assoc]
    exact pot_step _ hr hb
  have hsum := sum_le_sum (s:=univ) fun a _ => h a
  rw [sum_add_distrib,←sum_mul,sum_sub_distrib] at hsum
  unfold grad at le
  unfold testPot
  rw [score_line]
  linarith only [hsum,mul_le_mul_of_nonneg_right le hd]

def flex (q : X → ℝ) (i : X) := 0 < q i ∧ q i < 1

private theorem integral {q : X → ℝ} {m : ℕ} (box : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (tot : ∑ i, q i = m) {i : X} (h : flex q i) :
    ∃ j, flex q j ∧ j ≠ i := by
  by_contra! bad
  let b (k : X) := q k = 1
  have hz (k : X) : q k = (bit (b k):ℝ) + if k=i then q i else 0 := by
    by_cases hk : k = i
    · subst k
      simp [b,h.2.ne]
    have hn : ¬flex q k := fun h' => hk (bad k h')
    unfold flex at hn
    obtain hl|hu := not_and_or.mp hn
    · have he := (box k).1.antisymm' (le_of_not_gt hl)
      simp [b,hk,he]
    · have he := (box k).2.antisymm (le_of_not_gt hu)
      simp [b,hk,he]
  have z : (m:ℝ) = (num b:ℝ) + q i := by
    have e := sum_congr (s₁:=univ) rfl fun k _ => hz k
    rw [tot,sum_add_distrib] at e
    rw [num_sum,Nat.cast_sum]
    simpa using e
  have a : num b < m := by exact_mod_cast (show (num b:ℝ)<m by linarith [h.1])
  have b' : m < num b + 1 := by
    exact_mod_cast (show (m:ℝ)<num b+1 by linarith [h.2])
  omega


private theorem pivot (g q : X → ℝ) {m : ℕ} (box : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (tot : ∑ i, q i = m) (active : 0 < num (flex q)) :
    ∃ i j d, 0 ≤ d ∧ d ≤ 1 ∧ g i ≤ g j ∧
      (∀ x, 0 ≤ line q i j d x ∧ line q i j d x ≤ 1) ∧
      (∑ x, line q i j d x) = m ∧
      (∀ x, ¬flex q x → line q i j d x = q x) ∧
      num (flex (line q i j d)) < num (flex q) := by
  obtain ⟨a,ha⟩ := num_pos.mp active
  obtain ⟨b,hb,ne⟩ := integral box tot ha
  obtain ⟨i,j,hi,hj,nij,hg⟩ : ∃ i j, flex q i ∧ flex q j ∧ i ≠ j ∧ g i ≤ g j :=
    (le_total (g a) (g b)).elim (fun h => ⟨a,b,ha,hb,ne.symm,h⟩) (fun h => ⟨b,a,hb,ha,ne,h⟩)
  let d := min (1-q i) (q j)
  have dl : 0 ≤ d := le_min (sub_nonneg.mpr hi.2.le) hj.1.le
  have d₁ : d ≤ 1-q i := min_le_left _ _
  have d₂ : d ≤ q j := min_le_right _ _
  have fixed (x) (h : ¬flex q x) : line q i j d x = q x := by
    have xi : x ≠ i := fun e => h (e.symm ▸ hi)
    have xj : x ≠ j := fun e => h (e.symm ▸ hj)
    simp [line,xi,xj]
  refine ⟨i,j,d,dl,d₂.trans hj.2.le,hg,?_,?_,fixed,?_⟩
  · intro x
    by_cases ei : x = i
    · subst x; simp [line,nij]; constructor <;> linarith [hi.1]
    by_cases ej : x = j
    · subst x; simp [line,nij.symm]; constructor <;> linarith [hj.2]
    simpa [line,ei,ej] using box x
  · simp [line,sum_add_distrib,sum_sub_distrib,tot]
  · apply card_lt_card
    have sub : ∀ x, flex (line q i j d) x → flex q x := by
      intro x hx
      by_contra no
      unfold flex at hx
      rw [fixed _ no] at hx
      exact no hx
    constructor
    · exact fun x hx => mem_filter.mpr ⟨mem_univ _,sub x (mem_filter.mp hx).2⟩
    intro back
    rcases min_choice (1-q i) (q j) with left|right
    · have hh := (mem_filter.mp (back (mem_filter.mpr ⟨mem_univ _,hi⟩))).2
      simp [flex,line,nij,d,left] at hh
    · have hh := (mem_filter.mp (back (mem_filter.mpr ⟨mem_univ _,hj⟩))).2
      simp [flex,line,nij.symm,d,right] at hh

private theorem walk (F : I → X → Prop) (p w : X → ℝ) {m : ℕ}
    (k : ℕ) (q : X → ℝ) (box : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (tot : ∑ i, q i = m) (active : num (flex q) ≤ k) :
    ∃ b : X → Prop, num b = m ∧ (∀ i, ¬flex q i → (bit (b i):ℝ) = q i) ∧
      testPot F p (fun i => bit (b i)) w 0 ≤ testPot F p q w k := by
  induction k generalizing q with
  | zero =>
    let b (i : X) := q i = 1
    have h (i : X) : (bit (b i):ℝ) = q i := by
      have z : ¬flex q i := fun hi => Nat.not_lt_of_ge active (num_pos.mpr ⟨i,hi⟩)
      by_cases one : q i = 1
      · simp [b,one]
      have ze : q i = 0 := (box i).1.antisymm' (le_of_not_gt fun pos => z ⟨pos,lt_of_le_of_ne (box i).2 one⟩)
      simp [b,ze]
    refine ⟨b,?_,fun i _ => h i,by simp [h]⟩
    apply Nat.cast_injective (R:=ℝ)
    rw [num_sum,Nat.cast_sum]
    simpa only [h] using tot
  | succ k ih =>
    by_cases less : num (flex q) ≤ k
    · obtain ⟨b,hb,fix,le⟩ := ih q box tot less
      refine ⟨b,hb,fix,le.trans ?_⟩
      unfold testPot
      apply add_le_add_left
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum fun a _ => pow_le_pow_left₀ (by positivity)
        (by push_cast; linarith) 3
    obtain ⟨i,j,d,hd,hi,le,box',tot',fixed,lt⟩ :=
      pivot (grad F p q w k) q box tot (by omega)
    obtain ⟨b,hb,fix,hle⟩ := ih _ box' tot' (by omega)
    refine ⟨b,hb,?_,hle.trans ?_⟩
    · intro x hx
      have he := fixed x hx
      rw [fix x (by unfold flex; rw [he]; exact hx),he]
    rw [Nat.cast_add,Nat.cast_one]
    exact descent F p q w (by positivity) hd hi le


/-- Round the desired crossing probabilities to an exact integer quota,
controlling all adaptive neighbourhood counts and a linear potential. -/
theorem roundTests (F : I → X → Prop) (p w : X → ℝ) {n m : ℕ}
    (large : 10^60 ≤ n) (nx : Fintype.card X = n) (ni : Fintype.card I ≤ 3*n)
    (box : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (tot : ∑ i, p i = m)
    (cost : ∀ i, |w i| ≤ 100*(n:ℝ)^3) :
    ∃ b : X → Prop, num b = m ∧ (∀ i, ¬flex p i → (bit (b i):ℝ) = p i) ∧
      (∀ a, |err F p (fun i => bit (b i)) a| ≤ 0.000001*n) ∧
      score w (fun i => bit (b i)) ≤ score w p + 10^53*(n:ℝ)^2 := by
  let W := fun i => (n:ℝ)^2 * w i
  obtain ⟨b,hb,fix,le⟩ := walk F p W n p box tot ((num_bound _).trans nx.le)
  let q := fun i => (bit (b i):ℝ)
  have sc (z : X → ℝ) : score W z = (n:ℝ)^2*score w z := by
    simp only [score,W,mul_sum,mul_assoc]
  have bound : (10:ℝ)^48 * (∑ a, err F p q a ^ 6) + (n:ℝ)^2*score w q ≤
      10^53*(n:ℝ)^4 + (n:ℝ)^2*score w p := by
    unfold testPot at le
    rw [sc,sc] at le
    change (10:ℝ)^48 * (∑ a, pot 0 (err F p q a)) + (n:ℝ)^2*score w q ≤ _ at le
    have same (a : I) : pot 0 (err F p q a) = err F p q a ^ 6 := by unfold pot; ring
    have st (a : I) : pot n (err F p p a) = 4096*(n:ℝ)^3 := by simp [err,pot]; ring
    simp only [same,st,sum_const,card_univ,nsmul_eq_mul] at le
    have ni' : (Fintype.card I:ℝ) ≤ 3*n := by exact_mod_cast ni
    linarith only [le,mul_le_mul_of_nonneg_right ni' (pow_nonneg (Nat.cast_nonneg n) 3 : 0 ≤ (n:ℝ)^3),
      pow_nonneg (Nat.cast_nonneg n) 4 (M₀:=ℝ)]
  have big : (10:ℝ)^60 ≤ n := by exact_mod_cast large
  have np : (0:ℝ) < n := lt_of_lt_of_le (by norm_num) big
  have nonneg (a) (_ : a ∈ (univ : Finset I)) : 0 ≤ err F p q a ^ 6 := by positivity
  refine ⟨b,hb,fix,?_,?_⟩
  · intro a
    have hcost : score w p - score w q ≤ 100*(n:ℝ)^4 := by
      unfold score
      rw [← sum_sub_distrib]
      calc
        _ ≤ ∑ _ : X, 100*(n:ℝ)^3 := by
          apply sum_le_sum
          intro i _
          rw [←mul_sub]
          have hi : |p i - q i| ≤ 1 := by
            have hq : q i ≤ 1 := by unfold q; exact_mod_cast bit_le (b i)
            have hp : 0 ≤ q i := by unfold q; positivity
            exact abs_le.mpr (by constructor <;> linarith [(box i).1,(box i).2])
          apply le_trans (le_abs_self _)
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) hi).trans (cost i)
        _ = _ := by simp [nx];ring
    have one := single_le_sum nonneg (mem_univ a)
    have hl : (10:ℝ)^60*(n:ℝ)^4 ≤ (n:ℝ)^6 := by
      nlinarith only [mul_le_mul_of_nonneg_right (show (10:ℝ)^60 ≤ (n:ℝ)^2 by nlinarith) (pow_nonneg np.le 4)]
    apply le_of_not_gt
    intro bad
    have power := pow_lt_pow_left₀ bad (by positivity) (show (6:ℕ) ≠ 0 by decide)
    rw [Even.pow_abs (by decide : Even 6)] at power
    linarith only [one,bound,hl,power,mul_le_mul_of_nonneg_left hcost (sq_nonneg (n:ℝ)),pow_nonneg np.le 6]
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos np)
    change (n:ℝ)^2 * score w q ≤ _
    linarith only [bound,sum_nonneg nonneg]


def energy (r x : ℝ) := (x^2 + 16*r)^2
def price (r x : ℝ) := 4*x*(x^2+16*r)

theorem energy_step {r d : ℝ} (x : ℝ) (hr : 0 ≤ r) (hd : |d| ≤ 1) :
    energy r (x+d) ≤ energy (r+1) x + price r x*d := by
  have dd : d^2 ≤ 1 := by nlinarith [(abs_le.mp hd).1,(abs_le.mp hd).2]
  have h : (x+d)^2+16*r ≤ x^2+16*r+2*x*d+1 := by linarith
  apply le_trans (pow_le_pow_left₀ (by positivity) h 2)
  unfold energy price
  nlinarith only [hr, mul_le_mul_of_nonneg_left dd (sq_nonneg x),sq_nonneg (x-d),dd,sq_nonneg x]

def Controlled (n k : ℕ) (x : X → ℝ) : Prop :=
  (∑ i, energy ((n:ℝ)-k) (x i)) ≤ 10^53*((k:ℝ)+n)*n^2

theorem controlled_zero {n : ℕ} (nx : Fintype.card X = n)  :
    Controlled n 0 (fun _ : X => 0) := by
  simp [Controlled,energy,nx]
  linarith only [show 0 ≤ (n:ℝ)^3 by positivity]

theorem Controlled.small {n k : ℕ} {x : X → ℝ} (h : Controlled n k x)
    (large : 10^80 ≤ n) (hk : k ≤ n) (i : X) :
    |x i| ≤ 0.000001*n := by
  have big : (10:ℝ)^80 ≤ n := by exact_mod_cast large
  have kn : (k:ℝ) ≤ n := by exact_mod_cast hk
  have one := (single_le_sum (s:=univ) (f:=fun j => energy ((n:ℝ)-k) (x j))
    (fun j _ => sq_nonneg _) (mem_univ i)).trans h
  have z : (x i)^4 ≤ energy ((n:ℝ)-k) (x i) := by
    rw [show (x i)^4 = ((x i)^2)^2 by ring]
    exact pow_le_pow_left₀ (sq_nonneg _) (by linarith) 2
  by_contra! bad
  have power := pow_lt_pow_left₀ bad (by positivity) (show (4:ℕ) ≠ 0 by decide)
  rw [Even.pow_abs (by decide : Even 4)] at power
  linarith only [one,z,power,
    mul_le_mul_of_nonneg_right (show (k:ℝ)+n ≤ 2*n by linarith) (sq_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_right big (show 0 ≤ (n:ℝ)^3 by positivity),
    show 0 ≤ (n:ℝ)^3 by positivity]


/-- At each step choose exactly m vertices while keeping their cumulative
errors small. Tests may depend on the preceding steps. -/
theorem Controlled.next {n k m : ℕ} {x : X → ℝ} (h : Controlled n k x)
    (large : 10^80 ≤ n) (hk : k+1 ≤ n)
    (nx : Fintype.card X = n) (ni : Fintype.card I ≤ 3*n)
    (F : I → X → Prop) (p : X → ℝ) (box : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (tot : ∑ i, p i = m) :
    ∃ b : X → Prop, num b = m ∧ (∀ i, ¬flex p i → (bit (b i):ℝ) = p i) ∧
      (∀ a, |err F p (fun i => bit (b i)) a| ≤ 0.000001*n) ∧
      Controlled n (k+1) (fun i => x i + (bit (b i) - p i)) := by
  let r := (n:ℝ)-(k+1)
  have hr : 0 ≤ r := sub_nonneg.mpr (by exact_mod_cast hk)
  have hnr : r ≤ n := sub_le_self _ (by positivity)
  let g (i : X) := price r (x i)
  have gb (i : X) : |g i| ≤ 100*(n:ℝ)^3 := by
    have nonneg : 0 ≤ (n:ℝ) := by positivity
    have big : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have xx : |x i| ≤ n := by linarith [h.small large (by omega) i]
    have y : x i ^ 2 + 16*r ≤ 17*(n:ℝ)^2 := by
      have z := pow_le_pow_left₀ (abs_nonneg _) xx 2
      rw [sq_abs] at z
      nlinarith
    unfold g price
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),abs_of_nonneg (by positivity : 0 ≤ x i ^ 2 + 16*r)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left xx (by norm_num : (0:ℝ) ≤ 4)) y
      (by positivity) (by positivity)).trans (by linarith only [show 0 ≤ (n:ℝ)^3 by positivity])
  obtain ⟨b,hb,fix,tests,cost⟩ := roundTests F p g (by omega) nx ni box tot gb
  refine ⟨b,hb,fix,tests,?_⟩
  have step (i : X) : energy r (x i + (bit (b i) - p i)) ≤
      energy ((n:ℝ)-k) (x i) + (g i * (bit (b i)) - g i * p i) := by
    have u : (bit (b i):ℝ) ≤ 1 := by exact_mod_cast bit_le (b i)
    have v : (0:ℝ) ≤ bit (b i) := by positivity
    rw [← mul_sub,show (n:ℝ)-k = r+1 by unfold r; ring]
    exact energy_step _ hr (abs_le.mpr (by constructor <;> linarith [(box i).1,(box i).2]))
  have le := sum_le_sum (s:=univ) fun i _ => step i
  rw [sum_add_distrib,sum_sub_distrib] at le
  unfold Controlled at h ⊢
  rw [Nat.cast_succ]
  unfold score at cost
  unfold r at le
  linarith only [h,le,cost]
end
end RotaSmallExcess.Crossing

