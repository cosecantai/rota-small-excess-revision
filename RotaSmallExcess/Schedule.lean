module
public import RotaSmallExcess.Adaptive
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace RotaSmallExcess.Crossing
open Finset
open scoped Classical
noncomputable section

structure Regime (u a t : ℝ) : Prop where
  lo : 0.2308 ≤ u
  hi : u ≤ 0.2602
  low : 0.053 ≤ a
  high : a ≤ 0.06
  eq : t = u-a
  top : t ≤ 0.2002
  mass : 0.2306*u ≤ a

variable {u a t : ℝ}

def tilt (u a : ℝ) := (u-0.2308) / ((u-0.03)*a)
def lower (u a t w : ℝ) := t + (1-t)*tilt u a*(w-t)
def cap (u t : ℝ) := upper u t + 0.00001

theorem Regime.params (h : Regime u a t) :
    0.1708 ≤ t ∧ t ≤ cap u t ∧ cap u t ≤ 0.34 ∧ 0 ≤ tilt u a := by
  have tl : 0.1708 ≤ t := by linarith [h.lo,h.eq,h.high]
  have up := upper_bound h.lo h.hi (by linarith [h.eq,h.high]) h.top
  have l : t ≤ t/(1-t) := by
    apply (le_div_iff₀ (by linarith [h.top] : 0 < 1-t)).mpr
    nlinarith [sq_nonneg t]
  unfold cap
  refine ⟨tl,?_,by linarith [h.top],?_⟩
  · unfold upper; linarith [l.trans (le_max_left (t/(1-t)) (t+(1-t)*(u-0.2308)/(u-0.03)))]
  exact div_nonneg (sub_nonneg.mpr h.lo) (mul_nonneg (by linarith [h.lo]) (by linarith [h.low]))

theorem Regime.limits (h : Regime u a t) {w : ℝ} (lo : t ≤ w) (hi : w ≤ u) :
    t ≤ lower u a t w ∧ lower u a t w ≤ cap u t := by
  have g := mul_nonneg (show 0 ≤ 1-t by linarith [h.top]) h.params.2.2.2
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg g (sub_nonneg.mpr lo))
  have e : (1-t)*tilt u a*(u-t) = (1-t)*(u-0.2308)/(u-0.03) := by
    have ap : 0 < a := by linarith [h.low]
    rw [show u-t = a by linarith [h.eq]]
    unfold tilt
    field_simp
  unfold cap upper lower
  linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hi t) g,
    le_max_right (t/(1-t)) (t+(1-t)*(u-0.2308)/(u-0.03))]

/-- A linear schedule, so total requested mass bounds all lower quotas. -/
theorem Regime.survive (h : Regime u a t) {w b : ℝ} (lo : t ≤ w) (hi : w ≤ u)
    (bt : b ≤ 0.03) :
    b*(1-t)+(w-b)*(1-lower u a t w) ≤ 0.2308*(1-t) := by
  have hp := h.params
  have tw := h.limits lo hi
  have le : (if w ≤ 0.2308 then t else t+(1-t)*(w-0.2308)/(w-0.03)) ≤ lower u a t w := by
    split
    · exact tw.1
    next hw =>
      unfold lower tilt
      apply add_le_add_right
      have wp : 0 < w-0.03 := by linarith
      have up : 0 < u-0.03 := by linarith [h.lo]
      have ap : 0 < a := by linarith [h.low]
      have cmp : (u-0.2308)*(w+u-t-0.03) ≤ (u-0.03)*a := by
        have m := mul_le_mul_of_nonneg_left
          (show w+u-t-0.03 ≤ 0.2902 by linarith [h.hi,h.eq,h.high]) (sub_nonneg.mpr h.lo)
        nlinarith only [m,h.hi,h.lo,mul_le_mul_of_nonneg_left h.low up.le]
      have ineq : (w-0.2308)*((u-0.03)*a) ≤ (u-0.2308)*(w-t)*(w-0.03) := by
        have e := congrArg (fun z => (u-0.2308)*(u-0.03)*z) (show a = u-t by linarith [h.eq])
        linarith only [e,mul_le_mul_of_nonneg_left cmp (sub_nonneg.mpr hi)]
      field_simp
      linarith only [mul_le_mul_of_nonneg_left ineq (show 0 ≤ 1-t by linarith [h.top])]
  apply le_trans _ (occupancy (w:=w) (t:=t) bt (by linarith [h.top]))
  exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_left le 1) (by linarith [hp.1])) _


theorem Regime.quota (h : Regime u a t) {N m z y : ℝ} (np : 0 ≤ N)
    (freq : 0.543*N ≤ m) (rows : |z-(1-t)*m| ≤ 0.000001*N)
    (cols : |y-t*m| ≤ 0.000001*N) :
    t*z+(1-t)*tilt u a*((a-0.2306*u)*N) ≤ y ∧ y ≤ cap u t*z := by
  have tl := h.params.1
  have tp : 0 ≤ t := by linarith
  have sn : 0 ≤ 1-t := by linarith [h.top]
  have v : tilt u a*(a-0.2306*u) ≤ 0.035*0.543 := by
    unfold tilt
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (mul_pos (by linarith [h.lo]) (by linarith [h.low]))).mpr
    have f := mul_le_mul_of_nonneg_left (show a-0.2306*u ≤ 0.00678 by linarith [h.lo,h.high])
      (sub_nonneg.mpr h.lo)
    nlinarith only [f,h.hi,h.lo,mul_le_mul_of_nonneg_left h.low (show 0 ≤ u-0.03 by linarith [h.lo])]
  have l : 0.0351*(1-t) ≤ t^2 := by nlinarith [sq_nonneg (t-0.1708)]
  obtain ⟨lx,ux⟩ := abs_le.mp rows
  obtain ⟨ly,uy⟩ := abs_le.mp cols
  constructor
  · have mn : 0 ≤ m := by linarith
    linarith only [mul_le_mul_of_nonneg_left v (mul_nonneg sn np),mul_le_mul_of_nonneg_right l mn,
      mul_le_mul_of_nonneg_left freq sn,mul_le_mul_of_nonneg_left ux tp,ly,
      mul_le_mul_of_nonneg_right h.top np,np]
  have co : (1-t)*cap u t ≥ t+0.00001*(1-t) := by
    have w : t/(1-t) ≤ upper u t := le_max_left _ _
    rw [div_le_iff₀ (by linarith [h.top])] at w
    unfold cap
    linarith only [w]
  have u' := mul_le_mul_of_nonneg_left lx (tp.trans h.params.2.1)
  linarith only [mul_le_mul_of_nonneg_right co (show 0 ≤ m by linarith),
    mul_le_mul_of_nonneg_left freq sn,uy,u',mul_le_mul_of_nonneg_right h.top np,
    mul_le_mul_of_nonneg_right h.params.2.2.1 np,np]

variable {X : Type} [Fintype X]

theorem interpolate (L H : X → ℝ) (le : ∀ i, L i ≤ H i)
    {b : ℝ} (lo : ∑ i, L i ≤ b) (hi : b ≤ ∑ i, H i) :
    ∃ p : X → ℝ, (∀ i, L i ≤ p i ∧ p i ≤ H i) ∧ (∑ i, p i) = b := by
  by_cases e : (∑ i, L i) = b
  · exact ⟨L,fun i => ⟨le_rfl,le i⟩,e⟩
  have pos : 0 < (∑ i, H i) - ∑ i, L i := sub_pos.mpr ((lt_of_le_of_ne lo e).trans_le hi)
  let c := (b - ∑ i, L i) / ((∑ i, H i) - ∑ i, L i)
  have cn : 0 ≤ c := div_nonneg (sub_nonneg.mpr lo) pos.le
  have cu : c ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
  refine ⟨fun i => L i+c*(H i - L i),fun i => ⟨?_,?_⟩,?_⟩
  · exact le_add_of_nonneg_right (mul_nonneg cn (sub_nonneg.mpr (le i)))
  · linarith only [mul_le_of_le_one_left (sub_nonneg.mpr (le i)) cu]
  · rw [sum_add_distrib,← mul_sum,sum_sub_distrib]
    unfold c
    rw [div_mul_cancel₀ _ pos.ne']
    ring

theorem cast_num (p : X → Prop) :
    (num p:ℝ) = ∑ i, if p i then (1:ℝ) else 0 := by
  rw [num_sum,Nat.cast_sum]
  exact sum_congr rfl fun i _ => by by_cases h : p i <;> simp [h]


def Schedule (u a t : ℝ) (w : X → ℝ) (A : X → Prop) (p : X → ℝ) : Prop :=
  ∀ i, (if A i then lower u a t (w i) else 0) ≤ p i ∧ p i ≤ (if A i then cap u t else 0)

theorem Regime.interpolate (h : Regime u a t) {N m y : ℝ} (A : X → Prop) (w : X → ℝ)
    (kn : 0 ≤ N) (wt : ∀ i, t ≤ w i ∧ w i ≤ u)
    (mass : (∑ i, (w i - t)) ≤ (a-0.2306*u)*N)
    (freq : 0.543*N ≤ m) (rows : |(num A:ℝ)-(1-t)*m| ≤ 0.000001*N)
    (cols : |y-t*m| ≤ 0.000001*N) :
    ∃ p : X → ℝ, Schedule u a t w A p ∧ (∑ i, p i) = y := by
  have v := h.quota kn freq rows cols
  apply Crossing.interpolate
  · intro i
    split
    · exact (h.limits (wt i).1 (wt i).2).2
    · exact le_rfl
  · apply le_trans _ v.1
    have δ : 0 ≤ (1-t)*tilt u a :=
      mul_nonneg (by linarith [h.top]) h.params.2.2.2
    apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left mass δ) (t*(num A:ℝ)))
    rw [cast_num,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases hi : A i
    · simp [hi,lower]
    · simp [hi]
      exact mul_nonneg δ (sub_nonneg.mpr (wt i).1)
  · apply le_trans v.2
    rw [cast_num,mul_sum]
    exact sum_le_sum fun i _ => by by_cases hi : A i <;> simp [hi]

variable {w p : X → ℝ} {A b : X → Prop}

omit [Fintype X] in
theorem Schedule.box (g : Schedule u a t w A p) (h : Regime u a t)
    (wt : ∀ i, t ≤ w i ∧ w i ≤ u) (i : X) : 0 ≤ p i ∧ p i ≤ 1 := by
  have r := g i
  have z := h.limits (wt i).1 (wt i).2
  split at r <;> constructor <;> linarith [h.params.1,h.params.2.2.1]

omit [Fintype X] in
theorem Schedule.off (g : Schedule u a t w A p) (i : X) (ha : ¬A i) : p i = 0 := by
  have r := g i
  simp only [ite_eq_right ha] at r
  exact r.2.antisymm r.1

omit [Fintype X] in
theorem Schedule.subset (g : Schedule u a t w A p)
    (fix : ∀ i, ¬flex p i → (bit (b i):ℝ) = p i) : ∀ i, b i → A i := by
  intro i hb
  by_contra hn
  have e := g.off _ hn
  have z := fix i (by simp [flex,e])
  simp [e,hb] at z

theorem Schedule.tests (g : Schedule u a t w A p) (h : Regime u a t)
    (wt : ∀ i, t ≤ w i ∧ w i ≤ u) (F : X → Prop)
    {ε : ℝ}
    (sub : ∀ i, b i → A i)
    (test : |score (fun i => if F i then 1 else 0) (fun i => bit (b i)) -
        score (fun i => if F i then 1 else 0) p| ≤ ε) :
    (num (fun i => b i ∧ F i):ℝ) ≤ cap u t * num F + ε ∧
      (num (fun i => (A i ∧ ¬b i) ∧ F i):ℝ) ≤ (1-t) * num F + ε := by
  have eq : (num (fun i => b i ∧ F i):ℝ) =
      score (fun i => if F i then 1 else 0) (fun i => bit (b i)) := by
    rw [cast_num]
    exact sum_congr rfl fun i _ => by by_cases hf : F i <;> by_cases hb : b i <;> simp [hf,hb]
  constructor
  · rw [eq]
    apply le_trans (show _ ≤ _ + ε from sub_le_iff_le_add'.mp (abs_le.mp test).2)
    apply add_le_add_left
    rw [cast_num,mul_sum]
    apply sum_le_sum
    intro i _
    have z := (g i).2
    split at z <;> by_cases hf : F i <;> simp [hf] <;> linarith [h.params.1,h.params.2.1]
  have lowerBound : (num (fun i => (A i ∧ ¬b i) ∧ F i):ℝ) +
      score (fun i => if F i then 1 else 0) (fun i => bit (b i)) ≤
      (1-t)*num F + score (fun i => if F i then 1 else 0) p := by
    rw [← eq,cast_num,cast_num,cast_num,mul_sum]
    unfold score
    rw [←sum_add_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    have z := (g i).1
    have y := (h.limits (wt i).1 (wt i).2).1
    by_cases hf : F i
    · by_cases ha : A i
      · simp only [ite_eq_left ha] at z
        by_cases hb : b i <;> simp [ha,hb,hf] <;> linarith
      · have hb : ¬ b i := fun hb => ha (sub i hb)
        simp [ha,hb,hf,g.off i ha]
        linarith [h.top]
    simp [hf]
  linarith only [lowerBound,(abs_le.mp test).1]
end
end RotaSmallExcess.Crossing

