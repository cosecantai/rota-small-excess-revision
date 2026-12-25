module
public import RotaSmallExcess.Crossing
public import RotaSmallExcess.SampledCutoff

@[expose] public section
namespace RotaSmallExcess.OrdinaryBudget
open Finset
open scoped Classical

private noncomputable def lower (t : ℝ) :=
  0.2308 - 0.7692*t - 1.5384*t^2 - 3.0768*t^3 - 9.36*t^4

private noncomputable def area (t : ℝ) :=
  0.2308*t - 0.3846*t^2 - 0.5128*t^3 - 0.7692*t^4 - 1.872*t^5

private noncomputable def gap (p t : ℝ) := max 0 (p - 0.0313 + 1.775*(t-0.170799))

private noncomputable def potential (p t : ℝ) := area t + (gap p t)^2 / 3.55

private theorem point {t h d p : ℝ} (u : t ≤ 0.1708)
    (small : h ≤ 0.000001) (bad : (1-d)*(1-2*t) < 0.7692*(1-t)) (res : p ≤ d) :
    lower t + gap p (t+h) ≤ d := by
  have pos : 0 < 1-2*t := by linarith
  have poly : lower t * (1-2*t) ≤ 0.2308-1.2308*t := by
    unfold lower
    nlinarith only [mul_le_mul_of_nonneg_right
      (show 18.72*t ≤ 3.2064 by linarith) (show 0 ≤ t^4 by positivity)]
  have cap : lower t ≤ 0.03129 + 1.775*(0.1708-t) := by
    apply le_of_mul_le_mul_right _ pos
    nlinarith only [poly,u,sq_nonneg (t-0.1708)]
  unfold gap
  rcases max_choice (0:ℝ) (p-0.0313+1.775*(t+h-0.170799)) with e|e
  · rw [e,add_zero]
    apply le_of_mul_le_mul_right _ pos
    nlinarith
  rw [e]
  linarith

private theorem incr {p t h : ℝ} (tp : 0 ≤ t) (hp : 0 < h) :
    potential p (t+h) - potential p t ≤ h*(lower t + gap p (t+h)) := by
  have step : gap p (t+h)-gap p t ≤ 1.775*h := by
    unfold gap
    rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left (0:ℝ) (p-0.0313+1.775*(t-0.170799))])
      (by linarith [le_max_right (0:ℝ) (p-0.0313+1.775*(t-0.170799))])
  have diff : (gap p (t+h))^2 / 3.55 - (gap p t)^2 / 3.55 ≤ h*gap p (t+h) := by
    have pos : 0 ≤ gap p (t+h) := le_max_left _ _
    rw [← sub_div,div_le_iff₀ (by norm_num : (0:ℝ) < 3.55)]
    nlinarith only [mul_le_mul_of_nonneg_right step pos,sq_nonneg (gap p (t+h)-gap p t)]
  have le : area (t+h) - area t ≤ h*lower t := by
    unfold area lower
    ring_nf
    nlinarith only [sq_nonneg h,show 0 ≤ h^3 by positivity,
      show 0 ≤ h^4 by positivity,show 0 ≤ h^5 by positivity,
      show 0 ≤ t*h^2 by positivity,show 0 ≤ t^2*h^2 by positivity,
      show 0 ≤ t^3*h^2 by positivity,show 0 ≤ t*h^3 by positivity,
      show 0 ≤ t^2*h^3 by positivity,show 0 ≤ t*h^4 by positivity]
  unfold potential
  linarith

private theorem gain {K p : ℝ} (low : 0.170799 ≤ K) (high : K ≤ 0.1708)
    (cap : p ≤ 0.2306) :
    0.0247 + (max (p-0.0313) 0)^2/3.55 ≤ potential p K - potential p 0 := by
  have kp : 0 ≤ K := by linarith
  have f : 0.0247 ≤ area K := by
    unfold area
    nlinarith only [low,pow_le_pow_left₀ kp high 2,pow_le_pow_left₀ kp high 3,
      pow_le_pow_left₀ kp high 4,pow_le_pow_left₀ kp high 5]
  have start : gap p 0 = 0 := max_eq_left (by linarith)
  have e : max (p-0.0313) 0 ≤ gap p K := max_le
    ((show p-0.0313 ≤ p-0.0313+1.775*(K-0.170799) by linarith).trans (le_max_right _ _))
    (le_max_left _ _)
  unfold potential
  rw [start,show area 0 = 0 by unfold area;ring]
  rw [show (3.55:ℝ) = 71/20 by norm_num,div_div_eq_mul_div,div_div_eq_mul_div,div_div_eq_mul_div]
  nlinarith only [f,pow_le_pow_left₀ (le_max_right _ _) e 2]


private theorem spent {d : ℕ → ℝ} {n q K T : ℕ} {h : ℝ}
    (hp : 0 < h) (small : h ≤ 0.000001) (budget : h*q ≤ 0.06)
    (nonneg : ∀ i, 0 ≤ d i) (mono : Antitone d) (total : ∑ i ∈ range (n+q), d i = (q:ℝ))
    (low : 0.170799 ≤ K*h) (high : K*h ≤ 0.1708)
    (kt : K ≤ T) (tn : T ≤ n) (cap : d (q+T) ≤ 0.2306)
    (bad : ∀ i : ℕ, i ≤ T → (1-d (q+i))*(1-2*(i*h)) < 0.7692*(1-i*h)) :
    h * (∑ i ∈ range (n-T), d (q+T+i)) ≤
      0.046152 - 0.0247 - (max (d (q+T)-0.0313) 0)^2/3.55 := by
  have first : (q:ℝ)*0.2308 ≤ ∑ i ∈ range q, d i := by
    have start := bad 0 (by omega)
    simp at start
    rw [← card_range q,← nsmul_eq_mul,← sum_const,card_range]
    apply sum_le_sum
    intro i hi
    linarith [mono (mem_range.mp hi).le]
  let F (i : ℕ) := potential (d (q+T)) (i*h)
  have next : 0.0247 + (max (d (q+T)-0.0313) 0)^2/3.55 ≤
      h * ∑ i ∈ range T, d (q+i) := by
    calc
      _ ≤ F K - F 0 := by simpa [F] using gain low high cap
      _ = ∑ i ∈ range K, (F (i+1)-F i) := (sum_range_sub F K).symm
      _ ≤ ∑ i ∈ range K, h * d (q+i) := by
        apply sum_le_sum
        intro i hi
        have ik := mem_range.mp hi
        have it : i ≤ T := by omega
        have ih : (i:ℝ)*h ≤ 0.1708 :=
          (mul_le_mul_of_nonneg_right (by exact_mod_cast ik.le : (i:ℝ) ≤ K) hp.le).trans high
        have r := point ih small (bad i it) (mono (Nat.add_le_add_left it q))
        unfold F
        rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
        exact (incr (by positivity) hp).trans (mul_le_mul_of_nonneg_left r hp.le)
      _ ≤ _ := by
        rw [mul_sum]
        apply sum_le_sum_of_subset_of_nonneg (range_mono kt)
        intro i hi _
        exact mul_nonneg hp.le (nonneg _)
  have eq := total
  rw [show n+q=q+T+(n-T) by omega,sum_range_add,sum_range_add] at eq
  linarith only [next,budget,mul_le_mul_of_nonneg_left first hp.le,
    congrArg (fun x => h*x) eq]

/-- Normalized amount to be preselected at a label of deficit d. -/
noncomputable def target (t d : ℝ) :=
  max 0 (0.7692*(1-t)-(1-d)*(1-2*t)) + 0.00005

private theorem price {t p d : ℝ} (hi : t ≤ 0.1778) (lp : 0.0185 ≤ p)
    (dp : 0 ≤ d) (bound : d ≤ p) :
    target t d ≤ (1-2*t)*(1-0.0185/p)*d + 0.00005 := by
  have pp : 0 < p := by linarith
  have a : 0 ≤ 1-0.0185/p := sub_nonneg.mpr ((div_le_one pp).mpr lp)
  have b : 0.0185/p*d ≤ 0.0185 :=
    (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 0.0185/p)).trans_eq
      (div_mul_cancel₀ _ pp.ne')
  unfold target
  refine add_le_add ?_ le_rfl
  apply max_le (by have : 0 ≤ 1-2*t := by linarith
                   positivity)
  nlinarith only [hi,mul_le_mul_of_nonneg_left b (show 0 ≤ 1-2*t by linarith)]

/-- Aggregate preselection bound from a sorted deficit profile when
all earlier ordinary tests fail but the next deficit is at most .2306.
The step h is the reciprocal of the rank. -/
theorem ordinaryTotal {d : ℕ → ℝ} {n q K T : ℕ} {h : ℝ}
    (hp : 0 < h) (unit : (n:ℝ)*h = 1) (small : h ≤ 0.000001)
    (budget : h*q ≤ 0.06) (nonneg : ∀ i, 0 ≤ d i)
    (mono : Antitone d) (total : ∑ i ∈ range (n+q), d i = (q:ℝ))
    (low : 0.170799 ≤ K*h) (high : K*h ≤ 0.1708)
    (kt : K ≤ T) (tn : T ≤ n) (hi : T*h ≤ 0.1778) (cap : d (q+T) ≤ 0.2306)
    (bad : ∀ i : ℕ, i ≤ T → (1-d (q+i))*(1-2*(i*h)) < 0.7692*(1-i*h)) :
    h * (∑ i ∈ range (n-T), target (T*h) (d (q+T+i))) < 0.38*(T*h)^2 := by
  let p := d (q+T)
  let t := T*h
  let Z := ∑ i ∈ range (n-T), d (q+T+i)
  let W := 1-0.0185/p
  have lo : 0.170799 ≤ t := low.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast kt : (K:ℝ) ≤ T) hp.le)
  have highT : t ≤ 0.1778 := hi
  have last : (1-p)*(1-2*t) < 0.7692*(1-t) := bad T le_rfl
  have lp : 0.0185 ≤ p := by
    apply le_of_mul_le_mul_right _ (show 0 < 1-2*t by linarith)
    nlinarith
  have wp : 0 ≤ W := sub_nonneg.mpr ((div_le_one (by linarith : 0 < p)).mpr lp)
  have wu : W ≤ 1 := sub_le_self _ (div_nonneg (by norm_num) (by linarith))
  have cost : h * (∑ i ∈ range (n-T), target t (d (q+T+i))) ≤
      (1-2*t)*W*(h*Z) + 0.00005 := by
    have le : ∑ i ∈ range (n-T), target t (d (q+T+i)) ≤
        ∑ i ∈ range (n-T), ((1-2*t)*W*d (q+T+i)+0.00005) :=
      sum_le_sum fun i _ => price hi lp (nonneg _) (mono (Nat.le_add_right _ _))
    rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at le
    have count : ((n-T:ℕ):ℝ) * h ≤ 1 := (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.sub_le n T : ((n-T:ℕ):ℝ) ≤ n) hp.le).trans_eq unit
    unfold Z
    nlinarith only [count,mul_le_mul_of_nonneg_left le hp.le]
  have mass : h*Z ≤ 0.046152-0.0247-(max (p-0.0313) 0)^2/3.55 :=
    spent hp small budget nonneg mono total low high kt tn cap bad
  have used : W*(h*Z) ≤ 1 := by
    have size : h*Z ≤ 1 := by
      have z : 0 ≤ (max (p-0.0313) 0)^2/3.55 := by positivity
      linarith
    exact (mul_le_of_le_one_left (mul_nonneg hp.le (sum_nonneg fun _ _ => nonneg _)) wu).trans size
  have cost' : (1-2*t)*W*(h*Z) + 0.00005 ≤
      0.6584*(W*(h*Z)) + 0.000052 := by
    have side : 0 ≤ W*(h*Z) := mul_nonneg wp (mul_nonneg hp.le (sum_nonneg fun _ _ => nonneg _))
    nlinarith only [used,mul_le_mul_of_nonneg_right lo side]
  have close : 0.6584*(W*(h*Z)) + 0.00005 < 0.377*0.1708^2 := by
    apply lt_of_le_of_lt _ (Crossing.ordinary_budget p lp)
    exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mass wp)
      (by norm_num)) le_rfl
  apply lt_of_le_of_lt (cost.trans cost')
  change _ < 0.38*t^2
  nlinarith only [close,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.170799) lo 2]


/-- At the crossing cutoff only the sum of the residual deficits
matters. The first q+T labels have deficit at least .2306. -/
theorem specialTotal {d : ℕ → ℝ} {n q T : ℕ} {h : ℝ}
    (hp : 0 < h) (unit : (n:ℝ)*h = 1) (budget : h*q ≤ 0.06)
    (nonneg : ∀ i, 0 ≤ d i) (total : ∑ i ∈ range (n+q), d i = (q:ℝ))
    (low : 0.2308 ≤ ((q+T:ℕ):ℝ)*h) (tn : T ≤ n)
    (first : ∀ i < q+T, 0.2306 ≤ d i) :
    T*h ≤ 0.2002 ∧
    h * (∑ i ∈ range (n-T), target (T*h) (d (q+T+i))) < 0.38*(T*h)^2 := by
  let t := (T:ℝ)*h
  let u := ((q+T:ℕ):ℝ)*h
  let a := (q:ℝ)*h
  have eq : t = u-a := by unfold t u a;push_cast;ring
  have au : a ≤ 0.06 := by unfold a;linarith
  let Z := ∑ i ∈ range (n-T), d (q+T+i)
  have le : ((q+T:ℕ):ℝ)*0.2306 ≤ ∑ i ∈ range (q+T), d i := by
    rw [← card_range (q+T),← nsmul_eq_mul,← sum_const,card_range]
    exact sum_le_sum fun i hi => first i (mem_range.mp hi)
  have sum := total
  rw [show n+q = q+T+(n-T) by omega,sum_range_add] at sum
  have mass : h*Z ≤ a-0.2306*u := by
    unfold Z a u
    nlinarith only [congrArg (fun z => h*z) sum,mul_le_mul_of_nonneg_left le hp.le]
  have pos : 0 ≤ h*Z := mul_nonneg hp.le (sum_nonneg fun _ _ => nonneg _)
  have high : t ≤ 0.2002 := by linarith only [mass,pos,au,eq]
  have tp : 0 ≤ t := by unfold t;positivity
  let D := max 0 (1.2308*t-0.2308)
  have bound (i : ℕ) : target t (d i) ≤ (1-2*t)*d i + (D+0.00005) := by
    unfold target
    have e : 0 ≤ (1-2*t)*d i := mul_nonneg (by linarith) (nonneg i)
    have w : 1.2308*t-0.2308 ≤ D := le_max_right _ _
    have z : 0 ≤ D := le_max_left _ _
    rw [← add_assoc]
    refine add_le_add (max_le (by linarith) ?_) le_rfl
    nlinarith
  refine ⟨high,?_⟩
  have cost : h * (∑ i ∈ range (n-T), target t (d (q+T+i))) ≤
      (1-2*t)*(a-0.2306*u)+D*(1-t)+0.00005 := by
    have l : ∑ i ∈ range (n-T), target t (d (q+T+i)) ≤
        ∑ i ∈ range (n-T), ((1-2*t)*d (q+T+i)+(D+0.00005)) :=
      sum_le_sum fun i _ => bound _
    rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at l
    have count : ((n-T:ℕ):ℝ)*h = 1-t := by rw [Nat.cast_sub tn,sub_mul,unit]
    have g := mul_le_mul_of_nonneg_left mass (show 0 ≤ 1-2*t by linarith)
    unfold Z at g
    nlinarith only [mul_le_mul_of_nonneg_left l hp.le,congrArg (fun z => z*(D+0.00005)) count,g,tp]
  exact cost.trans_lt (Crossing.special_budget low au eq high)

end RotaSmallExcess.OrdinaryBudget
