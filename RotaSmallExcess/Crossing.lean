module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-! Numerical estimates for the crossing placement. All bounds use
the exact rationals written in the manuscript. -/

@[expose] public section
namespace RotaSmallExcess.Crossing

noncomputable section
variable {u t a s : ℝ}

def upper (u t : ℝ) : ℝ :=
  max (t / (1-t)) (t + (1-t)*(u-0.2308)/(u-0.03))

def supply (u a s : ℝ) : ℝ := 1 - 0.2306 - (a - 0.2306*u)/s

/-- Both possible upper crossing probabilities are at most 1.512t.
The quadratic in u decreases up to the right endpoint. -/
theorem upper_bound (lo : 0.2308 ≤ u) (hi : u ≤ 0.2602)
    (low : u-0.06 ≤ t) (high : t ≤ 0.2002) : upper u t ≤ 1.512*t := by
  have tp : 0 ≤ t := by linarith
  apply max_le
  · apply (div_le_iff₀ (by linarith : 0 < 1-t)).mpr
    nlinarith only [mul_nonneg tp (show 0 ≤ 0.2002-t by linarith),tp]
  · rw [← le_sub_iff_add_le',div_le_iff₀ (by linarith : 0 < u-0.03)]
    nlinarith only [hi, sq_nonneg (u-0.2602),
      mul_nonneg (sub_nonneg.mpr low) (show 0 ≤ u-0.03 by linarith),
      mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr lo)]

/-- Uniform positive slack in both Hall estimates of Section 4. -/
theorem hall_margin (lo : 0.2308 ≤ u) (hi : u ≤ 0.2602)
    (low : a ≤ 0.06) (eq : t = u-a) (high : t ≤ 0.2002)
    (start : 0.03 ≤ s) (stop : s ≤ u) :
    0.03*t + (2*s-0.03*(1+t))*upper u t + 0.0005 ≤ t*supply u a s ∧
    2*s*(1-t)^2 + 0.0005 ≤ (1-2*t)*supply u a s := by
  have tl : 0.1708 ≤ t := by linarith
  have sp : 0 < s := by linarith
  have sup (b : ℝ) (h : a - 0.2306*u ≤ (1 - 0.2306 - b)*s) :
      b ≤ supply u a s := by
    unfold supply
    exact le_sub_comm.mp ((div_le_iff₀ sp).mpr h)
  have unit : 0.543 ≤ supply u a s := sup _ (by linarith)
  have strong : 0.17 ≤ s → 0.64 ≤ supply u a s := fun h => sup _ (by linarith)
  constructor
  · have sub : 0.03 + (2*s-0.03*(1+t))*1.512 + 0.004 ≤ supply u a s := by
      by_cases ss : s ≤ 0.17
      · linarith
      apply sup
      nlinarith only [low, stop, hi,
        mul_nonneg (sub_nonneg.mpr (show 0.17 ≤ s by linarith))
          (sub_nonneg.mpr (show s ≤ 0.2602 by linarith)),
        mul_nonneg sp.le (sub_nonneg.mpr tl)]
    have cap := upper_bound lo hi (by linarith) high
    nlinarith only [tl,mul_le_mul_of_nonneg_left cap
        (show 0 ≤ 2*s-0.03*(1+t) by linarith),
      mul_le_mul_of_nonneg_left sub (show 0 ≤ t by linarith)]
  · have margin : 2*s*1.07 + 0.001 ≤ supply u a s := by
      by_cases ss : s ≤ 0.17
      · linarith
      linarith [strong (by linarith)]
    have factor : (1-t)^2 ≤ 1.07*(1-2*t) := by
      nlinarith only [high, mul_nonneg (sub_nonneg.mpr high) (show 0 ≤ t by linarith)]
    nlinarith only [high,mul_le_mul_of_nonneg_left factor sp.le,
      mul_le_mul_of_nonneg_left margin (show 0 ≤ 1-2*t by linarith)]

/-- The special cutoff has enough aggregate budget for preselection.
This inequality does not supply the matching realizing that budget. -/
theorem special_budget (lo : 0.2308 ≤ u) (low : a ≤ 0.06)
    (eq : t = u-a) (high : t ≤ 0.2002) :
    (1-2*t)*(a-0.2306*u) + max 0 (1.2308*t-0.2308)*(1-t) + 0.00005 <
    0.38*t^2 := by
  have tl : 0.1708 ≤ t := by linarith
  rcases max_choice (0:ℝ) (1.2308*t-0.2308) with h|h <;> rw [h]
  · nlinarith only [tl, sq_nonneg (t-0.1708),
      mul_le_mul_of_nonneg_left (show a-0.2306*u ≤ 0.00678 by linarith)
        (show 0 ≤ 1-2*t by linarith)]
  · nlinarith only [high, sq_nonneg (t-0.2002),
      mul_le_mul_of_nonneg_left (show a-0.2306*u ≤ 0.7694*0.06-0.2306*t by linarith)
        (show 0 ≤ 1-2*t by linarith)]

/-- Numerical part of the ordinary cutoff budget. The cubic left after
clearing the denominator has a positive quadratic remainder at 0.1045. -/
theorem ordinary_budget (p : ℝ) (lp : 0.0185 ≤ p) :
    0.6584 * ((1 - 0.0185/p)*(0.046152 - 0.0247 - (max (p-0.0313) 0)^2/3.55)) +
      0.00005 < 0.377 * 0.1708^2 := by
  have bound : (1 - 0.0185/p)*(0.046152 - 0.0247 - (max (p-0.0313) 0)^2/3.55) <
      0.0166 := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ p by linarith)
    rw [mul_right_comm,sub_mul,div_mul_cancel₀ _ (show p ≠ 0 by linarith)]
    by_cases small : p ≤ 0.0313
    · rw [max_eq_right (by linarith)]
      nlinarith
    rw [max_eq_left (by linarith),show (3.55 : ℝ) = 71/20 by norm_num, div_div_eq_mul_div]
    nlinarith only [show (0.0313:ℝ) ≤ p by linarith,
      mul_nonneg (sq_nonneg (p-0.1045)) (show 0 ≤ p+0.1279 by linarith)]
  linarith

/-- Numerical cut bound for a regular bipartite factor in a deleted block. -/
theorem factor_cut {x y v : ℝ} (vx : 0.769 ≤ v) (xy : x ≤ y)
    (yv : y ≤ v) (xp : 0 ≤ x) :
    (x+y-v)/2 ≤ x*(y-0.231) := by
  by_cases h : x ≤ 0.5
  · nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr yv),
      mul_le_mul_of_nonneg_left vx xp,xp]
  nlinarith only [vx,sq_nonneg (x-0.6155),
    mul_nonneg (show 0 ≤ x-0.5 by linarith) (sub_nonneg.mpr xy)]

/-- Numerical gap between the required mean and the lower schedule. -/
theorem mean_gap (lo : 0.2308 ≤ u) (hi : u ≤ 0.2602)
    (low : a ≤ 0.06) (al : 0.053 ≤ a) (eq : t = u-a) :
    (u-0.2308)*(a-0.2306*u)/(a*0.2008*0.543) + 0.0001 < t/(1-t)-t := by
  have first : (u-0.2308)*(a-0.2306*u)/(a*0.2008*0.543) < 0.035 := by
    apply (div_lt_iff₀ (show 0 < a*0.2008*0.543 by linarith)).mpr
    nlinarith only [al,hi,mul_le_mul_of_nonneg_left
      (show a-0.2306*u ≤ 0.00678 by linarith) (sub_nonneg.mpr lo)]
  have second : 0.0351 < t/(1-t)-t := by
    rw [lt_sub_iff_add_lt,lt_div_iff₀ (show 0 < 1-t by linarith)]
    nlinarith only [show 0.1708 ≤ t by linarith, sq_nonneg (t-0.1708)]
  linarith

/-- The stated lower crossing probability suffices for occupancy of
a surviving vertex. Here b is its initially occupied fraction. -/
theorem occupancy {w b : ℝ} (bt : b ≤ 0.03) (ht : t ≤ 1) :
    let L := if w ≤ 0.2308 then t else t+(1-t)*(w-0.2308)/(w-0.03)
    b*(1-t)+(w-b)*(1-L) ≤ 0.2308*(1-t) := by
  dsimp only
  split
  · next hw => nlinarith only [mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr ht)]
  · next hw =>
    let p := (1-t)*(w-0.2308)/(w-0.03)
    have eq : p*(w-0.03) = (1-t)*(w-0.2308) :=
      div_mul_cancel₀ _ (by linarith)
    have hp : 0 ≤ p := div_nonneg
      (mul_nonneg (sub_nonneg.mpr ht) (by linarith)) (by linarith)
    change b*(1-t)+(w-b)*(1-(t+p)) ≤ _
    nlinarith only [eq,mul_le_mul_of_nonneg_left bt hp]

end
end RotaSmallExcess.Crossing
