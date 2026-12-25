module
public import RotaSmallExcess.OrdinaryBudget

@[expose] public section
namespace RotaSmallExcess.OrdinaryBudget
open Finset
open scoped Classical

private theorem cutoffSize {n k a : ℕ} {h : ℝ} (hp : 0 < h) (unit : (n:ℝ)*h = 1)
    (small : h ≤ 0.000001) (eq : k = a*n/10000) :
    (a:ℝ)/10000 - 0.000001 ≤ k*h ∧ k*h ≤ (a:ℝ)/10000 := by
  have le : 10000*(k:ℝ) ≤ a*(n:ℝ) := by
    exact_mod_cast (show 10000*k ≤ a*n by omega)
  have ge : (a:ℝ)*n ≤ 10000*((k:ℝ)+1) := by
    exact_mod_cast (show a*n ≤ 10000*(k+1) by omega)
  have e := congrArg (fun z => (a:ℝ)*z) unit
  constructor <;> nlinarith only [e,small,mul_le_mul_of_nonneg_right le hp.le,
    mul_le_mul_of_nonneg_right ge hp.le]

/-- All sorted profiles in the six percent range admit an ordinary
cutoff without preselection or a cutoff with enough total packing budget.
Only the second alternative may need a crossing placement. -/
theorem profile {d : ℕ → ℝ} {n q : ℕ} {h : ℝ}
    (hp : 0 < h) (unit : (n:ℝ)*h = 1) (small : h ≤ 0.000001)
    (budget : 50*q ≤ 3*n) (nonneg : ∀ i, 0 ≤ d i)
    (mono : Antitone d) (total : ∑ i ∈ range (n+q), d i = (q:ℝ)) :
    (∃ T : ℕ, 10000*T ≤ 1778*n ∧ 10000*(q+T) ≤ 2308*n ∧
      0.7692*(1-T*h) ≤ (1-d (q+T))*(1-2*(T*h))) ∨
    (∃ T : ℕ, T ≤ n ∧ 0.170799 ≤ T*h ∧ T*h ≤ 0.2002 ∧ d (q+T) ≤ 0.2306 ∧
      (((q+T:ℕ):ℝ)*h ≤ 0.2308 ∧ T*h ≤ 0.1778 ∨
        0.2308 < ((q+T:ℕ):ℝ)*h ∧ ((q+T:ℕ):ℝ)*h ≤ 0.2602 ∧ 0.053 < q*h ∧
          ∀ i < q+T, 0.2306 < d i) ∧
      h * (∑ i ∈ range (n-T), target (T*h) (d (q+T+i))) < 0.38*(T*h)^2) := by
  have b : h*q ≤ 0.06 := by
    have k : 50*(q:ℝ) ≤ 3*n := by exact_mod_cast budget
    nlinarith only [unit,mul_le_mul_of_nonneg_right k hp.le]
  let K := 1708*n/10000
  let L := 1778*n/10000
  let W := 2308*n/10000
  let T := min (W-q) L
  have low : 0.170799 ≤ K*h ∧ K*h ≤ 0.1708 := by
    have z := cutoffSize hp unit small (show K = 1708*n/10000 by rfl)
    norm_num at z
    constructor <;> linarith
  have kt : K ≤ T := by omega
  have hi : (T:ℝ)*h ≤ 0.1778 := by
    have z : 10000*(T:ℝ) ≤ 1778*n := by exact_mod_cast (show 10000*T ≤ 1778*n by omega)
    nlinarith only [unit,mul_le_mul_of_nonneg_right z hp.le]
  have kt' := low.1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast kt : (K:ℝ) ≤ T) hp.le)
  by_cases all : ∀ i : ℕ, i ≤ T → (1-d (q+i))*(1-2*(i*h)) < 0.7692*(1-i*h)
  swap
  · push Not at all
    obtain ⟨i,hi,ok⟩ := all
    exact .inl ⟨i,by omega,by omega,ok⟩
  right
  by_cases cap : d (q+T) ≤ 0.2306
  · have bound : ((q+T:ℕ):ℝ)*h ≤ 0.2308 := by
      have z : 10000*((q+T:ℕ):ℝ) ≤ 2308*n := by
        exact_mod_cast (show 10000*(q+T) ≤ 2308*n by omega)
      nlinarith only [unit,mul_le_mul_of_nonneg_right z hp.le]
    exact ⟨T,by omega,kt',by linarith,cap,.inl ⟨bound,hi⟩,
      ordinaryTotal hp unit small b nonneg mono total low.1 low.2 kt (by omega) hi cap all⟩
  have ex : ∃ i, d i ≤ 0.2306 := by
    refine ⟨n+q,?_⟩
    have t : ((n+q:ℕ):ℝ)*d (n+q) ≤ q := by
      rw [← total,← card_range (n+q),← nsmul_eq_mul,← sum_const,card_range]
      exact sum_le_sum (fun i hi => mono (mem_range.mp hi).le)
    have pp : 0 < ((n+q:ℕ):ℝ)*h := by rw [Nat.cast_add,add_mul,unit];positivity
    apply le_of_mul_le_mul_left _ pp
    rw [Nat.cast_add] at t ⊢
    nlinarith only [b,unit,mul_le_mul_of_nonneg_right t hp.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) hp.le]
  let k := Nat.find ex
  have after : d k ≤ 0.2306 := Nat.find_spec ex
  have before (i) (hi : i < k) : 0.2306 < d i := lt_of_not_ge (Nat.find_min ex hi)
  have beyond : q+T < k := lt_of_not_ge (fun e => cap ((mono e).trans after))
  have kn : k ≤ n+q := by
    by_contra! bad
    have lb : ((n+q:ℕ):ℝ)*0.2306 ≤ q := by
      rw [← total,← card_range (n+q),← nsmul_eq_mul,← sum_const,card_range]
      exact sum_le_sum (fun i hi => (before i ((mem_range.mp hi).trans bad)).le)
    rw [Nat.cast_add] at lb
    nlinarith only [b,unit,mul_le_mul_of_nonneg_right lb hp.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) hp.le]
  have mass : 0.2306*(k*h) ≤ h*q := by
    have cost : (k:ℝ)*0.2306 ≤ q := by
      rw [← total,← card_range k,← nsmul_eq_mul,← sum_const]
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono kn) (fun i _ _ => nonneg i))
      exact sum_le_sum (fun i hi => (before i (mem_range.mp hi)).le)
    nlinarith only [mul_le_mul_of_nonneg_right cost hp.le]
  have bounds : 0.2308 < k*h ∧ 0.053 < q*h := by
    by_cases qw : W < k
    · have z : 2308*(n:ℝ) < 10000*k := by exact_mod_cast (show 2308*n < 10000*k by omega)
      constructor <;> nlinarith only [mass,unit,mul_lt_mul_of_pos_right z hp]
    have z : 1778*(n:ℝ) < 10000*((k:ℝ)-q) := by
      have x : 1778*(n:ℝ)+10000*q < 10000*k := by
        exact_mod_cast (show 1778*n+10000*q < 10000*k by omega)
      linarith
    constructor <;> nlinarith only [mass,unit,mul_lt_mul_of_pos_right z hp]
  let t := k-q
  have eq : q+t = k := by omega
  have lower : 0.2308 < ((q+t:ℕ):ℝ)*h := by rw [eq];exact bounds.1
  have first (i) (hi : i < q+t) : 0.2306 < d i := before i (by omega)
  obtain ⟨high,ok⟩ := specialTotal hp unit b nonneg total lower.le (by omega)
    (fun i hi => (first i hi).le)
  refine ⟨t,by omega,?_,high,by rw [eq];exact after,.inr ⟨lower,?_,bounds.2,first⟩,ok⟩
  · rw [Nat.cast_add] at lower
    nlinarith
  rw [eq]
  linarith

end RotaSmallExcess.OrdinaryBudget
