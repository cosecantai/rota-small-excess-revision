module
public import RotaSmallExcess.Sampling

@[expose] public section
namespace RotaSmallExcess
open Finset
open scoped Classical

private noncomputable def area (n t : ℝ) :=
  0.2308*n^3*t - 0.3846*n^2*t^2 - 0.5128*n*t^3 - 1.2*t^4

private theorem cost {n t d : ℝ} (hn : 0 < n) (ht : 0 ≤ t) (size : t ≤ 0.1778*n)
    (bad : (n-d)*(n-2*t) < 0.7692*(n-t)*n) :
    0.2308*n^3 - 0.7692*n^2*t - 1.5384*n*t^2 - 4.8*t^3 ≤ d*n^2 := by
  apply le_of_mul_le_mul_right _ (show 0 < n-2*t by linarith)
  nlinarith only [mul_le_mul_of_nonneg_right bad.le (sq_nonneg n),
    mul_le_mul_of_nonneg_right (show 9.6*t ≤ 1.7232*n by linarith) (show 0 ≤ t^3 by positivity)]

private theorem increment {n t : ℝ} (hn : 0 < n) (ht : 0 ≤ t) :
    area n (t+1) - area n t ≤ 0.2308*n^3 - 0.7692*n^2*t - 1.5384*n*t^2 - 4.8*t^3 := by
  unfold area
  nlinarith only [sq_nonneg n,sq_nonneg t,mul_nonneg hn.le ht,hn.le,ht]

private theorem areaLower {n K : ℝ} (hn : 0 < n) (kp : 0 ≤ K)
    (low : 0.1778*n ≤ K) (high : K ≤ 0.1779*n) : 0.0247*n^4 ≤ area n K := by
  unfold area
  nlinarith only [mul_le_mul_of_nonneg_right low (show 0 ≤ n^3 by positivity),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ kp high 2) (sq_nonneg n),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ kp high 3) hn.le,
    pow_le_pow_left₀ kp high 4,show 0 ≤ n^4 by positivity]

/-- Summing the cost of each failed ordinary cutoff gives a contradiction
for all input profiles with excess at most 4/125 of the rank. -/
theorem sampledCutoff {n q : ℕ} (hn : 10000 ≤ n) (hq : 125*q ≤ 4*n) (d : ℕ → ℕ)
    (mono : Antitone d) (total : ∑ i ∈ range (n+q), d i = q*n) :
    ∃ t : ℕ, 10000*t ≤ 1778*n ∧ 10000*(q+t) ≤ 2308*n ∧
      (0.7692:ℝ)*((n:ℝ)-t)*n ≤ ((n:ℝ)-d (q+t))*(n-2*(t:ℝ)) := by
  by_contra! bad
  let K := 1778*n/10000 + 1
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hqr : 125*(q:ℝ) ≤ 4*n := by exact_mod_cast hq
  have low : 1778*(n:ℝ) ≤ 10000*K := by exact_mod_cast (show 1778*n ≤ 10000*K by omega)
  have high : 10000*(K:ℝ) ≤ 1779*n := by exact_mod_cast (show 10000*K ≤ 1779*n by omega)
  have A := areaLower pos (Nat.cast_nonneg K) (by linarith) (by linarith)
  have headSum : (q:ℝ)*(0.2308*(n:ℝ)^3) ≤ ∑ i ∈ range q, (d i:ℝ)*(n:ℝ)^2 := by
    have first := cost pos (show (0:ℝ) ≤ 0 by rfl) (by positivity)
      (d := d q) (by simpa using bad 0 (by omega) (by omega))
    simp at first
    calc
      _ = ∑ _ ∈ range q, 0.2308*(n:ℝ)^3 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        exact first.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast mono (mem_range.mp hi).le)
          (sq_nonneg _))
  let F (i : ℕ) := area n i
  have tail : area n K ≤ ∑ i ∈ range K, (d (q+i):ℝ)*(n:ℝ)^2 := by
    calc
      _ = ∑ i ∈ range K, (F (i+1)-F i) := by rw [sum_range_sub]; simp [F,area]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        have := mem_range.mp hi
        have size : 10000*i ≤ 1778*n := by omega
        have sizeR : 10000*(i:ℝ) ≤ 1778*n := by exact_mod_cast size
        unfold F
        rw [Nat.cast_add,Nat.cast_one]
        exact (increment pos (Nat.cast_nonneg _)).trans
          (cost pos (Nat.cast_nonneg _) (by linarith) (bad i size (by omega)))
  have bound : ∑ i ∈ range (q+K), (d i:ℝ)*(n:ℝ)^2 ≤ (q:ℝ)*(n:ℝ)^3 := by
    have le : ∑ i ∈ range (q+K), d i ≤ q*n := by
      rw [← total]
      exact sum_le_sum_of_subset (range_mono (by omega))
    have le' : ∑ i ∈ range (q+K), (d i:ℝ) ≤ (q:ℝ)*n := by exact_mod_cast le
    rw [← sum_mul]
    nlinarith only [mul_le_mul_of_nonneg_right le' (sq_nonneg (n:ℝ))]
  rw [sum_range_add] at bound
  nlinarith only [headSum,tail,bound,A,mul_le_mul_of_nonneg_right hqr
    (show 0 ≤ (n:ℝ)^3 by positivity),show 0 < (n:ℝ)^4 by positivity]

end RotaSmallExcess
