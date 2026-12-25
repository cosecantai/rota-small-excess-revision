module
public import RotaSmallExcess.Plan
public import RotaSmallExcess.Margins
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace RotaSmallExcess.Crossing
open Finset
open scoped Classical
noncomputable section

variable {n q t k : ℕ} {d : ℕ → ℕ} {u a τ : ℝ}

structure Census (n q t : ℕ) (d : ℕ → ℕ) (u a τ : ℝ) : Prop where
  large : 10^80 ≤ n
  un : u*n = (q:ℝ)+t
  an : a*n = q
  tn : τ*n = t
  mono : Antitone d
  total : ∑ i ∈ range (n+q), d i = q*n
  kind : CrossingCase n q t d
  ratio : Regime u a τ

private theorem accounting (mono : Antitone d)
    (total : ∑ i ∈ range (n+q), d i = q*n)
    (kind : CrossingCase n q t d) (k : ℕ) (hk : k ≤ q+t) :
    k*(10000*d (k-1))+(q+t-k)*(2306*n) ≤ 10000*(q*n) := by
  have b := kind.2.1
  rw [←total,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset (range_mono (by omega : k+(q+t-k) ≤ n+q)))
  rw [sum_range_add]
  apply Nat.add_le_add
  · calc
      _ = ∑ _ ∈ range k, 10000*d (k-1) := by simp
      _ ≤ _ := sum_le_sum fun i hi =>
        Nat.mul_le_mul_left _ (mono (by have := mem_range.mp hi; omega))
  · calc
      _ = ∑ _ ∈ range (q+t-k), 2306*n := by simp
      _ ≤ _ := sum_le_sum fun i hi => (kind.2.2.2 _ (by have := mem_range.mp hi; omega)).le

theorem census (large : 10^80 ≤ n)
    (budget : 50*q ≤ 3*n) (high : 10000*t ≤ 2002*n)
    (mono : Antitone d) (total : ∑ i ∈ range (n+q), d i = q*n)
    (kind : CrossingCase n q t d) : ∃ u a τ, Census n q t d u a τ := by
  let u := ((q:ℝ)+t)/n
  let a := (q:ℝ)/n
  let τ := (t:ℝ)/n
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have un : u*n = (q:ℝ)+t := div_mul_cancel₀ _ np.ne'
  have an : a*n = q := div_mul_cancel₀ _ np.ne'
  have tn : τ*n = t := div_mul_cancel₀ _ np.ne'
  refine ⟨u,a,τ,large,un,an,tn,mono,total,kind,?_⟩
  have e := accounting mono total kind 0 (by omega)
  simp at e
  obtain ⟨lo,hi,low,_⟩ := kind
  have h₁ : 2308*(n:ℝ) < 10000*(q+t:ℝ) := by exact_mod_cast lo
  have h₂ : 10000*(q+t:ℝ) ≤ 2602*n := by exact_mod_cast hi
  have h₃ : 53*(n:ℝ) < 1000*q := by exact_mod_cast low
  have h₄ : 50*(q:ℝ) ≤ 3*n := by exact_mod_cast budget
  have h₅ : 10000*(t:ℝ) ≤ 2002*n := by exact_mod_cast high
  have h₆ : ((q:ℝ)+t)*(2306*n) ≤ 10000*(q*(n:ℝ)) := by exact_mod_cast e
  constructor
  · apply le_of_mul_le_mul_right _ np; linarith
  · apply le_of_mul_le_mul_right _ np; linarith
  · apply le_of_mul_le_mul_right _ np; linarith
  · apply le_of_mul_le_mul_right _ np; linarith
  · apply mul_right_cancel₀ np.ne'; linarith
  · apply le_of_mul_le_mul_right _ np; linarith
  · apply le_of_mul_le_mul_right _ (mul_pos np np)
    linarith only [congrArg (fun z => z*(n:ℝ)) un,congrArg (fun z => z*(n:ℝ)) an,h₆]

theorem Census.bounds (h : Census n q t d u a τ) {m : ℕ}
    (start : 3*n/100 ≤ k) (stop : k < q+t) (deficit : d k + m = n) :
    0.543*(n:ℝ) ≤ m ∧ Margin u τ n k m := by
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := h.large;omega)
  let v := ((k:ℝ)+1)/n
  have vn : v*n = (k:ℝ)+1 := div_mul_cancel₀ _ np.ne'
  have lo : 0.03 ≤ v := by
    apply le_of_mul_le_mul_right _ np
    have x : 3*(n:ℝ) ≤ 100*(k+1) := by exact_mod_cast (show 3*n ≤ 100*(k+1) by omega)
    linarith
  have hi : v ≤ u := by
    apply le_of_mul_le_mul_right _ np
    have x : (k:ℝ)+1 ≤ q+t := by exact_mod_cast (show k+1 ≤ q+t by omega)
    linarith [h.un]
  have e := accounting h.mono h.total h.kind (k+1) stop
  rw [Nat.add_sub_cancel] at e
  have e' : ((k:ℝ)+1)*(10000*d k)+((q:ℝ)+t-((k:ℝ)+1))*(2306*n) ≤ 10000*(q*(n:ℝ)) := by
    have x : ((k:ℝ)+1)*(10000*d k)+((q+t-(k+1):ℕ):ℝ)*(2306*n) ≤ 10000*(q*(n:ℝ)) := by exact_mod_cast e
    rw [Nat.cast_sub stop] at x
    push_cast at x
    exact x
  have z : supply u a v * n ≤ m := by
    have vp : 0 < v := by linarith
    have df : (d k:ℝ)+m = n := by exact_mod_cast deficit
    apply le_of_mul_le_mul_right _ (mul_pos vp np)
    have eq : supply u a v*v = 0.7694*v - (a-0.2306*u) := by
      unfold supply
      rw [sub_mul,div_mul_cancel₀ _ vp.ne']
      ring
    linarith only [e',congrArg (fun z => z*(n:ℝ)^2) eq,congrArg (fun z => z*(n:ℝ)) h.un,
      congrArg (fun z => z*(n:ℝ)) h.an,congrArg (fun z => z*(n:ℝ)) vn,
      congrArg (fun z => z*(m:ℝ)) vn,congrArg (fun z => z*((k:ℝ)+1)) df]
  have low : 0.543 ≤ supply u a v := by
    unfold supply
    rw [le_sub_comm,div_le_iff₀ (by linarith : 0 < v)]
    linarith [h.ratio.lo,h.ratio.high]
  exact ⟨(mul_le_mul_of_nonneg_right low np.le).trans z,h.ratio.margin vn.symm lo hi z⟩


variable {Z : Type} [Fintype Z]

theorem Census.loads (h : Census n q t d u a τ) (e : Z ≃ Fin (n+q))
    (B : Fin n → Z → Prop) (rows : ∀ i, num (B i) = n)
    (deficit : ∀ l, d (e l).val + num (fun i => B i l) = n) :
    ∃ w, Side u a τ n w ∧ ∀ i, (num (fun l => B i l ∧ early e (q+t) l):ℝ) = w i*n := by
  let T := early e (q+t)
  let counts (i : Fin n) := num (fun l => B i l ∧ T l)
  let w (i : Fin n) := (counts i:ℝ)/n
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := h.large;omega)
  have b := h.kind.2.1
  have nt : num T = q+t := num_early _ (by omega)
  have bound (i : Fin n) : t ≤ counts i ∧ counts i ≤ q+t := by
    have upper : counts i ≤ num T := num_mono (fun _ p => p.2)
    have low : num (fun l => B i l ∧ ¬T l) ≤ num (fun l => ¬T l) := num_mono (fun _ p => p.2)
    have x := num_not T
    rw [Fintype.card_congr e,Fintype.card_fin] at x
    have y := num_split (B i) T
    rw [rows] at y
    unfold counts at *
    omega
  have identity (i : Fin n) : w i * n = counts i := div_mul_cancel₀ _ np.ne'
  refine ⟨w,⟨Fintype.card_fin _,h.large,h.ratio,?_,?_⟩,fun i => (identity i).symm⟩
  · intro i
    have a₁ : (t:ℝ) ≤ counts i := by exact_mod_cast (bound i).1
    have a₂ : (counts i:ℝ) ≤ q+t := by exact_mod_cast (bound i).2
    constructor <;> apply le_of_mul_le_mul_right _ np <;> linarith [identity i,h.un,h.tn]
  have all : 10000 * ∑ i, counts i ≤ (q+t)*(7694*n) := by
    unfold counts
    rw [num_exchange (fun i l => B i l ∧ T l),mul_sum,←nt,num_sum,sum_mul]
    apply sum_le_sum
    intro l _
    by_cases hl : T l
    · simp [hl]
      have m := h.kind.2.2.2 (e l).val hl
      have g := deficit l
      omega
    · simp [hl]
  have all' : 10000 * ∑ i, (counts i:ℝ) ≤ ((q:ℝ)+t)*(7694*n) := by exact_mod_cast all
  apply le_of_mul_le_mul_right _ np
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sub_mul,sum_mul]
  simp only [identity]
  linarith only [all',congrArg (fun z => z*(n:ℝ)) h.un,congrArg (fun z => z*(n:ℝ)) h.an,
    congrArg (fun z => z*(n:ℝ)) h.tn]

end
end RotaSmallExcess.Crossing

