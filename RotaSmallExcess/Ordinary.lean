module
public import RotaSmallExcess.Placement
public import RotaSmallExcess.FrequencyTest

/-! Ordinary placements in the six percent range. The first twelfth of
the labels are handled by mass balancing. For each later label, the
sum of all deficits forces its frequency above twice the prefix length. -/

@[expose] public section
namespace RotaSmallExcess
open Finset
open scoped Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {n q k : ℕ}
variable {B : X → Z → Prop} {C : Y → Z → Prop}

theorem ordinaryFrequency (hq : 72*q ≤ 5*n) (lo : n/12 ≤ k) (hi : 12*(k+1) ≤ 5*n)
    (d : ℕ → ℕ) (mono : Antitone d) (total : ∑ i ∈ range (n+q), d i = q*n) :
    d k + 2*(k+1) ≤ n := by
  have small : (k+1) * d k ≤ q*n := by
    rw [← total]
    calc
      _ = ∑ _i ∈ range (k+1), d k := by simp
      _ ≤ ∑ i ∈ range (k+1), d i := sum_le_sum fun i hi' =>
        mono (Nat.le_of_lt_succ (mem_range.mp hi'))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; omega)
  have low : n ≤ 12*(k+1) := by omega
  have quadratic := mul_le_mul_of_nonneg_right low (Nat.zero_le (5*n-12*(k+1)))
  rw [Nat.mul_sub,Nat.mul_sub] at quadratic
  have m₁ := Nat.mul_le_mul_left n hi
  have m₂ := Nat.mul_le_mul_left (12*(k+1)) hi
  have bound : 5*n*n + 144*(k+1)*(k+1) ≤ 72*(k+1)*n := by
    have step : n*(5*n) + 12*(k+1)*(12*(k+1)) ≤ n*(12*(k+1)) + 12*(k+1)*(5*n) := by omega
    nlinarith only [step]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 72*(k+1) by omega)
  nlinarith only [bound, Nat.mul_le_mul_right n hq,small]

theorem extendOrdinary (hq : 72*q ≤ 5*n) (hk : 12*k ≤ 5*n)
    (e : Z ≃ Fin (n+q)) (d : ℕ → ℕ) (mono : Antitone d)
    (total : ∑ i ∈ range (n+q), d i = q*n)
    (deficit : ∀ l, d (e l).val + num (fun i => B i l) = n)
    (freq : ∀ l, num (fun i => B i l) = num (fun j => C j l))
    (initial : ∃ T, Placed B C (early e (min k (n/12))) T) :
    ∃ T, Placed B C (early e k) T := by
  induction k with
  | zero => exact initial
  | succ k ih =>
    by_cases hk' : k+1 ≤ n/12
    · rwa [min_eq_left hk'] at initial
    rw [min_eq_right (by omega)] at initial
    obtain ⟨T,h⟩ := ih (by omega) (by rwa [min_eq_right (by omega)])
    let l := e.symm ⟨k, by omega⟩
    have el : (e l).val = k := by simp [l]
    have hd := ordinaryFrequency hq (by omega) hk d mono total
    have hl := deficit l
    rw [el] at hl
    have large : 2 * num (early e k) ≤ num (fun i => B i l) := by
      rw [num_early e (by omega)]; omega
    obtain ⟨U,hU⟩ := h.extend l (by simp [early,el]) (freq l) large
    have he : early e (k+1) = fun z => early e k z ∨ z = l := by
      ext z
      have hz : z = l ↔ (e z).val = k := by
        rw [← el, Fin.val_inj,e.injective.eq_iff]
      rw [hz]
      unfold early
      omega
    rw [he]
    exact ⟨U,hU⟩

/-- All ordinary cutoffs in the paper lie in this larger interval. -/
theorem ordinaryPlacement (M : Matroid Z) (B : Fin n → Z → Prop)
    (hn : 0 < n) (hq : 72*q ≤ 5*n) (hk : 12*k ≤ 5*n)
    (base : ∀ i, M.IsBase {l | B i l}) (rows : ∀ i, num (B i) = n)
    (used : ∀ l, ∃ i, B i l)
    (e : Z ≃ Fin (n+q)) (d : ℕ → ℕ) (mono : Antitone d)
    (total : ∑ i ∈ range (n+q), d i = q*n)
    (deficit : ∀ l, d (e l).val + num (fun i => B i l) = n) :
    ∃ (C : Fin n → Z → Prop) (T : _), (∀ j, M.IsBase {l | C j l}) ∧
      (∀ l, num (fun i => B i l) = num (fun j => C j l)) ∧ Placed B C (early e k) T := by
  obtain ⟨C,T,targets,freq,init⟩ := twelvePlacement M B hn base rows used
    (early e (min k (n/12))) (by rw [num_early e (by omega)]; omega)
  obtain ⟨U,hU⟩ := extendOrdinary hq hk e d mono total deficit freq ⟨T,init⟩
  exact ⟨C,U,targets,freq,hU⟩

/-- A deterministic window where no preselection or sampling is needed.
The deficit count refers only to the input rows. -/
theorem ordinaryGrid {N₀ D : ℕ} (ext : AtDensity (2308/10000) N₀)
    (pos : 1 ≤ N₀) (large : 2*N₀ ≤ n)
    (M : Matroid Z) (B : Fin n → Z → Prop)
    (base : ∀ i, M.IsBase {l | B i l}) (rows : ∀ i, num (B i) = n)
    (used : ∀ l, ∃ i, B i l) (nz : Fintype.card Z = n+q)
    (hq : 72*q ≤ 5*n) (hk : q ≤ k)
    (dk : 10000*k ≤ 2308*(n-(k-q)))
    (dd : 10000*(D+(k-q)) ≤ 2308*(n-(k-q)))
    (few : num (fun z => num (fun i => B i z) + D < n) ≤ k) :
    ∃ f : Fin n → Fin n → Z, (∀ i, Set.range (f i) = {l | B i l}) ∧
      (∀ j, M.IsBase (Set.range (fun i => f i j))) ∧ (∀ i, Function.Injective (f i)) ∧
      (∀ j, Function.Injective (fun i => f i j)) := by
  obtain ⟨e,d,mono,total,hdef⟩ := sortDeficits (Fintype.card_fin _) nz rows
  obtain ⟨C,T,targets,freq,hT⟩ := ordinaryPlacement M B (by omega) hq
    (show 12*k ≤ 5*n by omega) base rows used e d mono total hdef
  have cols (j : Fin n) : num (C j) = n := by
    have h := (targets j).encard_eq_encard_of_isBase (base ⟨0,by omega⟩)
    rw [num_encard,num_encard,rows] at h
    exact_mod_cast h
  have high (l : Z) (hl : ¬early e k l) : n ≤ num (fun i => B i l) + D := by
    by_contra! bad
    have sub : num (early e (k+1)) ≤ num (fun z => num (fun i => B i z) + D < n) := by
      apply num_mono
      intro z hz
      unfold early at hz hl
      have := mono (show (e z).val ≤ (e l).val by omega)
      have := hdef l
      have := hdef z
      omega
    rw [num_early e (by omega)] at sub
    omega
  have cast {a b : ℕ} (h : 10000*a ≤ 2308*b) : (a:ℝ) ≤ 2308/10000 * (b:ℝ) := by
    have hh : 10000*(a:ℝ) ≤ 2308*(b:ℝ) := by exact_mod_cast h
    linarith
  obtain ⟨V,hV,_⟩ := hT.frequencyTest ext (by norm_num) pos
    (Fintype.card_fin _) (Fintype.card_fin _) nz rows cols freq (num_early e (by omega))
    high hk (by omega) (cast dk) (cast dd)
  obtain ⟨f,hf,hb,hinj,hj⟩ := hV.read (by simp [rows])
  exact ⟨f,hf,fun j => (hb j).symm ▸ targets j,hinj,hj⟩

end RotaSmallExcess
