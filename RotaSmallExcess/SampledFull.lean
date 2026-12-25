module
public import RotaSmallExcess.Full
public import RotaSmallExcess.SampledCutoff

@[expose] public section
namespace RotaSmallExcess
open Finset
open scoped Classical

/-- Ordinary cutoff using balanced deletion. The count is an upper bound
on the number of labels missing from more than D rows. -/
def PassesSample (n q : ℕ) (count : ℕ → ℕ) : Prop :=
  ∃ t D : ℕ, 10000*t ≤ 1778*n ∧ 10000*(q+t) ≤ 2308*n ∧
    (0.7692:ℝ)*((n:ℝ)-t)*n ≤ ((n:ℝ)-D)*(n-2*(t:ℝ)) ∧ count D ≤ q+t

theorem sampledGrid {n q N₀ : ℕ} {Z : Type} [Fintype Z]
    (ext : AtDensity 0.231 N₀) (large : 10^32 ≤ n) (enough : 2*N₀ ≤ n)
    (M : Matroid Z) (B : Fin n → Z → Prop)
    (base : ∀ i, M.IsBase {l | B i l}) (rows : ∀ i, num (B i) = n)
    (used : ∀ l, ∃ i, B i l) (nz : Fintype.card Z = n+q)
    (hq : 72*q ≤ 5*n)
    (h : 125*q ≤ 4*n ∨ PassesSample n q (fun D => num (fun z => num (fun i => B i z) + D < n))) :
    ∃ f : Fin n → Fin n → Z, (∀ i, Set.range (f i) = {l | B i l}) ∧
      (∀ j, M.IsBase (Set.range (fun i => f i j))) ∧ (∀ i, Function.Injective (f i)) ∧
      (∀ j, Function.Injective (fun i => f i j)) := by
  obtain ⟨e,d,mono,total,hdef⟩ := sortDeficits (Fintype.card_fin _) nz rows
  obtain ⟨t,D,size,vac,test,high⟩ : ∃ t D : ℕ, 10000*t ≤ 1778*n ∧ 10000*(q+t) ≤ 2308*n ∧
      (0.7692:ℝ)*((n:ℝ)-t)*n ≤ ((n:ℝ)-D)*(n-2*(t:ℝ)) ∧
      ∀ l, ¬early e (q+t) l → n ≤ num (fun i => B i l) + D := by
    rcases h with small | ⟨t,D,size,vac,test,few⟩
    · obtain ⟨t,size,vac,test⟩ := sampledCutoff (by omega) small d mono total
      refine ⟨t,d (q+t),size,vac,test,?_⟩
      intro l hl
      have := mono (show q+t ≤ (e l).val from Nat.le_of_not_gt hl)
      have := hdef l
      omega
    · refine ⟨t,D,size,vac,test,?_⟩
      dsimp only at few
      intro l hl
      by_contra! bad
      have sub : num (early e (q+t+1)) ≤ num (fun z => num (fun i => B i z) + D < n) := by
        apply num_mono
        intro z hz
        unfold early at hz hl
        have := mono (show (e z).val ≤ (e l).val by omega)
        have := hdef l
        have := hdef z
        omega
      rw [num_early e (by omega)] at sub
      omega
  obtain ⟨C,T,targets,freq,hT⟩ := ordinaryPlacement M B (by omega) hq
    (show 12*(q+t) ≤ 5*n by omega) base rows used e d mono total hdef
  have cols (j : Fin n) : num (C j) = n := by
    have h := (targets j).encard_eq_encard_of_isBase (base ⟨0,by omega⟩)
    rw [num_encard,num_encard,rows] at h
    exact_mod_cast h
  obtain ⟨V,hV,_⟩ := hT.sampleComplete ext (Fintype.card_fin _) (Fintype.card_fin _)
    nz rows cols freq (num_early e (by omega)) high large enough size rfl vac test
  obtain ⟨f,hf,hb,hinj,hj⟩ := hV.read (by simp [rows])
  exact ⟨f,hf,fun j => (hb j).symm ▸ targets j,hinj,hj⟩

/-- Unconditional 3.2 percent bound for arbitrary input profiles. -/
theorem sampledExcess :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ {E : Type*} (M : Matroid E) (B : Fin n → Set E),
      M.eRank = n → (∀ i, M.IsBase (B i)) →
      125 * ((fun x => M.closure {x}) '' (⋃ i, B i)).ncard ≤ 129*n →
      ∃ f : Fin n → Fin n → E,
        (∀ i, Function.Injective (f i) ∧ Set.range (f i) = B i) ∧
        (∀ j, Function.Injective (fun i => f i j) ∧ M.IsBase (Set.range (fun i => f i j))) := by
  obtain ⟨N,_,ext⟩ := externalDensity (δ := 0.231) (by norm_num)
  refine ⟨2*N+10^32,?_⟩
  intro n large E M B rank base small
  apply setGridFromProfile (fun q _ => 125*q ≤ 4*n) _ (by omega) M B rank base
  · intro q c size upper
    omega
  · intro q Z _ A P bases rows used nz hq
    exact sampledGrid ext (by omega) (by omega) A P bases rows used nz (by omega) (.inl hq)

/-- At larger excess, including six percent, a test on input frequencies suffices. -/
theorem sampledProfile :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ {E : Type*} (M : Matroid E) (B : Fin n → Set E),
      M.eRank = n → (∀ i, M.IsBase (B i)) →
      ∀ q : ℕ, ((fun x => M.closure {x}) '' (⋃ i, B i)).ncard = n+q →
      72*q ≤ 5*n → PassesSample n q (fun D => (uncommon M B D).ncard) →
      ∃ f : Fin n → Fin n → E,
        (∀ i, Function.Injective (f i) ∧ Set.range (f i) = B i) ∧
        (∀ j, Function.Injective (fun i => f i j) ∧ M.IsBase (Set.range (fun i => f i j))) := by
  obtain ⟨N,_,ext⟩ := externalDensity (δ := 0.231) (by norm_num)
  refine ⟨2*N+10^32,?_⟩
  intro n large E M B rank base q count hq test
  apply setGridFromProfile (fun q' c => q' = q ∧ PassesSample n q c) _ (by omega) M B rank base
  · intro q' c size upper
    obtain ⟨t,D,a,b,r,few⟩ := test
    exact ⟨by omega,t,D,a,b,r,(upper D).trans few⟩
  · rintro q' Z _ A P bases rows used nz ⟨rfl,h⟩
    exact sampledGrid ext (by omega) (by omega) A P bases rows used nz hq (.inr h)

end RotaSmallExcess
