module
public import RotaSmallExcess.Full
public import RotaSmallExcess.Frontier

@[expose] public section
namespace RotaSmallExcess
open Finset
open scoped Classical

/-- Unconditional 5.322248 percent excess, the product of the ordinary
cutoff and the special deficit threshold. -/
theorem packedExcess :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ {E : Type*} (M : Matroid E) (B : Fin n → Set E),
      M.eRank = n → (∀ i, M.IsBase (B i)) →
      12500000 * ((fun x => M.closure {x}) '' (⋃ i, B i)).ncard ≤ 13165281*n →
      ∃ f : Fin n → Fin n → E,
        (∀ i, Function.Injective (f i) ∧ Set.range (f i) = B i) ∧
        (∀ j, Function.Injective (fun i => f i j) ∧ M.IsBase (Set.range (fun i => f i j))) := by
  obtain ⟨N₀,_,ext⟩ := externalDensity (δ:=0.231) (by norm_num)
  obtain ⟨N,solve⟩ := packedGrid ext
  refine ⟨N+1,?_⟩
  intro n large E M B rank base small
  apply setGridFromProfile (fun q _ => 12500000*q ≤ 665281*n) _ (by omega) M B rank base
  · intro q c size upper
    omega
  · intro q Z _ A P bases rows used nz hq
    exact solve n q (by omega) (by omega) (.inl hq) A P bases rows used nz

/-- A precise reduction of the six-percent theorem to the crossing
placement. The extra hypothesis is confined to the narrow range of
inputs where ordinary splitting may fail. -/
theorem sixOfCrossings
    (construct : ∃ N : ℕ, ∀ n q : ℕ, N ≤ n → 50*q ≤ 3*n →
      665281*n < 12500000*q → CrossingsAt n q) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ {E : Type*} (M : Matroid E) (B : Fin n → Set E),
      M.eRank = n → (∀ i, M.IsBase (B i)) →
      50 * ((fun x => M.closure {x}) '' (⋃ i, B i)).ncard ≤ 53*n →
      ∃ f : Fin n → Fin n → E,
        (∀ i, Function.Injective (f i) ∧ Set.range (f i) = B i) ∧
        (∀ j, Function.Injective (fun i => f i j) ∧ M.IsBase (Set.range (fun i => f i j))) := by
  obtain ⟨N₀,_,ext⟩ := externalDensity (δ:=0.231) (by norm_num)
  obtain ⟨N,solve⟩ := packedGrid ext
  obtain ⟨K,cross⟩ := construct
  refine ⟨N+K+1,?_⟩
  intro n large E M B rank base small
  apply setGridFromProfile (fun q _ => 50*q ≤ 3*n) _ (by omega) M B rank base
  · intro q c size upper
    omega
  · intro q Z _ A P bases rows used nz hq
    have h : 12500000*q ≤ 665281*n ∨ CrossingsAt n q :=
      or_iff_not_imp_left.mpr (fun b => cross n q (by omega) hq (lt_of_not_ge b))
    exact solve n q (by omega) hq h A P bases rows used nz

end RotaSmallExcess
