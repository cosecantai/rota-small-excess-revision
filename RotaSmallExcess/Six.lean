module
public import RotaSmallExcess.Carry
public import RotaSmallExcess.PackedFull

@[expose] public section
namespace RotaSmallExcess
open Finset
open scoped Classical

theorem crossingPlacement (n q : ℕ) (large : 10^80 ≤ n) (budget : 50*q ≤ 3*n) :
    CrossingsAt n q := by
  intro Z _ M B base rows used nz e d mono total deficit t lo hi _cap kind
  obtain ⟨u,a,τ,h⟩ := Crossing.census large budget hi mono total kind
  obtain ⟨C,T,targets,freq,placed⟩ := twelvePlacement M B (by omega) base rows used
    (early e (3*n/100)) (by rw [num_early e (by omega)]; omega)
  have cols (j) : num (C j) = n := by
    have eq := (targets j).encard_eq_encard_of_isBase (base ⟨0,by omega⟩)
    rw [num_encard,num_encard,rows] at eq
    exact_mod_cast eq
  obtain ⟨w,hx,lx⟩ := h.loads e B rows deficit
  obtain ⟨v,hy,ly⟩ := h.loads e C cols (fun l => by rw [←freq]; exact deficit l)
  obtain ⟨r,s,nr,ns,sr,ss,start⟩ := h.start B C nz lo placed hx hy
  obtain ⟨V,fill,good⟩ := h.finish hx hy nr ns sr ss lx ly
    (h.run deficit freq hx hy sr ss start)
  exact ⟨C,V,r,s,targets,freq,fill,good⟩

/-- For all sufficiently large ranks, up to six percent extra parallel
classes are allowed in the union of the input bases. -/
theorem sixPercent :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ {E : Type*} (M : Matroid E) (B : Fin n → Set E),
      M.eRank = n → (∀ i, M.IsBase (B i)) →
      50 * ((fun x => M.closure {x}) '' (⋃ i, B i)).ncard ≤ 53*n →
      ∃ f : Fin n → Fin n → E,
        (∀ i, Function.Injective (f i) ∧ Set.range (f i) = B i) ∧
        (∀ j, Function.Injective (fun i => f i j) ∧ M.IsBase (Set.range (fun i => f i j))) :=
  sixOfCrossings ⟨10^80,fun n q large budget _ => crossingPlacement n q large budget⟩

end RotaSmallExcess
