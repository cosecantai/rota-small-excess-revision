module
public import RotaSmallExcess.Placement

@[expose] public section
namespace RotaSmallExcess
open scoped Classical

variable {E : Type*} {n N₀ : ℕ} {M : Matroid E} {B : Fin n → Set E}

private theorem enumerate (rank : M.eRank = n) (base : ∀ i, M.IsBase (B i)) :
    ∃ g : Fin n → Fin n → E, (∀ i, Function.Injective (g i) ∧ Set.range (g i) = B i) ∧
      classes M g = (fun x => M.closure {x}) '' (⋃ i, B i) := by
  have size (i : Fin n) : (B i).encard = n := (base i).encard_eq_eRank.trans rank
  let _ (i : Fin n) := (Set.finite_of_encard_eq_coe (size i)).fintype
  have card (i : Fin n) : Fintype.card (B i) = n := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Set.ncard_def,size]
    simp
  let e (i : Fin n) := (Fintype.equivFinOfCardEq (card i)).symm
  let g (i j : Fin n) : E := (e i j).val
  have rg (i : Fin n) : Set.range (g i) = B i := by
    ext x
    constructor
    · rintro ⟨j,rfl⟩; exact (e i j).property
    · intro hx; obtain ⟨j,hj⟩ := (e i).surjective ⟨x,hx⟩
      exact ⟨j,congrArg Subtype.val hj⟩
  refine ⟨g,fun i => ⟨Subtype.val_injective.comp (e i).injective,rg i⟩,?_⟩
  ext l
  constructor
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨g i j,Set.mem_iUnion.mpr ⟨i,(e i j).property⟩,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    rw [←rg i] at hi
    obtain ⟨j,rfl⟩ := hi
    exact ⟨(i,j),rfl⟩

theorem setGridFromProfile (test : ℕ → (ℕ → ℕ) → Prop)
    (solve : ∀ {q : ℕ} {Z : Type} [Fintype Z] (N : Matroid Z) (P : Fin n → Z → Prop),
      (∀ i, N.IsBase {l | P i l}) → (∀ i, num (P i) = n) →
      (∀ l, ∃ i, P i l) → Fintype.card Z = n+q →
      test q (fun D => num (fun z => num (fun i => P i z) + D < n)) →
      ∃ f : Fin n → Fin n → Z, (∀ i, Set.range (f i) = {l | P i l}) ∧
        (∀ j, N.IsBase (Set.range (fun i => f i j))) ∧ (∀ i, Function.Injective (f i)) ∧
        (∀ j, Function.Injective (fun i => f i j)))
    (hn : 0 < n) (M : Matroid E) (B : Fin n → Set E)
    (rank : M.eRank = n) (base : ∀ i, M.IsBase (B i))
    (allow : ∀ (q : ℕ) (c : ℕ → ℕ), ((fun x => M.closure {x}) '' (⋃ i, B i)).ncard = n+q →
      (∀ D, c D ≤ (uncommon M B D).ncard) → test q c) :
      ∃ f : Fin n → Fin n → E,
        (∀ i, Function.Injective (f i) ∧ Set.range (f i) = B i) ∧
        (∀ j, Function.Injective (fun i => f i j) ∧ M.IsBase (Set.range (fun i => f i j))) := by
  obtain ⟨g,hg,hc⟩ := enumerate rank base
  have ranges : (fun i => Set.range (g i)) = B := funext fun i => (hg i).2
  obtain ⟨σ,hσ⟩ := liftProfile (test := test) solve M g hn
    (fun i => by rw [(hg i).2]; exact base i) (fun i => (hg i).1)
    (by rw [hc,ranges]; exact allow)
  let f (i j : Fin n) := g i (σ i j)
  have rows (i : Fin n) : Function.Injective (f i) ∧ Set.range (f i) = B i := by
    refine ⟨(hg i).1.comp (σ i).injective,?_⟩
    rw [← (hg i).2]
    ext x
    constructor
    · rintro ⟨j,rfl⟩; exact ⟨σ i j,rfl⟩
    · rintro ⟨k,rfl⟩
      obtain ⟨j,rfl⟩ := (σ i).surjective k
      exact ⟨j,rfl⟩
  refine ⟨f,rows,fun j => ⟨?_,hσ j⟩⟩
  let c (i : Fin n) := f i j
  have eq : (Set.range c).encard = n := (hσ j).encard_eq_eRank.trans rank
  have card : Fintype.card (Fin n) = Fintype.card (Set.range c) := by
    rw [← Nat.card_eq_fintype_card (α := Set.range c),Nat.card_coe_set_eq,Set.ncard_def,eq]
    simp
  have inj := ((Fintype.bijective_iff_surjective_and_card (Set.rangeFactorization c)).mpr
    ⟨Set.rangeFactorization_surjective,card⟩).1
  exact fun i k h => inj (Subtype.ext h)

/-- Use bases as sets and give both the row and column bijectivity data. -/
theorem setGridFromLabels {a : ℕ} (solve : ∀ q, a*q ≤ n → GridFromLabels n q) (hn : 0 < n) :
    ∀ (M : Matroid E) (B : Fin n → Set E),
      M.eRank = n → (∀ i, M.IsBase (B i)) →
      a * ((fun x => M.closure {x}) '' (⋃ i, B i)).ncard ≤ (a+1)*n →
      ∃ f : Fin n → Fin n → E,
        (∀ i, Function.Injective (f i) ∧ Set.range (f i) = B i) ∧
        (∀ j, Function.Injective (fun i => f i j) ∧ M.IsBase (Set.range (fun i => f i j))) := by
  intro M B rank base few
  apply setGridFromProfile (fun q _ => a*q ≤ n) _ hn M B rank base
  · intro q c h _
    rw [h,mul_add,add_mul,one_mul] at few
    omega
  · intro q Z _ N P bases rows used nz h
    exact solve q h N P bases rows used nz

/-- Use bases as sets and give both the row and column bijectivity data. -/
theorem setsOfThreshold (ext : TriangleThreshold N₀) (hn : 2*N₀+1 ≤ n) :
    ∀ (M : Matroid E) (B : Fin n → Set E),
      M.eRank = n → (∀ i, M.IsBase (B i)) →
      50 * ((fun x => M.closure {x}) '' (⋃ i, B i)).ncard ≤ 51*n →
      ∃ f : Fin n → Fin n → E,
        (∀ i, Function.Injective (f i) ∧ Set.range (f i) = B i) ∧
        (∀ j, Function.Injective (fun i => f i j) ∧ M.IsBase (Set.range (fun i => f i j))) := by
  apply setGridFromLabels (a := 50) _ (by omega)
  intro q hq Z _ N P hP size used hz
  exact labelGrid placement ext N P (by omega) (by omega) hP size used hz hq

end RotaSmallExcess
