module
public import RotaSmallExcess.Options
public import RotaSmallExcess.CellSample
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum

@[expose] public section
namespace RotaSmallExcess.Quota
open Finset
open scoped Classical

/-- Thin all regular factors simultaneously by marking cells, shared
across labels. Each request loses its expected proportion up to δn. -/
theorem thin {ρ δ : ℝ} (rp : 0 ≤ ρ) (ru : ρ ≤ 1) (dp : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
        {X Y : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
        (A : ∀ i, X i → Finset (Y i)) (cell : ∀ i, X i → Y i → V)
        (r : ℕ), Fintype.card I ≤ 2*n → (∀ i, Fintype.card (X i) ≤ n) →
      (∀ i, Fintype.card (Y i) ≤ n) →
      (∀ i x, Function.Injective (cell i x)) →
      (∀ i y, Function.Injective (fun x => cell i x y)) →
      (∀ i x, (A i x).card = r) →
      (∀ i y, (univ.filter fun x => y ∈ A i x).card = r) →
      ∃ R : Finset V, (∀ i x,
        |(((A i x).filter fun y => cell i x y ∈ R).card:ℝ) - ρ*r| ≤ δ*n) ∧
        ∀ i y, |((univ.filter fun x => y ∈ A i x ∧ cell i x y ∈ R).card:ℝ) - ρ*r| ≤ δ*n := by
  obtain ⟨N,sample⟩ := cellSample rp ru dp
  refine ⟨N,?_⟩
  intro n large I V _ _ _ X Y _ _ _ A cell r ni nx ny injX injY row col
  let T : (Σ i, X i ⊕ Y i) → Finset V := fun p => Sum.elim
    (fun x => (A p.1 x).image (cell p.1 x))
    (fun y => (univ.filter fun x => y ∈ A p.1 x).image (fun x => cell p.1 x y)) p.2
  have sz : Fintype.card (Σ i, X i ⊕ Y i) ≤ 4*n^2 := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _i : I, 2*n := by
        apply sum_le_sum
        intro i _
        rw [Fintype.card_sum]
        have := nx i
        have := ny i
        omega
      _ ≤ _ := by
        rw [sum_const,card_univ,smul_eq_mul]
        exact (Nat.mul_le_mul_right _ ni).trans_eq (by ring)
  have bound (p) : (T p).card ≤ n := by
    rcases p with ⟨i,x|y⟩
    · exact card_image_le.trans ((card_le_univ (A i x)).trans (ny i))
    · exact card_image_le.trans ((card_le_univ _).trans (nx i))
  obtain ⟨R,good⟩ := sample n large T sz bound
  refine ⟨R,?_,?_⟩
  · intro i x
    have h := good ⟨i,.inl x⟩
    change |((((A i x).image (cell i x)) ∩ R).card:ℝ) -
      ρ*((A i x).image (cell i x)).card| ≤ _ at h
    rw [← filter_mem_eq_inter,filter_image,card_image_of_injective _ (injX i x),
      card_image_of_injective _ (injX i x),row] at h
    exact h
  intro i y
  have h := good ⟨i,.inr y⟩
  dsimp only [T,Sum.elim_inr] at h
  rw [← filter_mem_eq_inter,filter_image,card_image_of_injective _ (injY i y),
    card_image_of_injective _ (injY i y),col,filter_filter] at h
  exact h

/-- From each factor of degree at least .08n, a .001 reserve with
error 10⁻¹¹n yields at least floor(10⁻¹²n) cell-disjoint options.
At most floor(10⁻⁵n) entries per option are dummy cells. -/
theorem optionsOfThin {X Y V : Type} [Fintype X] [DecidableEq V] [DecidableEq Y]
    (A : X → Finset Y) (cell : X → Y → V) (R : Finset V)
    {r n : ℕ} (large : 10^13 ≤ n) (order : Fintype.card X ≤ n) (deg : 8*n ≤ 100*r)
    (row : ∀ x, |(((A x).filter fun y => cell x y ∈ R).card:ℝ) - 0.001*r| ≤
      0.00000000001*n)
    (col : ∀ y, |((univ.filter fun x => y ∈ A x ∧ cell x y ∈ R).card:ℝ) - 0.001*r| ≤
      0.00000000001*n) :
    ∃ f : Fin (n/10^12) → X → Y ⊕ Fin (n/10^5), (∀ j, Function.Injective (f j)) ∧
      (∀ j x y, f j x = Sum.inl y → y ∈ A x ∧ cell x y ∈ R) ∧
      ∀ j l x y, f j x = Sum.inl y → f l x = Sum.inl y → j = l := by
  let B x := (A x).filter fun y => cell x y ∈ R
  let L := 0.001*(r:ℝ) - 0.00000000002*n
  let D := 0.001*(r:ℝ) + 0.00000000001*n
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have rp : 8*(n:ℝ) ≤ 100*r := by exact_mod_cast deg
  have op : (Fintype.card X:ℝ) ≤ n := by exact_mod_cast order
  have d : (n:ℝ) ≤ 200000*((n/10^5:ℕ):ℝ) := by
    exact_mod_cast (show n ≤ 200000*(n/10^5) by omega)
  have k : 1000000000000*((n/10^12:ℕ):ℝ) ≤ n := by
    exact_mod_cast (show 1000000000000*(n/10^12) ≤ n by omega)
  have low : 0.00008*(n:ℝ) ≤ D := by unfold D;linarith
  have dp : 0 < D := by linarith
  have dl : L ≤ D := by unfold D L;linarith
  have gap : (Fintype.card X:ℝ)*(D-L) ≤ ((n/10^5:ℕ):ℝ)*D := by
    have eq : D-L = 0.00000000003*n := by unfold D L;ring
    rw [eq]
    nlinarith only [mul_le_mul_of_nonneg_right op np.le, mul_le_mul_of_nonneg_right d dp.le,
      mul_le_mul_of_nonneg_right low np.le,sq_nonneg (n:ℝ)]
  have lb x : L + ((n/10^12:ℕ):ℝ) ≤ (B x).card := by
    unfold L B
    linarith [(abs_le.mp (row x)).1]
  have ub y : ((univ.filter fun x => y ∈ B x).card:ℝ) ≤ D := by
    have h := (abs_le.mp (col y)).2
    simp only [B,mem_filter,D]
    linarith
  obtain ⟨f,fi,fe,fu⟩ := reserveOptions B dp dl gap lb ub
  exact ⟨f,fi,fun j x y h => mem_filter.mp (fe j x y h),fu⟩

end RotaSmallExcess.Quota
