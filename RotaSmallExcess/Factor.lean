module
public import Mathlib.Tactic.FieldSimp
public import RotaSmallExcess.Allocation
public import RotaSmallExcess.Crossing
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Fintype.Prod

@[expose] public section
namespace RotaSmallExcess.Quota
open Finset RotaAllocation
open scoped Classical
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

omit [Fintype X] in
private theorem distinctQuota (r : ℕ) :
    RankLaw (fun U : Finset (X × Fin r) => min r (U.image Prod.fst).card) := by
  refine ⟨fun _ => (min_le_right _ _).trans card_image_le,fun _ _ h =>
    min_le_min_left _ (card_le_card (image_mono Prod.fst h)),?_⟩
  intro S T
  have sub : (S ∩ T).image Prod.fst ⊆ S.image Prod.fst ∩ T.image Prod.fst :=
    subset_inter (image_mono Prod.fst inter_subset_left) (image_mono Prod.fst inter_subset_right)
  have := card_le_card sub
  have := card_union_add_card_inter (S.image Prod.fst) (T.image Prod.fst)
  have := card_le_card (image_mono Prod.fst (inter_subset_left (s₁:=S) (s₂:=T)))
  have := card_le_card (image_mono Prod.fst (inter_subset_right (s₁:=S) (s₂:=T)))
  rw [image_union]
  omega

/-- A regular bipartite factor by assigning r copies of each row to
columns. Column independence requires distinct rows and size at most r. -/
theorem factorOfCuts (A : Y → Finset X) (r : ℕ) (size : Fintype.card X = Fintype.card Y)
    (cuts : ∀ S : Finset X, ∀ T : Finset Y,
      S.card*r ≤ (∑ y ∈ T, (S ∩ A y).card) + (Fintype.card Y - T.card)*r) :
    ∃ B : Y → Finset X, (∀ y, B y ⊆ A y) ∧ (∀ y, (B y).card = r) ∧
      ∀ x, (univ.filter (fun y => x ∈ B y)).card = r := by
  let P y := A y ×ˢ (univ : Finset (Fin r))
  let rank (_ : Y) (U : Finset (X × Fin r)) := min r (U.image Prod.fst).card
  have hall (U : Finset (X × Fin r)) (_ : U ⊆ univ) :
      U.card ≤ ∑ y, rank y (U ∩ P y) := by
    let S := U.image Prod.fst
    let T := univ.filter (fun y => (S ∩ A y).card ≤ r)
    have sub : U ⊆ S ×ˢ (univ : Finset (Fin r)) := fun e he =>
      mem_product.mpr ⟨mem_image_of_mem Prod.fst he,mem_univ _⟩
    have ub := card_le_card sub
    rw [card_product,card_univ,Fintype.card_fin] at ub
    apply (ub.trans (cuts S T)).trans
    have eq (y) : (U ∩ P y).image Prod.fst = S ∩ A y := by
      ext x
      constructor
      · intro hx
        obtain ⟨e,he,rfl⟩ := mem_image.mp hx
        exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp he).1,
          (mem_product.mp (mem_inter.mp he).2).1⟩
      intro hx
      obtain ⟨a,b⟩ := mem_inter.mp hx
      obtain ⟨e,he,rfl⟩ := mem_image.mp a
      exact mem_image.mpr ⟨e,mem_inter.mpr ⟨he,mem_product.mpr ⟨b,mem_univ _⟩⟩,rfl⟩
    rw [← sum_add_sum_compl T (fun y => rank y (U ∩ P y))]
    apply Nat.add_le_add
    · apply sum_le_sum
      intro y hy
      simp [rank,eq,min_eq_right (mem_filter.mp hy).2]
    · have h : (Fintype.card Y - T.card)*r = ∑ _y ∈ Tᶜ, r := by simp [card_compl]
      rw [h]
      apply sum_le_sum
      intro y hy
      have h : r ≤ (S ∩ A y).card := le_of_not_ge fun z =>
        (mem_compl.mp hy) (mem_filter.mpr ⟨mem_univ _,z⟩)
      simp [rank,eq,min_eq_left h]
  obtain ⟨Q,part,allowed,full⟩ := select univ P rank (fun _ => distinctQuota r)
    (fun _ => subset_univ _) hall
  let B y := (Q y).image Prod.fst
  have col (y) : (Q y).card ≤ r := (full y).symm.trans_le (min_le_left _ _)
  have eq : ∀ y, (Q y).card = r := fun y =>
    (sum_eq_sum_iff_of_le (fun y _ => col y)).mp (by
      rw [part.sum_card];simp [Fintype.card_prod,size]) y (mem_univ _)
  have br (y) : (B y).card = r := by
    have h : r ≤ (B y).card :=
      (eq y).symm.trans_le ((full y).symm.trans_le (min_le_right _ _))
    exact le_antisymm (card_image_le.trans (col y)) h
  refine ⟨B,?_,br,?_⟩
  · intro y x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (allowed y he)).1
  have lb (x : X) : r ≤ (univ.filter fun y => x ∈ B y).card := by
    have assign : ∀ j : Fin r, ∃! y, (x,j) ∈ Q y := fun j => part.2 _ (mem_univ _)
    choose f hf using fun j => (assign j).exists
    have inj : Function.Injective f := by
      intro j k he
      have injQ : Set.InjOn (Prod.fst : X × Fin r → X) (↑(Q (f k)) : Set (X × Fin r)) :=
        card_image_iff.mp ((br (f k)).trans (eq (f k)).symm)
      have e : (x,j) = (x,k) := injQ (he ▸ hf j) (hf k) rfl
      exact (Prod.mk.inj e).2
    rw [← Fintype.card_fin r,← card_univ]
    exact card_le_card_of_injOn f (fun j _ => mem_filter.mpr
      ⟨mem_univ _,mem_image.mpr ⟨(x,j),hf j,rfl⟩⟩) inj.injOn
  intro x
  symm
  apply (sum_eq_sum_iff_of_le (fun x _ => lb x)).mp _ x (mem_univ _)
  simp_rw [card_filter]
  rw [sum_comm]
  simp_rw [← card_filter,filter_mem_eq_inter,univ_inter,br]
  simp [size]

private theorem cutSize {x y h t r E : ℝ} (tp : 0 < t) (rp : 0 ≤ r)
    (size : 0.769*t ≤ h) (half : 2*r ≤ t) (xp : 0 ≤ x) (xy : x ≤ y)
    (yh : y ≤ h) (ep : 0 ≤ E) (edges : x * (y-0.231*t) ≤ E) :
    (x+y-h)*r ≤ E := by
  by_cases h0 : x+y-h ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg h0 rp).trans ep
  have c := Crossing.factor_cut (x := x/t) (y := y/t) (v := h/t)
    ((le_div_iff₀ tp).mpr size) (div_le_div_of_nonneg_right xy tp.le)
    (div_le_div_of_nonneg_right yh tp.le) (div_nonneg xp tp.le)
  field_simp at c
  nlinarith only [c,edges,mul_le_mul_of_nonneg_left half (le_of_not_ge h0)]

omit [Fintype Y] [DecidableEq Y] in
private theorem countEdges (A : Y → Finset X) (S : Finset X) (T : Finset Y)
    {t : ℝ} (loss : ∀ y, (Fintype.card X:ℝ) ≤ (A y).card + 0.231*t) :
    (T.card:ℝ)*(S.card-0.231*t) ≤ ↑(∑ y ∈ T, (S ∩ A y).card) := by
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y _
  have u : ((S ∪ A y).card:ℝ) ≤ Fintype.card X := by exact_mod_cast card_le_univ _
  have id : ((S ∪ A y).card:ℝ) + (S ∩ A y).card = S.card + ((A y).card:ℝ) := by
    exact_mod_cast card_union_add_card_inter S (A y)
  linarith [loss y]

/-- The factor required for the ordinary and crossing preselection.
Both request sets have h vertices and miss at most 0.231t neighbours. -/
theorem regularFactor (A : Y → Finset X) {t : ℕ} (tp : 0 < t)
    (size : Fintype.card X = Fintype.card Y)
    (large : 769*t ≤ 1000*Fintype.card X)
    (left : ∀ y, 1000*Fintype.card X ≤ 1000*(A y).card + 231*t)
    (right : ∀ x, 1000*Fintype.card Y ≤ 1000*(univ.filter fun y => x ∈ A y).card + 231*t) :
    ∃ B : Y → Finset X, (∀ y, B y ⊆ A y) ∧ (∀ y, (B y).card = t/2) ∧
      ∀ x, (univ.filter (fun y => x ∈ B y)).card = t/2 := by
  apply factorOfCuts A _ size
  intro S T
  let E := ∑ y ∈ T, (S ∩ A y).card
  let r := t/2
  have tp' : 0 < (t:ℝ) := by exact_mod_cast tp
  have half : 2*(r:ℝ) ≤ t := by exact_mod_cast (show 2*r ≤ t by omega)
  have sz : 769*(t:ℝ) ≤ 1000*Fintype.card Y := by rw [←size];exact_mod_cast large
  have minH : 0.769*(t:ℝ) ≤ Fintype.card Y := by linarith
  have hs : (S.card:ℝ) ≤ Fintype.card Y := by rw [←size];exact_mod_cast card_le_univ _
  have ht : (T.card:ℝ) ≤ Fintype.card Y := by exact_mod_cast card_le_univ _
  have bound : ((S.card:ℝ)+T.card-Fintype.card Y)*r ≤ E := by
    rcases le_total (T.card:ℝ) (S.card:ℝ) with a|a
    · rw [add_comm]
      apply cutSize tp' (Nat.cast_nonneg r) minH half (by positivity) a hs (by positivity)
      apply countEdges
      intro y
      have k : 1000*(Fintype.card X:ℝ) ≤ 1000*(A y).card + 231*t := by exact_mod_cast left y
      linarith
    · let C x := univ.filter fun y => x ∈ A y
      have eq : E = ∑ x ∈ S, (T ∩ C x).card := by
        have c := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (s := T) (t := S) (fun y x => x ∈ A y)
        simpa [bipartiteAbove,bipartiteBelow,filter_mem_eq_inter,E,C,inter_filter] using c
      rw [eq]
      apply cutSize tp' (Nat.cast_nonneg r) minH half (by positivity) a ht (by positivity)
      apply countEdges
      intro x
      have k : 1000*(Fintype.card Y:ℝ) ≤ 1000*(C x).card + 231*t := by exact_mod_cast right x
      linarith
  have result : (S.card:ℝ)*r ≤ E + ((Fintype.card Y - T.card:ℕ):ℝ)*r := by
    rw [Nat.cast_sub (card_le_univ _)]
    nlinarith
  exact_mod_cast result

end RotaSmallExcess.Quota
