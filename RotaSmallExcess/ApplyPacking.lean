module
public import RotaSmallExcess.BudgetPacking
public import RotaSmallExcess.Partial

@[expose] public section
namespace RotaSmallExcess
open Finset
open scoped Classical

variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z]
  {r : X → Prop} {s : Y → Prop} {G : Graph X Y Z}

private theorem line {p : X → Prop} {a : Prop}
    (allowed : ∀ x, p x → a) (single : ∀ x y, p x → p y → x = y) :
    num p ≤ bit a := by
  by_cases ex : ∃ x, p x
  · obtain ⟨x,hx⟩ := ex
    rw [num_of_unique hx (fun y hy => single y x hy hx)]
    simp [allowed x hx]
  exact (Nat.le_of_not_gt (fun h => ex (num_pos.mp h))).trans (Nat.zero_le _)

/-- Turn the indexed cell assignments into edge-disjoint triangles
and preserve the exact number of savings for every label. -/
theorem encodeSelection (l : I → Z) (inj : Function.Injective l) (P : I → Finset (X × Y))
    (inside : ∀ i, ∀ z ∈ P i, r z.1 ∧ s z.2 ∧ G.xy z.1 z.2 ∧ G.xz z.1 (l i) ∧ G.yz z.2 (l i))
    (rows : ∀ i, Set.InjOn Prod.fst (↑(P i) : Set (X × Y)))
    (cols : ∀ i, Set.InjOn Prod.snd (↑(P i) : Set (X × Y)))
    (single : ∀ i j a, a ∈ P i → a ∈ P j → i = j) :
    ∃ W, Preplaced G r s W ∧ ∀ i, (∑ y, num (fun x => W x y (l i))) = (P i).card := by
  let W (x : X) (y : Y) (z : Z) := ∃ i, l i = z ∧ (x,y) ∈ P i
  refine ⟨W,⟨?_,?_,?_,?_⟩,?_⟩
  · intro x y
    apply line
    · rintro _ ⟨i,rfl,h⟩;exact (inside i _ h).2.2.1
    rintro _ _ ⟨i,rfl,h⟩ ⟨j,rfl,g⟩
    exact congrArg l (single i j _ h g)
  · intro x z
    apply line
    · rintro _ ⟨i,rfl,h⟩;exact (inside i _ h).2.2.2.1
    rintro a b ⟨i,rfl,h⟩ ⟨j,e,g⟩
    obtain rfl := inj e
    exact (Prod.mk.inj (rows _ h g rfl)).2
  · intro y z
    apply line
    · rintro _ ⟨i,rfl,h⟩;exact (inside i _ h).2.2.2.2
    rintro a b ⟨i,rfl,h⟩ ⟨j,e,g⟩
    obtain rfl := inj e
    exact (Prod.mk.inj (cols _ h g rfl)).1
  · rintro x y _ ⟨i,rfl,h⟩
    exact ⟨(inside i _ h).1,(inside i _ h).2.1⟩
  intro i
  have eq (x y) : W x y (l i) ↔ (x,y) ∈ P i := by
    refine ⟨?_,fun h => ⟨i,rfl,h⟩⟩
    rintro ⟨j,e,h⟩
    exact inj e ▸ h
  have count : num (fun z : X × Y => W z.1 z.2 (l i)) = (P i).card := by
    unfold num
    simp [eq]
  rw [← count,num_sum,Fintype.sum_prod_type,sum_comm]
  simp_rw [num_sum]

private theorem trim {p : X → Prop} {q : Y → Prop} {d : ℝ}
    (a : d ≤ num p) (b : d ≤ num q) :
    ∃ U : Finset X, ∃ V : Finset Y, (∀ x ∈ U, p x) ∧ (∀ y ∈ V, q y) ∧
      U.card = V.card ∧ d ≤ U.card := by
  let k := min (num p) (num q)
  obtain ⟨U,u,hu⟩ := exists_subset_card_eq (show k ≤ (univ.filter p).card from min_le_left _ _)
  obtain ⟨V,v,hv⟩ := exists_subset_card_eq (show k ≤ (univ.filter q).card from min_le_right _ _)
  refine ⟨U,V,fun _ h => (mem_filter.mp (u h)).2,fun _ h => (mem_filter.mp (v h)).2,
    hu.trans hv.symm,?_⟩
  rw [hu]
  simpa [k] using le_min a b

private theorem lost {T : Finset X} {p g : X → Prop} {t : ℕ}
    (sub : ∀ x ∈ T, p x) (bad : 1000*num (fun x => ¬g x ∧ p x) ≤ 231*t) :
    1000*Fintype.card (↥T) ≤ 1000*(univ.filter fun x : T => g x).card + 231*t := by
  have le : num (fun x : T => ¬g x) ≤ num (fun x => ¬g x ∧ p x) := by
    unfold num
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro x hx
    simp only [mem_coe,mem_filter,mem_univ,true_and] at hx ⊢
    exact ⟨hx,sub x x.property⟩
  have h := num_not (fun x : T => g x)
  unfold num at *
  omega

/-- Apply the cutoff theorem to actual requests and vacancies. -/
theorem applyPacking {n t : ℕ} {D : ℕ → ℝ} (pack : OrdinaryBudget.Preselect n t D)
    (nx : Fintype.card X = n) (ny : Fintype.card Y = n)
    (l : Fin (n-t) → Z) (inj : Function.Injective l)
    (row : ∀ i : Fin (n-t), (1-D i)*t - 0.000001*n ≤ num (fun x => G.xz x (l i) ∧ r x))
    (col : ∀ i : Fin (n-t), (1-D i)*t - 0.000001*n ≤ num (fun y => G.yz y (l i) ∧ s y))
    (left : ∀ x, r x → 1000*num (fun y => ¬ G.xy x y ∧ s y) ≤ 231*t)
    (right : ∀ y, s y → 1000*num (fun x => ¬ G.xy x y ∧ r x) ≤ 231*t) :
    ∃ W, Preplaced G r s W ∧ ∀ i : Fin (n-t),
      0.7692*((n:ℝ)-t)+0.00003*n ≤ (1-D i)*(n-2*(t:ℝ)) + ∑ y, (num (fun x => W x y (l i)):ℝ) := by
  choose U V ok ok' same high using fun i => trim (row i) (col i)
  let A (i) (x : U i) := univ.filter (fun y : V i => G.xy x y)
  obtain ⟨P,inside,amount,rows,cols,single⟩ :=
    pack (fun i => @Subtype.val X (· ∈ U i)) (fun i => @Subtype.val Y (· ∈ V i)) A nx ny
      (fun _ => Subtype.val_injective) (fun _ => Subtype.val_injective)
      (fun i => by simpa using same i) (fun i => by simpa using high i)
      (fun i x => lost (fun y hy => (ok' i y hy).2) (left _ (ok i x x.property).2))
      (fun i y => by
        have h := lost (T:=U i) (fun x hx => (ok i x hx).2) (right _ (ok' i y y.property).2)
        simpa [A] using h)
  have valid i : ∀ z ∈ P i, r z.1 ∧ s z.2 ∧ G.xy z.1 z.2 ∧ G.xz z.1 (l i) ∧ G.yz z.2 (l i) := by
    intro z hz
    obtain ⟨x,y,e,rfl⟩ := inside i z hz
    have a := ok i x x.property
    have b := ok' i y y.property
    exact ⟨a.2,b.2,(mem_filter.mp e).2,a.1,b.1⟩
  obtain ⟨W,h,e⟩ := encodeSelection l inj P valid rows cols single
  refine ⟨W,h,?_⟩
  intro i
  rw [← Nat.cast_sum,e]
  exact amount i

end RotaSmallExcess
