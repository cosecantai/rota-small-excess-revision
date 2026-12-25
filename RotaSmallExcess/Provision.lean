module
public import RotaSmallExcess.Thin
public import Mathlib.Data.Fintype.Prod

@[expose] public section
namespace RotaSmallExcess.Packing
open Finset
open scoped Classical

variable {X Y U V : Type} [DecidableEq X] [DecidableEq Y] [Fintype U] [Fintype V]

noncomputable def cells (u : U → X) (v : V → Y) (p : U → V → Prop) :=
  (univ.filter (fun a : U × V => p a.1 a.2)).image fun a => (u a.1,v a.2)

theorem memCells (u : U → X) (v : V → Y) (p : U → V → Prop) (z : X × Y) :
    z ∈ cells u v p ↔ ∃ x y, p x y ∧ (u x,v y) = z := by
  simp [cells]

variable (u : U → X) (v : V → Y) (ui : Function.Injective u) (vi : Function.Injective v)

include ui vi
private theorem counts (p : U → V → Prop) :
    (cells u v p).card = ∑ x, (univ.filter fun y => p x y).card := by
  have f : Function.Injective (fun a : U × V => (u a.1,v a.2)) :=
    fun _ _ h => Prod.ext (ui (Prod.mk.inj h).1) (vi (Prod.mk.inj h).2)
  rw [cells,card_image_of_injective _ f]
  simp_rw [card_filter]
  rw [Fintype.sum_prod_type]

omit vi in
private theorem rowBound (p : U → V → Prop) {D : ℝ}
    (dp : 0 ≤ D) (h : ∀ x, ((univ.filter fun y => p x y).card:ℝ) ≤ D) (a : X) :
    (((cells u v p).filter fun z => z.1 = a).card:ℝ) ≤ D := by
  rcases ((cells u v p).filter fun z => z.1 = a).eq_empty_or_nonempty with e|⟨z,hz⟩
  · simpa [e] using dp
  obtain ⟨x,y,_,rfl⟩ := (memCells _ _ _ _).mp (mem_filter.mp hz).1
  have e : u x = a := (mem_filter.mp hz).2
  apply le_trans _ (h x)
  apply Nat.cast_le.mpr
  have sub : ((cells u v p).filter fun z => z.1 = a) ⊆
      (univ.filter fun y => p x y).image (fun y => (a,v y)) := by
    intro b hb
    obtain ⟨x',y',ok,rfl⟩ := (memCells _ _ _ _).mp (mem_filter.mp hb).1
    have eq : u x' = a := (mem_filter.mp hb).2
    obtain rfl := ui (eq.trans e.symm)
    exact mem_image.mpr ⟨y',mem_filter.mpr ⟨mem_univ _,ok⟩,by rw [eq]⟩
  exact (card_le_card sub).trans card_image_le

omit ui in
private theorem colBound (p : U → V → Prop) {D : ℝ}
    (dp : 0 ≤ D) (h : ∀ y, ((univ.filter fun x => p x y).card:ℝ) ≤ D) (b : Y) :
    (((cells u v p).filter fun z => z.2 = b).card:ℝ) ≤ D := by
  rcases ((cells u v p).filter fun z => z.2 = b).eq_empty_or_nonempty with e|⟨z,hz⟩
  · simpa [e] using dp
  obtain ⟨x,y,_,rfl⟩ := (memCells _ _ _ _).mp (mem_filter.mp hz).1
  have e : v y = b := (mem_filter.mp hz).2
  apply le_trans _ (h y)
  apply Nat.cast_le.mpr
  have sub : ((cells u v p).filter fun z => z.2 = b) ⊆
      (univ.filter fun x => p x y).image (fun x => (u x,b)) := by
    intro a ha
    obtain ⟨x',y',ok,rfl⟩ := (memCells _ _ _ _).mp (mem_filter.mp ha).1
    have eq : v y' = b := (mem_filter.mp ha).2
    obtain rfl := vi (eq.trans e.symm)
    exact mem_image.mpr ⟨x',mem_filter.mpr ⟨mem_univ _,ok⟩,by rw [eq]⟩
  exact (card_le_card sub).trans card_image_le

private theorem deriveOptions {k d q : ℕ} (f : Fin k → U → V ⊕ Fin d)
    (inj : ∀ j, Function.Injective (f j))
    (uniq : ∀ j l x y, f j x = Sum.inl y → f l x = Sum.inl y → j = l)
    (quota : q+d ≤ Fintype.card U) :
    let F := fun j => cells u v (fun x y => f j x = Sum.inl y)
    (∀ j, Set.InjOn Prod.fst (↑(F j) : Set (X × Y))) ∧
    (∀ j, Set.InjOn Prod.snd (↑(F j) : Set (X × Y))) ∧
    (∀ j, q ≤ (F j).card) ∧
    ∀ j l a, a ∈ F j → a ∈ F l → j = l := by
  intro F
  refine ⟨?_,?_,?_,?_⟩
  · intro j a ha b hb eq
    obtain ⟨x,y,h,rfl⟩ := (memCells _ _ _ _).mp ha
    obtain ⟨z,w,g,rfl⟩ := (memCells _ _ _ _).mp hb
    obtain rfl := ui eq
    rw [Sum.inl.inj (h.symm.trans g)]
  · intro j a ha b hb eq
    obtain ⟨x,y,h,rfl⟩ := (memCells _ _ _ _).mp ha
    obtain ⟨z,w,g,rfl⟩ := (memCells _ _ _ _).mp hb
    obtain rfl := vi eq
    rw [inj j (h.trans g.symm)]
  · intro j
    let B := univ.filter fun x => ∃ y, f j x = Sum.inl y
    have few : Bᶜ.card ≤ d := by
      have sub : Bᶜ.image (f j) ⊆ univ.image (Sum.inr : Fin d → V ⊕ Fin d) := by
        intro z hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        cases e : f j x with
        | inl y => exact False.elim ((mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ _,y,e⟩))
        | inr i => exact mem_image_of_mem _ (mem_univ _)
      rw [← card_image_of_injective _ (inj j)]
      exact (card_le_card sub).trans (card_image_le.trans (by simp))
    have many : q ≤ B.card := by
      have := card_add_card_compl B
      omega
    have sub : B.image u ⊆ (F j).image Prod.fst := by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy⟩ := (mem_filter.mp hx).2
      exact mem_image.mpr ⟨(u x,v y),(memCells _ _ _ _).mpr ⟨x,y,hy,rfl⟩,rfl⟩
    rw [← card_image_of_injective B ui] at many
    exact many.trans ((card_le_card sub).trans card_image_le)
  intro j l a ha hb
  obtain ⟨x,y,h,rfl⟩ := (memCells _ _ _ _).mp ha
  obtain ⟨z,w,g,eq⟩ := (memCells _ _ _ _).mp hb
  obtain rfl := ui (Prod.mk.inj eq).1
  obtain rfl := vi (Prod.mk.inj eq).2
  exact uniq _ _ _ _ h g

/-- From a regular factor and two-sided thinning estimates construct
the ordinary cell set and the family of large reserve matchings. -/
theorem provision [DecidableEq V] (A : U → Finset V) (R : Finset (X × Y))
    {n q t : ℕ} (large : 10^13 ≤ n) (order : Fintype.card U ≤ n)
    (big : 17*n ≤ 100*t) (req : 769*t ≤ 1000*Fintype.card U)
    (quota : q+n/10^5 ≤ Fintype.card U)
    (row : ∀ x, (A x).card = t/2)
    (col : ∀ y, (univ.filter fun x => y ∈ A x).card = t/2)
    (thinRow : ∀ x, |(((A x).filter fun y => (u x,v y) ∈ R).card:ℝ) -
      0.001*((t/2:ℕ):ℝ)| ≤ 0.00000000001*n)
    (thinCol : ∀ y, |((univ.filter fun x => y ∈ A x ∧ (u x,v y) ∈ R).card:ℝ) -
      0.001*((t/2:ℕ):ℝ)| ≤ 0.00000000001*n) :
    ∃ (S : Finset (X × Y)) (F : Fin (n/10^12) → Finset (X × Y)),
      (∀ a ∈ S, a ∉ R ∧ ∃ x y, y ∈ A x ∧ (u x,v y) = a) ∧
      (∀ j, ∀ a ∈ F j, a ∈ R ∧ ∃ x y, y ∈ A x ∧ (u x,v y) = a) ∧
      380*t^2/1000 ≤ S.card ∧
      (∀ a, (S.filter fun z => z.1 = a).card * q ≤ S.card) ∧
      (∀ b, (S.filter fun z => z.2 = b).card * q ≤ S.card) ∧
      (∀ j, Set.InjOn Prod.fst (↑(F j) : Set (X × Y))) ∧
      (∀ j, Set.InjOn Prod.snd (↑(F j) : Set (X × Y))) ∧
      (∀ j, q ≤ (F j).card) ∧ ∀ j l a, a ∈ F j → a ∈ F l → j = l := by
  obtain ⟨f,inj,inside,uniq⟩ := Quota.optionsOfThin A (fun x y => (u x,v y)) R
    large order (by omega) thinRow thinCol
  let p x y := y ∈ A x ∧ (u x,v y) ∉ R
  let S := cells u v p
  let F := fun j => cells u v (fun x y => f j x = Sum.inl y)
  let r := ((t/2:ℕ):ℝ)
  let L := 0.999*r - 0.00000000001*n
  let D := 0.999*r + 0.00000000001*n
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have tp : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have tn : 17*(n:ℝ) ≤ 100*t := by exact_mod_cast big
  have lower : 49999*(t:ℝ) ≤ 100000*r := by
    unfold r
    exact_mod_cast (show 49999*t ≤ 100000*(t/2) by omega)
  have Lp : 0.499*(t:ℝ) ≤ L := by unfold L;linarith
  have Dp : 0.08*(n:ℝ) ≤ D := by unfold D;linarith
  have hp : 769*(t:ℝ) ≤ 1000*Fintype.card U := by exact_mod_cast req
  have rows (x : U) : L ≤ ((univ.filter fun y => p x y).card:ℝ) ∧
      ((univ.filter fun y => p x y).card:ℝ) ≤ D := by
    have h := card_filter_add_card_filter_not (s:=A x) (fun y => (u x,v y) ∈ R)
    rw [row] at h
    have eq : (((A x).filter fun y => (u x,v y) ∈ R).card:ℝ) +
        (((A x).filter fun y => (u x,v y) ∉ R).card:ℝ) = r := by unfold r;exact_mod_cast h
    have re : (univ.filter fun y => p x y) = (A x).filter fun y => (u x,v y) ∉ R := by
      ext y; simp [p]
    rw [re]
    have a := abs_le.mp (thinRow x)
    unfold L D r at *
    constructor <;> linarith
  have mass : (Fintype.card U:ℝ)*L ≤ S.card := by
    unfold S
    rw [counts u v ui vi,Nat.cast_sum,← card_univ,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x _
    convert (rows x).1 using 4
  have capacity : D*q ≤ (S.card:ℝ) := by
    have qn : 200000*(q:ℝ)+n ≤ 200000*Fintype.card U := by
      exact_mod_cast (show 200000*q+n ≤ 200000*Fintype.card U by omega)
    have un : (Fintype.card U:ℝ) ≤ n := by exact_mod_cast order
    have eq : D - L = 0.00000000002*n := by unfold D L;ring
    nlinarith only [mass,mul_le_mul_of_nonneg_right qn (by linarith : 0 ≤ D),
      mul_le_mul_of_nonneg_right Dp np.le,mul_le_mul_of_nonneg_right un np.le,
      congrArg (fun z => (Fintype.card U:ℝ)*z) eq,sq_nonneg (n:ℝ)]
  refine ⟨S,F,?_,?_,?_,?_,?_,deriveOptions u v ui vi f inj uniq quota⟩
  · intro a ha
    obtain ⟨x,y,⟨h,k⟩,rfl⟩ := (memCells _ _ p _).mp ha
    exact ⟨k,x,y,h,rfl⟩
  · intro j a ha
    obtain ⟨x,y,h,rfl⟩ := (memCells _ _ _ _).mp ha
    exact ⟨(inside _ _ _ h).2,x,y,(inside _ _ _ h).1,rfl⟩
  · have m : 1000*((380*t^2/1000:ℕ):ℝ) ≤ 380*(t:ℝ)^2 := by
      exact_mod_cast (show 1000*(380*t^2/1000) ≤ 380*t^2 by omega)
    apply (Nat.cast_le (α:=ℝ)).mp
    nlinarith only [m,mass,mul_le_mul_of_nonneg_left Lp (Nat.cast_nonneg (Fintype.card U)),
      mul_le_mul_of_nonneg_right hp tp.le,sq_nonneg (t:ℝ)]
  · intro a
    have ub := rowBound u v ui p (by linarith : 0 ≤ D) (fun x => by convert (rows x).2 using 4) a
    exact_mod_cast (mul_le_mul_of_nonneg_right ub (Nat.cast_nonneg (α:=ℝ) q)).trans capacity
  · intro b
    have cols (y : V) : ((univ.filter fun x => p x y).card:ℝ) ≤ D := by
      have h := card_filter_add_card_filter_not (s:=univ.filter fun x => y ∈ A x)
        (fun x => (u x,v y) ∈ R)
      rw [col,filter_filter,filter_filter] at h
      have eq : ((univ.filter fun x => y ∈ A x ∧ (u x,v y) ∈ R).card:ℝ) +
          ((univ.filter fun x => p x y).card:ℝ) = r := by unfold r;exact_mod_cast h
      have a := abs_le.mp (thinCol y)
      unfold D r at *
      linarith
    have ub := colBound u v vi p (by linarith : 0 ≤ D) (fun y => by convert cols y using 4) b
    exact_mod_cast (mul_le_mul_of_nonneg_right ub (Nat.cast_nonneg (α:=ℝ) q)).trans capacity

end RotaSmallExcess.Packing
