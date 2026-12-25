module
public import RotaSmallExcess.Control

@[expose] public section
namespace RotaSmallExcess.Crossing
open Finset
open scoped Classical
noncomputable section

variable {u a t : ℝ} {n k : ℕ}

structure Margin (u t : ℝ) (n k f : ℕ) : Prop where
  cross : 0.03*t*n + cap u t*((k:ℝ)+1-0.03*n) + 0.000002*n +
      (cap u t*((k:ℝ) - 0.03*t*n + 0.000002*n) + 0.000001*n) ≤ t*f - 0.000001*n
  rest : 2*((1-t)*((1-t)*((k:ℝ)+1) + 0.000002*n) + 0.000001*n) ≤
    (1-2*t)*f - 0.000002*n

theorem Regime.margin (h : Regime u a t) {s : ℝ} {f : ℕ}
    (eq : (k:ℝ)+1 = s*n) (lo : 0.03 ≤ s) (hi : s ≤ u)
    (freq : supply u a s * n ≤ f) : Margin u t n k f := by
  have z := hall_margin h.lo h.hi h.high h.eq h.top lo hi
  have np : 0 ≤ (n:ℝ) := by positivity
  have tl := h.params.1
  have tp : 0 ≤ t := by linarith
  have cp : 0 ≤ cap u t := tp.trans h.params.2.1
  have u' := h.params.2.2.1
  have q : (k:ℝ) = s*n-1 := by linarith
  constructor
  · rw [q]
    have cu := mul_le_mul_of_nonneg_right u' np
    unfold cap at cp cu ⊢
    linarith only [mul_le_mul_of_nonneg_right z.1 np,cp,cu,
      mul_le_mul_of_nonneg_left freq tp,mul_le_mul_of_nonneg_right (hi.trans h.hi) np,
      mul_nonneg tp np,np]
  · rw [eq]
    linarith only [mul_le_mul_of_nonneg_right z.2 np,mul_nonneg tp np,np,
      mul_le_mul_of_nonneg_left freq (show 0 ≤ 1-2*t by linarith [h.top])]

variable {X Y : Type} [Fintype X] [Fintype Y]
  {B r b : X → Prop} {C s c : Y → Prop} {E : X → Y → Prop}
  {w x p : X → ℝ} {v y q : Y → ℝ}

private theorem crossIneq (zx : Tracks u a t n k w r s E x)
    (zy : Tracks u a t n k v s r (fun j i => E i j) y)
    (hx : Side u a t n w) (hy : Side u a t n v)
    (near : 0.03*(n:ℝ) ≤ k+1) (endk : k ≤ n)
    (cols : ∀ j, num (fun i => E i j) ≤ k)
    (ry : Route u a t n k v s (fun j i => E i j) y C c q (num (gone B r)))
    (sample : |(num (gone B r):ℝ)-t*num B| ≤ 0.000001*n)
    (gap : Margin u t n k (num B)) (i : X) (hi : gone B r i) (j : Y) (hj : c j) :
    num (fun z => c z ∧ E i z) + num (fun z => gone B r z ∧ E z j) ≤ num (gone B r) := by
  have capPos := hx.regime.params
  have le := mul_le_mul_of_nonneg_left (zx.out i hi.2) (show 0 ≤ cap u t by linarith [capPos.1,capPos.2.1])
  have zj := (zy.bounds hy near endk cols j (ry.sub j hj).2).1
  have sub : num (fun z => gone B r z ∧ E z j) ≤ num (gone (fun z => E z j) r) :=
    num_mono fun z hz => ⟨hz.2,hz.1.2⟩
  apply Nat.add_le_add_left sub _ |>.trans
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_add]
  linarith only [le,ry.pick i,zj,gap.cross,(abs_le.mp sample).1]

private theorem stayIneq (zy : Tracks u a t n k v s r (fun j i => E i j) y)
    (hy : Side u a t n v)
    (near : 0.03*(n:ℝ) ≤ k+1) (endk : k ≤ n)
    (cols : ∀ j, num (fun i => E i j) ≤ k)
    (rx : Route u a t n k w r E x B b p (num (gone C s))) (j : Y) (hj : ¬s j) :
    (num (fun z => stay B r b z ∧ E z j):ℝ) ≤
      (1-t)*((1-t)*((k:ℝ)+1) + 0.000002*n) + 0.000001*n := by
  have hj' := (zy.bounds hy near endk cols j hj).2
  exact (rx.rest j).trans (add_le_add_left (mul_le_mul_of_nonneg_left hj'
    (show 0 ≤ 1-t by linarith [hy.regime.top])) _)


theorem triple (zx : Tracks u a t n k w r s E x)
    (zy : Tracks u a t n k v s r (fun j i => E i j) y)
    (hx : Side u a t n w) (hy : Side u a t n v)
    (near : 0.03*(n:ℝ) ≤ k+1) (endk : k ≤ n)
    (rows : ∀ i, num (E i) ≤ k)
    (cols : ∀ j, num (fun i => E i j) ≤ k)
    (rx : Route u a t n k w r E x B b p (num (gone C s)))
    (ry : Route u a t n k v s (fun j i => E i j) y C c q (num (gone B r)))
    (sx : |(num (gone B r):ℝ)-t*num B| ≤ 0.000001*n)
    (sy : |(num (gone C s):ℝ)-t*num C| ≤ 0.000001*n)
    (size : num B = num C)
    (gap : Margin u t n k (num B)) :
    ∃ m, Matches B C (fun i j => ¬E i j) m ∧
      (∀ i, num (fun j => m i j ∧ s j) = bit (b i)) ∧
      (∀ j, num (fun i => m i j ∧ r i) = bit (c j)) := by
  obtain ⟨l,hl⟩ := blocked ry.exactSize.symm (fun i j => ¬E i j) (by
    intro i hi j hj
    simp only [not_not]
    exact crossIneq zx zy hx hy near endk cols ry sx gap i hi j hj)
  obtain ⟨d,hd⟩ := blocked rx.exactSize (fun i j => ¬E i j) (by
    intro i hi j hj
    simp only [not_not]
    have g : Margin u t n k (num C) := size ▸ gap
    have z := crossIneq zy zx hy hx near endk rows rx sy g j hj i hi
    rw [rx.exactSize,Nat.add_comm]
    exact z)
  have equal := staySize rx.sub
  have other := staySize ry.sub
  rw [rx.exactSize] at equal
  rw [ry.exactSize] at other
  obtain ⟨e,he⟩ := blocked (by omega : num (stay B r b) = num (stay C s c)) (fun i j => ¬E i j)
    (by
      intro i hi j hj
      simp only [not_not]
      apply (Nat.cast_le (α:=ℝ)).mp
      rw [Nat.cast_add]
      have a₁ := stayIneq zy hy near endk cols rx j hj.1.2
      have a₂ := stayIneq zx hx near endk rows ry i hi.1.2
      rw [←size] at sy
      have e : (num (stay B r b):ℝ) + num (gone C s) + num (gone B r) = num B := by
        exact_mod_cast equal
      linarith only [a₁,a₂,(abs_le.mp sx).2,(abs_le.mp sy).2,gap.rest,e])
  exact combine rx.sub ry.sub hl hd he

theorem addBlock (zx : Tracks u a t n k w r s E x)
    (zy : Tracks u a t n k v s r (fun j i => E i j) y)
    (hx : Side u a t n w) (hy : Side u a t n v)
    (near : 0.03*(n:ℝ) ≤ k+1) (endk : k+1 ≤ n)
    (rows : ∀ i, num (E i) ≤ k)
    (cols : ∀ j, num (fun i => E i j) ≤ k)
    (sx : |(num (gone B r):ℝ)-t*num B| ≤ 0.000001*n)
    (sy : |(num (gone C s):ℝ)-t*num C| ≤ 0.000001*n)
    (size : num B = num C)
    (gap : Margin u t n k (num B))
    (freq : 0.543*n ≤ (num B:ℝ)) :
    ∃ m x' y', Matches B C (fun i j => ¬E i j) m ∧
      Tracks u a t n (k+1) w r s (fun i j => E i j ∨ m i j) x' ∧
      Tracks u a t n (k+1) v s r (fun j i => E i j ∨ m i j) y' := by
  obtain ⟨b,p,rx⟩ := zx.select hx hy.nx endk freq sx (m:=num (gone C s)) (by rwa [size])
  obtain ⟨c,q,ry⟩ := zy.select hy hx.nx endk (B:=C) (by rwa [←size]) sy (m:=num (gone B r)) (by rwa [←size])
  obtain ⟨m,hm,xx,yy⟩ := triple zx zy hx hy near (by omega) rows cols rx ry sx sy size gap
  have cp : 0 ≤ cap u t := by linarith [hx.regime.params.1,hx.regime.params.2.1]
  refine ⟨m,_,_,hm,zx.advance cp rx.move rx.sub rx.control ?_ ?_,
    zy.advance cp ry.move ry.sub ry.control ?_ ?_⟩
  · intro i
    rw [num_union (fun j h z => hm.inside i j z h),hm.row]
  · intro i
    rw [←xx]
    rw [←num_union (fun j h z => hm.inside i j z.1 h.1)]
    apply num_ext; intro j; unfold gone; tauto
  · intro j
    rw [num_union (fun i h z => hm.inside i j z h),hm.col]
  · intro j
    rw [←yy]
    rw [←num_union (fun i h z => hm.inside i j z.1 h.1)]
    apply num_ext; intro i; unfold gone; tauto
end
end RotaSmallExcess.Crossing

