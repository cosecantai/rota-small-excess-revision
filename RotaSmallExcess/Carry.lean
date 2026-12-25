module
public import RotaSmallExcess.Census
public import RotaSmallExcess.Frontier

@[expose] public section
namespace RotaSmallExcess.Crossing
open Finset
open scoped Classical
noncomputable section

variable {n q t k : ℕ} {d : ℕ → ℕ} {u a τ : ℝ}
  {Z : Type} [Fintype Z] {B C : Fin n → Z → Prop}
  {e : Z ≃ Fin (n+q)} {T : Fin n → Fin n → Z → Prop}
  {w v : Fin n → ℝ} {r s : Fin n → Prop}

def used (T : Fin n → Fin n → Z → Prop) (i j : Fin n) := ¬ vacancy T i j

theorem rowCounts (h : Placed B C (early e k) T) (i : Fin n) :
    num (used T i) = num (fun l => B i l ∧ early e k l) := by
  have good := h.vacantRow i
  have comp := num_not (vacancy T i)
  unfold used
  omega

theorem colCounts (h : Placed B C (early e k) T) (j : Fin n) :
    num (fun i => used T i j) = num (fun l => C j l ∧ early e k l) := by
  have good := h.vacantCol j
  have comp := num_not (fun i => vacancy T i j)
  unfold used
  omega

theorem limits (h : Placed B C (early e k) T) (hk : k ≤ n+q) :
    (∀ i, num (used T i) ≤ k) ∧ (∀ j, num (fun i => used T i j) ≤ k) := by
  constructor
  · intro i
    rw [rowCounts h i]
    exact (num_mono fun l z => z.2).trans (num_early e hk).le
  intro j
  rw [colCounts h j]
  exact (num_mono fun l z => z.2).trans (num_early e hk).le

theorem extend (h : Placed B C (early e k) T)
    {l : Z} (el : (e l).val = k) {m : Fin n → Fin n → Prop}
    (hm : Matches (fun i => B i l) (fun j => C j l) (fun i j => ¬used T i j) m) :
    ∃ V, Placed B C (early e (k+1)) V ∧ used V = (fun i j => used T i j ∨ m i j) := by
  let U (i j : Fin n) (z : Z) := z = l ∧ m i j
  have g : Placed B C (fun z => z=l) U := by
    constructor
    · intro i j
      exact (num_singleton l (fun _ => m i j)).trans_le (bit_le _)
    · intro i z
      by_cases hz : z = l
      · subst z; simpa [U] using hm.row i
      · simp [U,hz]
    · intro j z
      by_cases hz : z = l
      · subst z; simpa [U] using hm.col j
      · simp [U,hz]
  have he : early e (k+1) = fun z => early e k z ∨ z = l := by
    ext z
    have hz : z = l ↔ (e z).val = k := by rw [← el, Fin.val_inj,e.injective.eq_iff]
    rw [hz]
    unfold early
    omega
  rw [he]
  refine ⟨_,h.merge g (by rintro z ⟨hz,rfl⟩; simp [early,el] at hz) (fun i j z x => not_not.mp (hm.inside i j x.2)),?_⟩
  ext i j
  have pos (A : Z → Prop) : num A ≠ 0 ↔ ∃ z, A z := Nat.pos_iff_ne_zero.symm.trans num_pos
  change (num _ ≠ 0) ↔ (num _ ≠ 0 ∨ _)
  rw [pos,pos]
  simp [U,exists_or]

def Sample (t : ℝ) (r : Fin n → Prop) (B : Fin n → Z → Prop) : Prop :=
  ∀ z, |(num (gone (fun i => B i z) r):ℝ)-t*num (fun i => B i z)| ≤ 0.000001*n

def Carries (u a τ : ℝ) (e : Z ≃ Fin (n+q)) (k : ℕ)
    (B C : Fin n → Z → Prop) (w v : Fin n → ℝ) (r s : Fin n → Prop) : Prop :=
  ∃ T x y, Placed B C (early e k) T ∧ Tracks u a τ n k w r s (used T) x ∧
    Tracks u a τ n k v s r (fun j i => used T i j) y

theorem Census.run (h : Census n q t d u a τ)
    (deficit : ∀ l, d (e l).val + num (fun i => B i l) = n)
    (freq : ∀ l, num (fun i => B i l) = num (fun j => C j l))
    (hx : Side u a τ n w) (hy : Side u a τ n v)
    (sx : Sample τ r B) (sy : Sample τ s C)
    (start : Carries u a τ e (3*n/100) B C w v r s) :
    Carries u a τ e (q+t) B C w v r s := by
  have high := h.kind.2.1
  have low := h.kind.1
  suffices go : ∀ k : ℕ, 3*n/100 ≤ k → k ≤ q+t → Carries u a τ e k B C w v r s from
    go _ (by omega) le_rfl
  intro k ge le
  induction k,ge using Nat.le_induction with
  | base => exact start
  | succ k ge ih =>
    obtain ⟨T,x,y,placed,zx,zy⟩ := ih (by omega)
    let l := e.symm ⟨k,by omega⟩
    have el : (e l).val = k := by simp [l]
    have near : 0.03*(n:ℝ) ≤ k+1 := by
      have z : 3*(n:ℝ) ≤ 100*(k+1) := by exact_mod_cast (show 3*n ≤ 100*(k+1) by omega)
      linarith
    have dc := deficit l
    rw [el] at dc
    obtain ⟨large,gap⟩ := h.bounds ge le dc
    have bound := limits placed (by omega)
    obtain ⟨m,x',y',hm,hx',hy'⟩ := addBlock zx zy hx hy near (by omega) bound.1 bound.2
      (sx l) (sy l) (freq l) gap large
    obtain ⟨V,placedV,eq⟩ := extend placed el hm
    exact ⟨V,x',y',placedV,by rw [eq]; exact hx',by rw [eq]; exact hy'⟩


theorem Census.sample (h : Census n q t d u a τ) (B : Fin n → Z → Prop)
    (E : Fin n → Fin n → Prop) (nz : Fintype.card Z = n+q)
    (lo : 170799*n ≤ 1000000*t) :
    ∃ r, num r = t ∧ Sample τ r B ∧
      ∀ i, |(num (gone (E i) r):ℝ)-τ*num (E i)| ≤ 0.000001*n := by
  have large := h.large
  have high := h.kind.2.1
  let F : Fin n ⊕ Z → Fin n → Prop := Sum.elim E (fun z i => B i z)
  obtain ⟨r,nr,tr⟩ := controlledSplit F (Fintype.card_fin _)
    (by rw [Fintype.card_sum,Fintype.card_fin];omega)
    (by omega) (by omega) (by omega : 2*t ≤ n)
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have test (i : Fin n ⊕ Z) :
      |(num (gone (F i) r):ℝ)-τ*num (F i)| ≤ 0.000001*n := by
    have ratio : (num (F i):ℝ)*t/n = τ * num (F i) :=
      (div_eq_iff np.ne').mpr (by rw [←h.tn];ring)
    rw [←ratio]
    exact (tr i).trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (show t ≤ n by omega)) (by norm_num))
  exact ⟨r,nr,fun z => test (.inr z),fun i => test (.inl i)⟩

theorem Census.start (h : Census n q t d u a τ) (B C : Fin n → Z → Prop)
    (nz : Fintype.card Z = n+q) (lo : 170799*n ≤ 1000000*t)
    (placed : Placed B C (early e (3*n/100)) T)
    (hx : Side u a τ n w) (hy : Side u a τ n v) :
    ∃ r s, num r = t ∧ num s = t ∧ Sample τ r B ∧ Sample τ s C ∧
      Carries u a τ e (3*n/100) B C w v r s := by
  obtain ⟨r,nr,sr,hr⟩ := h.sample B (fun j i => used T i j) nz lo
  obtain ⟨s,ns,ss,hs⟩ := h.sample C (used T) nz lo
  have start : ((3*n/100:ℕ):ℝ) ≤ 0.03*n := by
    have eq : 100*((3*n/100:ℕ):ℝ) ≤ 3*n := by
      exact_mod_cast (show 100*(3*n/100) ≤ 3*n by omega)
    linarith
  have near : 0.03*(n:ℝ) ≤ ((3*n/100:ℕ):ℝ)+1 := by
    have eq : 3*(n:ℝ) ≤ 100*(((3*n/100:ℕ):ℝ)+1) := by
      exact_mod_cast (show 3*n ≤ 100*((3*n/100)+1) by omega)
    linarith
  obtain ⟨boundX,boundY⟩ := limits placed (by omega)
  exact ⟨r,s,nr,ns,sr,ss,T,_,_,placed,hx.start r s _ start near boundX hs,
    hy.start s r _ start near boundY hr⟩

theorem Census.finish (h : Census n q t d u a τ) (hx : Side u a τ n w)
    (hy : Side u a τ n v) (nr : num r = t) (ns : num s = t)
    (sr : Sample τ r B) (ss : Sample τ s C)
    (lx : ∀ i, (num (fun l => B i l ∧ early e (q+t) l):ℝ) = w i*n)
    (ly : ∀ j, (num (fun l => C j l ∧ early e (q+t) l):ℝ) = v j*n)
    (run : Carries u a τ e (q+t) B C w v r s) :
    ∃ V, Placed B C (early e (q+t)) V ∧
      GoodSplit n t (residual B C (early e (q+t)) V) (fun l => ¬early e (q+t) l) r s := by
  obtain ⟨V,x,y,placed,zx,zy⟩ := run
  have high := h.kind.2.1
  have large := h.large
  have tn : t ≤ n := by omega
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have deleted (m : ℕ) (le : (m:ℝ) ≤ (0.03*τ+0.000001)*n) : 1000*m ≤ 231*t := by
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    linarith only [le,h.tn,mul_le_mul_of_nonneg_right h.ratio.params.1 np.le,np]
  have remain (A R : Fin n → Prop) (size : num R = t)
      (le : (num (kept (fun j => ¬A j) R):ℝ) ≤ 0.231*(1-τ)*n) :
      769*(n-t) ≤ 1000*num (fun j => A j ∧ ¬R j) := by
    have eq := num_split (fun j => ¬ R j) A
    rw [num_ext (q:=kept (fun j => ¬A j) R) (fun j => and_comm),
      num_ext (q:=fun j => A j ∧ ¬R j) (fun j => and_comm)] at eq
    have co := num_not R
    rw [Fintype.card_fin] at co
    have a₁ : 1000*num (kept (fun j => ¬A j) R)+231*t ≤ 231*n := by
      apply (Nat.cast_le (α:=ℝ)).mp
      push_cast
      linarith only [le,h.tn]
    omega
  refine ⟨V,placed,nr,ns,fun i hi => deleted _ (zx.deleted i hi),fun j hj => deleted _ (zy.deleted j hj),?_,?_,?_,?_⟩
  · intro i hi
    apply remain (vacancy V i) s ns
    exact zx.finish hx (by omega) (fun i => by rw [rowCounts placed,lx]) i hi
  · intro j hj
    apply remain (fun i => vacancy V i j) r nr
    exact zy.finish hy (by omega) (fun j => by rw [colCounts placed,ly]) j hj
  · intro l hl
    have eq : (num (fun i => B i l):ℝ)*t/n = τ * num (fun i => B i l) :=
      (div_eq_iff np.ne').mpr (by rw [←h.tn];ring)
    simp [residual,hl,eq]; exact sr l
  · intro l hl
    have eq : (num (fun j => C j l):ℝ)*t/n = τ * num (fun j => C j l) :=
      (div_eq_iff np.ne').mpr (by rw [←h.tn];ring)
    simp [residual,hl,eq]; exact ss l
end
end RotaSmallExcess.Crossing

