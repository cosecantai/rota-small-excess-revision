module
public import RotaSmallExcess.Ordinary
public import BKLOT.Vendor.PartitionSampling

@[expose] public section
namespace RotaSmallExcess
open Finset
open scoped Classical

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {n t : ℕ}

/-- A prescribed number of deletions, meeting every request or vacancy
set in at most its expected share plus a small additive error. -/
theorem deletionSample {I : Type} [Fintype I] (F : I → X → Prop)
    (size : Fintype.card X = n) (count : Fintype.card I ≤ 3*n)
    (large : 10^32 ≤ n) (half : 2*t ≤ n) :
    ∃ r : X → Prop, num r = t ∧ ∀ i,
      (num (fun x => F i x ∧ r x):ℝ)*n ≤ (num (F i):ℝ)*t + (n:ℝ)^2/20000 := by
  have hn : (10:ℝ)^32 ≤ n := by exact_mod_cast large
  let D (i : I) := univ.filter (F i)
  have sample : ∃ S : Finset X, S.card = t ∧ ∀ i,
      ((D i ∩ S).card:ℝ)*n ≤ ((D i).card:ℝ)*t + (n:ℝ)^2/20000 := by
    by_cases small : (t:ℝ) ≤ n/20000
    · obtain ⟨S,_,hs⟩ := exists_subset_card_eq (s := (univ : Finset X))
        (show t ≤ _ by rw [card_univ,size];omega)
      refine ⟨S,hs,fun i => ?_⟩
      have bound : ((D i ∩ S).card:ℝ) ≤ t := by
        exact_mod_cast (card_le_card (inter_subset_right (s₁:=D i) (s₂:=S))).trans_eq hs
      nlinarith [mul_le_mul_of_nonneg_right (bound.trans small) (Nat.cast_nonneg (α:=ℝ) n),
        show 0 ≤ ((D i).card:ℝ)*t by positivity]
    have ht : 0 < (t:ℝ) := by linarith
    have hI : ((univ : Finset I).card:ℝ) < (((1:ℝ)/20000)^2 * t / 32)^2 := by
      rw [card_univ]
      have hc : (Fintype.card I:ℝ) ≤ 3*n := by exact_mod_cast count
      have h₁ : (n:ℝ)^2 ≤ (20000*(t:ℝ))^2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      nlinarith [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) n)]
    obtain ⟨S,hS,ok⟩ := BKLO.exists_balanced_sample D (fun i _ => subset_univ _)
      (by norm_num : 0 < (1:ℝ)/20000) (by norm_num) (by exact_mod_cast ht : 0 < t)
      (by simpa [size] using half) hI
    refine ⟨S,(mem_powersetCard.mp hS).2,fun i => ?_⟩
    have h := mul_le_mul_of_nonneg_right (ok i (mem_univ _)) (Nat.cast_nonneg (α:=ℝ) n)
    rw [card_univ,size,add_mul,div_mul_cancel₀ _ (by linarith : (n:ℝ) ≠ 0)] at h
    have le : (t:ℝ) ≤ n := by exact_mod_cast (show t ≤ n by omega)
    nlinarith [mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α:=ℝ) n)]
  obtain ⟨S,hS,ok⟩ := sample
  have cnt (P : X → Prop) [DecidablePred P] : num P = (univ.filter P).card := by
    rw [num_sum,card_filter]
    apply sum_congr rfl
    intro x _
    by_cases h : P x <;> simp [h]
  refine ⟨fun x => x ∈ S,by rw [cnt]; simpa using hS,fun i => ?_⟩
  have eq : num (fun x => F i x ∧ x ∈ S) = (D i ∩ S).card := by
    rw [cnt]
    unfold D
    congr 1
    ext
    simp
  rw [eq,cnt]
  exact ok i

private theorem vacantEstimate {m r D : ℕ}
    (hn : 0 < n) (size : 10000*t ≤ 1778*n)
    (freq : 7692*n ≤ 10000*m)
    (del : (r:ℝ)*n ≤ (m:ℝ)*t + (n:ℝ)^2/20000)
    (target : D = ⌈(0.769:ℝ)*((n:ℝ)-t)⌉₊) : D+r ≤ m := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h : 10000*(t:ℝ) ≤ 1778*n := by exact_mod_cast size
  have k : 7692*(n:ℝ) ≤ 10000*m := by exact_mod_cast freq
  have rm : r ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ hn
    have p : (r:ℝ)*n ≤ (m:ℝ)*n := by
      nlinarith [mul_le_mul_of_nonneg_right k (show 0 ≤ (n:ℝ)-t by linarith),
        mul_le_mul_of_nonneg_right h hn'.le]
    exact_mod_cast p
  rw [add_comm,← Nat.le_sub_iff_add_le' rm,target,Nat.ceil_le,Nat.cast_sub rm]
  apply le_of_mul_le_mul_right _ hn'
  nlinarith [mul_le_mul_of_nonneg_right k (show 0 ≤ (n:ℝ)-t by linarith),
    mul_le_mul_of_nonneg_right h hn'.le]

private theorem labelEstimate {m r s D : ℕ}
    (hn : 0 < n) (size : 10000*t ≤ 1778*n)
    (freq : (0.7692:ℝ)*((n:ℝ)-t)*n ≤ (m:ℝ)*(n-2*(t:ℝ)))
    (del : (r:ℝ)*n ≤ (m:ℝ)*t + (n:ℝ)^2/20000)
    (del' : (s:ℝ)*n ≤ (m:ℝ)*t + (n:ℝ)^2/20000)
    (target : D = ⌈(0.769:ℝ)*((n:ℝ)-t)⌉₊) : D+(r+s) ≤ m := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h : 10000*(t:ℝ) ≤ 1778*n := by exact_mod_cast size
  have rm : r+s ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ hn
    have p : ((r:ℝ)+s)*n ≤ (m:ℝ)*n := by nlinarith [mul_le_mul_of_nonneg_right h hn'.le]
    exact_mod_cast p
  rw [← Nat.le_sub_iff_add_le rm,target,Nat.ceil_le,Nat.cast_sub rm,Nat.cast_add]
  apply le_of_mul_le_mul_right _ hn'
  nlinarith [mul_le_mul_of_nonneg_right h hn'.le]

/-- Section 3, without preselection. Choose both deleted sets so that
all surviving vacancies and frequencies meet the directed criterion. -/
theorem sampledReduction {N₀ u v : ℕ} {c : Z → Prop} {G : Graph X Y Z}
    (external : AtDensity 0.231 N₀) (nx : Fintype.card X = n)
    (ny : Fintype.card Y = n) (nz : Fintype.card Z ≤ 2*n) (nc : num c = n-t)
    (large : 10^32 ≤ n) (enough : 2*N₀ ≤ n) (size : 10000*t ≤ 1778*n)
    (vac : 7692*n ≤ 10000*u)
    (freq : (0.7692:ℝ)*((n:ℝ)-t)*n ≤ (v:ℝ)*(n-2*(t:ℝ)))
    (h : Balanced G (fun _ => True) (fun _ => True) c u u v) :
    Decomposes G := by
  let D := ⌈(0.769:ℝ)*((n:ℝ)-t)⌉₊
  have hn : 0 < n := by omega
  have ht : 2*t ≤ n := by omega
  let FX : Y ⊕ Z → X → Prop := Sum.elim (fun j i => G.xy i j) (fun l i => G.xz i l)
  let FY : X ⊕ Z → Y → Prop := Sum.elim G.xy (fun l j => G.yz j l)
  obtain ⟨r,nr,rbound⟩ := deletionSample FX nx (by rw [Fintype.card_sum];omega) large ht
  obtain ⟨s,ns,sbound⟩ := deletionSample FY ny (by rw [Fintype.card_sum];omega) large ht
  have x (i : X) : D ≤ num (fun j => G.xy i j ∧ ¬s j) := by
    have fr := vac.trans (Nat.mul_le_mul_left _ (h.x.low i trivial))
    have d := vacantEstimate hn size fr (sbound (.inl i)) (show D = _ from rfl)
    have eq := num_split (G.xy i) s
    simp only [FY,Sum.elim_inl] at d
    omega
  have y (j : Y) : D ≤ num (fun i => G.xy i j ∧ ¬r i) := by
    have fr := vac.trans (Nat.mul_le_mul_left _ (h.y.low j trivial))
    have d := vacantEstimate hn size fr (rbound (.inl j)) (show D = _ from rfl)
    have eq := num_split (fun i => G.xy i j) r
    simp only [FX,Sum.elim_inl] at d
    omega
  have z (l : Z) (hl : c l) :
      D + num (fun j => G.yz j l ∧ s j) ≤ num (fun i => G.xz i l ∧ ¬r i) := by
    have t' : 2*(t:ℝ) ≤ n := by exact_mod_cast ht
    have fr := freq.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le (α:=ℝ) |>.mpr (h.z.low l hl)) (sub_nonneg.mpr t'))
    have a := rbound (.inr l)
    have b := sbound (.inr l)
    simp only [FX,FY,Sum.elim_inr] at a b
    rw [← h.z.eq] at b
    have d := labelEstimate hn size fr a b (show D = _ from rfl)
    have eq := num_split (fun i => G.xz i l) r
    omega
  have U : 769*(n-t) ≤ 1000*D := by
    have b : 0.769*((n:ℝ)-t) ≤ D := Nat.le_ceil _
    have e : (769:ℝ)*(n-t:ℕ) ≤ 1000*D := by rw [Nat.cast_sub (by omega : t ≤ n)]; linarith
    exact_mod_cast e
  have gal : Balanced G (fun _ => True) (fun _ => True) c u D D :=
    ⟨h.x,⟨h.y.eq,fun j _ => (y j).trans (num_mono fun _ hi => hi.1),h.y.off⟩,
      ⟨h.z.eq,fun l hl => ((Nat.le_add_right _ _).trans (z l hl)).trans
        (num_mono fun _ hi => hi.1),h.z.off⟩⟩
  refine directedReduction (N₀ := N₀) (P := fun N W => (1-(0.231:ℝ)) * N ≤ (W:ℝ)) external nx ny nc r s nr ns (by omega) (by omega) (by omega) ?_
    (by omega) gal x y z
  have ub : (769:ℝ)*(n-t:ℕ) ≤ 1000*D := by exact_mod_cast U
  linarith

variable {B : X → Z → Prop} {C : Y → Z → Prop} {p : Z → Prop} {T : X → Y → Z → Prop}

/-- Ordinary placement extends whenever the (1-2t) frequency test holds. -/
theorem Placed.sampleComplete {N₀ k q d : ℕ} (external : AtDensity 0.231 N₀)
    (nx : Fintype.card X = n) (ny : Fintype.card Y = n) (nz : Fintype.card Z = n+q)
    (rows : ∀ i, num (B i) = n) (cols : ∀ j, num (C j) = n)
    (freq : ∀ l, num (fun i => B i l) = num (fun j => C j l))
    (h : Placed B C p T) (np : num p = k)
    (high : ∀ l, ¬p l → n ≤ num (fun i => B i l) + d)
    (large : 10^32 ≤ n) (enough : 2*N₀ ≤ n)
    (size : 10000*t ≤ 1778*n) (count : k = q+t) (vac : 10000*k ≤ 2308*n)
    (test : (0.7692:ℝ)*((n:ℝ)-t)*n ≤ ((n:ℝ)-d)*(n-2*(t:ℝ))) :
    ∃ U, Placed B C (fun _ => True) U ∧ ∀ i j z, T i j z → U i j z := by
  have dn : d ≤ n := by
    have le : 10000*(t:ℝ) ≤ 1778*n := by exact_mod_cast size
    have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have pos : 0 < (n:ℝ)-2*t := by linarith
    have bound : 0 < (0.7692:ℝ)*((n:ℝ)-t)*n := by
      have : 0 < (n:ℝ)-t := by linarith
      positivity
    have hpos := pos_of_mul_pos_left (bound.trans_le test) pos.le
    exact_mod_cast (show (d:ℝ) ≤ n by linarith)
  have hG : Balanced (residual B C p T) (fun _ => True) (fun _ => True)
      (fun l => ¬p l) (n-k) (n-k) (n-d) :=
    h.balanced nx ny rows cols freq np high (by omega) (by omega)
  have nc : num (fun l => ¬p l) = n-t := by have := num_not p; omega
  obtain ⟨U,hU⟩ := sampledReduction external nx ny (by omega) nc large enough size
    (by omega) (by rw [Nat.cast_sub dn]; exact test) hG
  have h' : Placed B C (fun l => ¬p l) U :=
    ⟨fun i j => (hU.xy i j).trans_le (bit_le _), hU.xz,hU.yz⟩
  have hf (i : X) (j : Y) (l : Z) (he : U i j l) : vacancy T i j := by
    by_contra hne
    have hm := num_pos.mpr (show ∃ z, U i j z from ⟨l,he⟩)
    rw [hU.xy] at hm
    simp [residual,hne] at hm
  have merged := h.merge h' (by simp) hf
  rw [show (fun l => p l ∨ ¬p l) = (fun _ => True) by ext l; exact iff_true_intro (em _)] at merged
  exact ⟨_,merged,fun _ _ _ he => Or.inl he⟩

end RotaSmallExcess
