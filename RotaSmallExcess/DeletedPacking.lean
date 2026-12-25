module
public import RotaSmallExcess.Factor
public import RotaSmallExcess.Provision
public import RotaSmallExcess.SelectCells

/-! Simultaneous preselection in the deleted square. An integral quota
q i loses at most 10⁻⁵n. The individual slack is 10⁻⁵n and the total
budget is 0.380t², with t denoting the number of deleted rows. -/

@[expose] public section
namespace RotaSmallExcess.Packing
open Finset
open scoped Classical
set_option synthInstance.maxSize 1024

/-- Preselect cells for every residual label at once. Row and column
request sets may vary arbitrarily with the label. Each has equal size
on the two sides, at least .769t, and misses at most .231t neighbours. -/
theorem deletedPacking :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t : ℕ, 17*n ≤ 100*t →
      ∀ {I X Y : Type} [Nonempty I] [Fintype I] [Fintype X] [Fintype Y]
        [DecidableEq X] [DecidableEq Y] [DecidableEq I]
        {U V : I → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (V i)]
        [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (V i)]
        (u : ∀ i, U i → X) (v : ∀ i, V i → Y)
        (A : ∀ i, U i → Finset (V i)) (q : I → ℕ),
      Fintype.card I ≤ 2*n → Fintype.card X = n → Fintype.card Y = n →
      (∀ i, Function.Injective (u i)) → (∀ i, Function.Injective (v i)) →
      (∀ i, Fintype.card (U i) = Fintype.card (V i)) →
      (∀ i, 769*t ≤ 1000*Fintype.card (U i)) →
      (∀ i x, 1000*Fintype.card (V i) ≤ 1000*(A i x).card + 231*t) →
      (∀ i y, 1000*Fintype.card (U i) ≤
        1000*(univ.filter fun x => y ∈ A i x).card + 231*t) →
      (∀ i, q i + n/10^5 ≤ Fintype.card (U i)) → 1000*(∑ i, q i) ≤ 380*t^2 →
      ∃ P : I → Finset (X × Y),
        (∀ i, ∀ a ∈ P i, ∃ x y, y ∈ A i x ∧ (u i x,v i y) = a) ∧
        (∀ i, (q i:ℝ) ≤ (P i).card + 0.00001*(n:ℝ)) ∧
        (∀ i, Set.InjOn Prod.fst (↑(P i) : Set (X × Y))) ∧
        (∀ i, Set.InjOn Prod.snd (↑(P i) : Set (X × Y))) ∧
        ∀ i l a, a ∈ P i → a ∈ P l → i = l := by
  obtain ⟨N,pack⟩ := quotaMatching (δ:=0.00001) (ρ:=0.0000000000001)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨N',thin⟩ := Quota.thin (ρ:=0.001) (δ:=0.00000000001)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨N+N'+10^13,?_⟩
  intro n large t big I X Y _ _ _ _ _ _ _ U V _ _ _ _ u v A q ni nx ny ui vi same high
    left right quota sumq
  have hu (i) : Fintype.card (U i) ≤ n :=
    (Fintype.card_le_of_injective _ (ui i)).trans nx.le
  have hv (i) : Fintype.card (V i) ≤ n := (same i).symm.le.trans (hu i)
  have ample (i) : 769*t ≤ 1000*Fintype.card (V i) := by rw [← same];exact high i
  choose B sub row col using fun i => Quota.regularFactor (A i) (by omega : 0 < t)
    (same i).symm (ample i) (left i) (right i)
  let cell' (i) (x : U i) (y : V i) := (u i x,v i y)
  obtain ⟨R,a,b⟩ := thin n (by omega) B cell' (t/2) ni hu hv
    (fun i _ _ _ h => vi i (Prod.mk.inj h).2)
    (fun i _ _ _ h => ui i (Prod.mk.inj h).1) row col
  choose S F allowed reserved size rowLoad colLoad first second enough unique using
    fun i => provision (u i) (v i) (ui i) (vi i) (B i) R (by omega : 10^13 ≤ n) (hu i)
      big (high i) (quota i) (row i) (col i) (a i) (b i)
  have qt (i) : q i ≤ (univ : Finset X).card := by
    rw [card_univ,nx]
    exact (Nat.le_add_right _ _).trans ((quota i).trans (hu i))
  choose T _ cardT using fun i => exists_subset_card_eq (qt i)
  have : Nonempty (Tag I X Y X) := by
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
    obtain ⟨y⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Y by omega)
    exact ⟨⟨Classical.arbitrary I,(x,y),x⟩⟩
  have : Nonempty (Fin (n/10^12)) := ⟨⟨0,by omega⟩⟩
  have nj : (0.0000000000001:ℝ)*n ≤ Fintype.card (Fin (n/10^12)) := by
    rw [Fintype.card_fin]
    have k : (n:ℝ) ≤ 10000000000000*((n/10^12:ℕ):ℝ) := by
      exact_mod_cast (show n ≤ 10000000000000*(n/10^12) by omega)
    linarith
  have ms : n^2 ≤ 1000*(380*t^2/1000) := by
    have bound : n^2 ≤ 36*t^2 := by
      nlinarith only [Nat.pow_le_pow_left (show n ≤ 6*t by omega) 2]
    have tp : 10 ≤ t^2 := by
      exact le_trans (by decide : 10 ≤ 4^2) (Nat.pow_le_pow_left (by omega) _)
    omega
  obtain ⟨M,matchM,fill⟩ := pack n (by omega) S T F _ ni nx.le ny.le nj ms size
    (by simp_rw [cardT];omega) (by simp_rw [cardT];exact rowLoad)
    (by simp_rw [cardT];exact colLoad) first second (by simp_rw [cardT];exact enough)
    unique (fun i j l z h g => (allowed l z g).1 (reserved i j z h).1)
  obtain ⟨P,valid,eq,proj₁,proj₂,noDup⟩ := project S T F matchM
  refine ⟨P,?_,?_,proj₁,proj₂,noDup⟩
  · intro i z hz
    have h : ∃ x y, y ∈ B i x ∧ (u i x,v i y) = z := by
      rcases valid i z hz with hs|⟨j,hj⟩
      · exact (allowed i z hs).2
      exact (reserved i j z hj).2
    obtain ⟨x,y,h,e⟩ := h
    exact ⟨x,y,sub i x h,e⟩
  intro i
  rw [eq]
  simpa only [cardT] using fill i

/-- Version with the real quotas and slack used in §2.2. Rounding
and matching consume at most 0.00002n of the 0.00005n safety margin. -/
theorem realPacking :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t : ℕ, 17*n ≤ 100*t →
      ∀ {I X Y : Type} [Nonempty I] [Fintype I] [Fintype X] [Fintype Y]
        [DecidableEq X] [DecidableEq Y] [DecidableEq I]
        {U V : I → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (V i)]
        [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (V i)]
        (u : ∀ i, U i → X) (v : ∀ i, V i → Y)
        (A : ∀ i, U i → Finset (V i)) (q : I → ℝ),
      Fintype.card I ≤ 2*n → Fintype.card X = n → Fintype.card Y = n →
      (∀ i, Function.Injective (u i)) → (∀ i, Function.Injective (v i)) →
      (∀ i, Fintype.card (U i) = Fintype.card (V i)) →
      (∀ i, 769*t ≤ 1000*Fintype.card (U i)) →
      (∀ i x, 1000*Fintype.card (V i) ≤ 1000*(A i x).card + 231*t) →
      (∀ i y, 1000*Fintype.card (U i) ≤
        1000*(univ.filter fun x => y ∈ A i x).card + 231*t) →
      (∀ i, 0 ≤ q i) → (∀ i, q i + 0.0001*n ≤ Fintype.card (U i)) →
      ∑ i, q i ≤ 0.380*(t:ℝ)^2 →
      ∃ P : I → Finset (X × Y),
        (∀ i, ∀ a ∈ P i, ∃ x y, y ∈ A i x ∧ (u i x,v i y) = a) ∧
        (∀ i, q i ≤ (P i).card + 0.00002*(n:ℝ)) ∧
        (∀ i, Set.InjOn Prod.fst (↑(P i) : Set (X × Y))) ∧
        (∀ i, Set.InjOn Prod.snd (↑(P i) : Set (X × Y))) ∧
        ∀ i l a, a ∈ P i → a ∈ P l → i = l := by
  obtain ⟨N,pack⟩ := deletedPacking
  refine ⟨N+100000,?_⟩
  intro n large t big I X Y _ _ _ _ _ _ _ U V _ _ _ _ u v A q ni nx ny ui vi same high
    left right pos quota sumq
  let targets i := ⌊q i⌋₊
  have le (i) : (targets i:ℝ) ≤ q i := Nat.floor_le (pos i)
  have qh (i) : targets i + n/10^5 ≤ Fintype.card (U i) := by
    have d : 100000*((n/10^5:ℕ):ℝ) ≤ n := by
      exact_mod_cast (show 100000*(n/10^5) ≤ n by omega)
    have := Nat.cast_nonneg (α:=ℝ) n
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_add]
    linarith [le i,quota i]
  have qt : 1000*(∑ i, targets i) ≤ 380*t^2 := by
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    linarith [sum_le_sum (s:=univ) (fun i _ => le i)]
  obtain ⟨P,ok,fill,row,col,cell⟩ := pack n (by omega) t big u v A targets ni nx ny ui vi
    same high left right qh qt
  refine ⟨P,ok,?_,row,col,cell⟩
  intro i
  have h : q i < (targets i:ℝ)+1 := Nat.lt_floor_add_one _
  have hn : 100000 ≤ (n:ℝ) := by exact_mod_cast (show 100000 ≤ n by omega)
  linarith [fill i]

end RotaSmallExcess.Packing
