module
public import RotaSmallExcess.Profile
public import RotaSmallExcess.DeletedPacking

@[expose] public section
namespace RotaSmallExcess.OrdinaryBudget
open Finset
open scoped Classical

/-- Deficits are fractions of n. Any choices of the requesting sets
meeting the sampling bounds suffice, including adversarial choices of
which available requests to trim for equal side sizes. -/
def Preselect (n T : ℕ) (D : ℕ → ℝ) : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {U V : Fin (n-T) → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (V i)]
    (u : ∀ i, U i → X) (v : ∀ i, V i → Y) (A : ∀ i, U i → Finset (V i)),
    Fintype.card X = n → Fintype.card Y = n →
    (∀ i, Function.Injective (u i)) → (∀ i, Function.Injective (v i)) →
    (∀ i, Fintype.card (U i) = Fintype.card (V i)) →
    (∀ i : Fin (n-T), (1-D i)*T - 0.000001*n ≤ Fintype.card (U i)) →
    (∀ i x, 1000*Fintype.card (V i) ≤ 1000*(A i x).card + 231*T) →
    (∀ i y, 1000*Fintype.card (U i) ≤
      1000*(univ.filter fun x => y ∈ A i x).card + 231*T) →
    ∃ P : Fin (n-T) → Finset (X × Y),
      (∀ i, ∀ a ∈ P i, ∃ x y, y ∈ A i x ∧ (u i x,v i y) = a) ∧
      (∀ i : Fin (n-T), 0.7692*((n:ℝ)-T)+0.00003*n ≤ (1-D i)*(n-2*(T:ℝ)) + (P i).card) ∧
      (∀ i, Set.InjOn Prod.fst (↑(P i) : Set (X × Y))) ∧
      (∀ i, Set.InjOn Prod.snd (↑(P i) : Set (X × Y))) ∧
      ∀ i l a, a ∈ P i → a ∈ P l → i = l

private theorem ready :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (T : ℕ) (h : ℝ) (D : ℕ → ℝ),
    0 < h → (n:ℝ)*h = 1 → 0.170799 ≤ T*h → T*h ≤ 0.2002 →
    (∀ i, D i ≤ 0.2306) →
    h * (∑ i ∈ range (n-T), target (T*h) (D i)) < 0.38*(T*h)^2 →
    Preselect n T D := by
  obtain ⟨N,pack⟩ := Packing.realPacking
  refine ⟨N,?_⟩
  intro n large T h D hp unit lo hi cap budget X Y _ _ _ _ U V _ _ _ _ u v A nx ny ui vi same
    count left right
  have low : 0.170799*(n:ℝ) ≤ T := by
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc,unit,mul_one]
    exact lo
  have high : (T:ℝ) ≤ 0.2002*n := by
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc,unit,mul_one]
    exact hi
  have np : 0 < (n:ℝ) := pos_of_mul_pos_left (by rw [unit];norm_num) hp.le
  have tn : T < n := by exact_mod_cast (show (T:ℝ) < n by linarith)
  have : Nonempty (Fin (n-T)) := ⟨⟨0,by omega⟩⟩
  let s (i : Fin (n-T)) := n * target (T*h) (D i)
  have minsize (i) : 769*T ≤ 1000*Fintype.card (U i) := by
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    nlinarith only [low,np,count i,mul_le_mul_of_nonneg_right (cap i) (Nat.cast_nonneg T)]
  have pos i : 0 ≤ s i := mul_nonneg np.le (add_nonneg (le_max_left _ _) (by norm_num))
  have quotas (i) : s i + 0.0001*n ≤ Fintype.card (U i) := by
    unfold s target
    rw [mul_add,mul_max_of_nonneg _ _ np.le]
    have e : (n:ℝ)*(0.7692*(1-T*h)-(1-D i)*(1-2*(T*h))) =
        0.7692*(n-T)-(1-D i)*(n-2*(T:ℝ)) := by
      nlinarith only [congrArg (fun z => (T:ℝ)*z) unit,congrArg (fun z => D i*T*z) unit]
    rw [e,mul_zero,add_assoc]
    apply le_sub_iff_add_le.mp
    apply max_le
    · have sz : 769*(T:ℝ) ≤ 1000*Fintype.card (U i) := by exact_mod_cast minsize i
      linarith
    nlinarith only [high,np,count i,mul_le_mul_of_nonneg_right (cap i)
      (show 0 ≤ (n:ℝ)-T by linarith)]
  have total : ∑ i, s i ≤ 0.380*(T:ℝ)^2 := by
    unfold s
    rw [← Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun i => target (T*h) (D i))]
    apply le_of_mul_le_mul_left _ (show 0 < h^2 by positivity)
    rw [← mul_assoc,show h^2*(n:ℝ) = h by nlinarith only [congrArg (fun z => h*z) unit]]
    nlinarith only [budget]
  have big : 17*n ≤ 100*T := by
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    linarith
  obtain ⟨P,ok,amount,row,col,cell⟩ := pack n large T big u v A s
    (by rw [Fintype.card_fin];omega) nx ny ui vi same minsize left right pos quotas total
  refine ⟨P,ok,?_,row,col,cell⟩
  intro i
  have le : 0.7692*(1-T*h)-(1-D i)*(1-2*(T*h)) + 0.00005 ≤ target (T*h) (D i) :=
    add_le_add (le_max_right _ _) le_rfl
  have e := (mul_le_mul_of_nonneg_left le np.le).trans (amount i)
  nlinarith only [e,congrArg (fun z => (T:ℝ)*z) unit,congrArg (fun z => D i*T*z) unit]


/-- Every possible sorted deficit profile at six percent either meets
the previously verified ordinary completion test, or has a cutoff at
which *any* sufficiently balanced deleted square admits simultaneous
preselection with positive slack. No placement is assumed in finding
the cutoff. The prescribed deleted square must still be constructed. -/
theorem cutoffPacking :
    ∃ N : ℕ, ∀ n q : ℕ, N ≤ n → 50*q ≤ 3*n →
    ∀ d : ℕ → ℕ, Antitone d → ∑ i ∈ range (n+q), d i = q*n →
    (∃ T : ℕ, 10000*T ≤ 1778*n ∧ 10000*(q+T) ≤ 2308*n ∧
      (0.7692:ℝ)*((n:ℝ)-T)*n ≤ ((n:ℝ)-d (q+T))*(n-2*(T:ℝ))) ∨
    (∃ T : ℕ, T ≤ n ∧ 170799*n ≤ 1000000*T ∧ 10000*T ≤ 2002*n ∧
      10000*d (q+T) ≤ 2306*n ∧
      (10000*(q+T) ≤ 2308*n ∧ 10000*T ≤ 1778*n ∨
        2308*n < 10000*(q+T) ∧ 10000*(q+T) ≤ 2602*n ∧ 53*n < 1000*q ∧
          ∀ i < q+T, 2306*n < 10000*d i) ∧
      Preselect n T (fun i => (d (q+T+i):ℝ)/(n:ℝ))) := by
  obtain ⟨N,pack⟩ := ready
  refine ⟨N+1000000,?_⟩
  intro n q large bound d mono total
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have big : 1000000 ≤ (n:ℝ) := by exact_mod_cast (show 1000000 ≤ n by omega)
  let h := (n:ℝ)⁻¹
  let D i := (d i:ℝ) * h
  have hp : 0 < h := inv_pos.mpr np
  have unit : (n:ℝ)*h = 1 := mul_inv_cancel₀ np.ne'
  have small : h ≤ 0.000001 := by nlinarith only [unit,mul_le_mul_of_nonneg_right big hp.le]
  have dec : Antitone D := fun i j hij =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast mono hij) hp.le
  have sum : ∑ i ∈ range (n+q), D i = (q:ℝ) := by
    unfold D
    rw [← sum_mul,← Nat.cast_sum,total,Nat.cast_mul,mul_assoc,unit,mul_one]
  rcases profile hp unit small bound (fun i => mul_nonneg (Nat.cast_nonneg _) hp.le) dec sum
    with ⟨T,a,b,pass⟩ | ⟨T,tn,lo,hi,cap,kind,budget⟩
  · left
    refine ⟨T,a,b,?_⟩
    unfold h at pass
    field_simp at pass
    nlinarith only [pass]
  right
  have scale {a b : ℕ} (c : ℝ) (le : (a:ℝ)*h ≤ c) (e : c = b / 10000) :
      10000*a ≤ b*n := by
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    rw [e] at le
    nlinarith only [mul_le_mul_of_nonneg_right le np.le,congrArg (fun z => (a:ℝ)*z) unit]
  have scale' {a b : ℕ} (c : ℝ) (lt : c < (a:ℝ)*h) (e : c = b / 10000) :
      b*n < 10000*a := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    push_cast
    rw [e] at lt
    nlinarith only [mul_lt_mul_of_pos_right lt np,congrArg (fun z => (a:ℝ)*z) unit]
  refine ⟨T,tn,?_,scale _ hi (by norm_num),scale _ cap (by norm_num),?_,?_⟩
  · apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right lo np.le,congrArg (fun z => (T:ℝ)*z) unit]
  · rcases kind with ⟨u,t⟩|⟨u,v,a,p⟩
    · exact .inl ⟨scale _ u (by norm_num),scale _ t (by norm_num)⟩
    have b := scale' (b:=530) _ a (by norm_num)
    exact .inr ⟨scale' _ u (by norm_num),scale _ v (by norm_num),by omega,
      fun i hi => scale' _ (p i hi) (by norm_num)⟩
  have res (i) : D (q+T+i) ≤ 0.2306 := (dec (Nat.le_add_right _ _)).trans cap
  simp only [div_eq_mul_inv]
  intro X Y _ _ _ _ U V _ _ _ _ u v A
  exact pack n (by omega) T h (fun i => D (q+T+i)) hp unit lo hi res budget u v A

end RotaSmallExcess.OrdinaryBudget
