module
public import RotaSmallExcess.Plan
public import BKLOT.Vendor.PartitionSampling
public import Mathlib.Data.Fintype.Sum

@[expose] public section
namespace RotaSmallExcess
open Finset
open scoped Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {n t : ℕ}

/-- A prescribed deletion count with two-sided control on all tests.
The constant is chosen below the slack in the preselection budget. -/
theorem controlledSplit {I : Type} [Fintype I] (F : I → X → Prop)
    (nx : Fintype.card X = n) (ni : Fintype.card I ≤ 3*n)
    (large : 10^32 ≤ n) (lo : 17*n ≤ 100*t) (hi : 2*t ≤ n) :
    ∃ r : X → Prop, num r = t ∧ ∀ i,
      |(num (fun x => F i x ∧ r x):ℝ) - (num (F i):ℝ)*t/n| ≤ 0.000001*t := by
  let D (i : I) := univ.filter (F i)
  have count : 2*((univ : Finset I).card:ℝ) < ((0.000001^2 * (t:ℝ) / 32)^2) := by
    rw [card_univ]
    have size : (Fintype.card I:ℝ) ≤ 3*n := by exact_mod_cast ni
    have big : (10:ℝ)^32 ≤ n := by exact_mod_cast large
    have h : 17*(n:ℝ) ≤ 100*t := by exact_mod_cast lo
    nlinarith only [size,pow_le_pow_left₀ (by positivity) h 2,big,
      mul_le_mul_of_nonneg_right big (Nat.cast_nonneg n)]
  obtain ⟨S,hS,ok⟩ := BKLO.exists_balanced_sample_two_sided D (fun _ _ => subset_univ _)
    (by norm_num : (0:ℝ) < 0.000001) (by norm_num) (by omega : 0 < t)
    (by simpa [nx] using hi) count
  refine ⟨fun x => x ∈ S,by simp [num,(mem_powersetCard.mp hS).2],?_⟩
  intro i
  have eq : num (fun x => F i x ∧ x ∈ S) = (D i ∩ S).card := by
    unfold num D
    congr 1
    ext x; simp
  have h := ok i (mem_univ _)
  rw [card_univ,nx] at h
  rw [eq]
  change |((D i ∩ S).card:ℝ) - ((D i).card:ℝ)*t/n| ≤ _
  exact abs_le.mpr (by constructor <;> linarith)

private theorem vacancyShare (a r : X → Prop)
    (nr : num r = t)
    (large : 10^32 ≤ n) (hi : 2*t ≤ n)
    (good : 7692*n ≤ 10000*num a)
    (test : |(num (fun x => a x ∧ r x):ℝ) - (num a:ℝ)*t/n| ≤ 0.000001*t) :
    1000*num (fun x => ¬a x ∧ r x) ≤ 231*t ∧
    769*(n-t) ≤ 1000*num (fun x => a x ∧ ¬r x) := by
  have s := num_split a r
  have b := num_split r a
  rw [nr,num_ext (p:=fun x => r x ∧ ¬a x) (q:=fun x => ¬a x ∧ r x) (fun _ => and_comm),
    num_ext (p:=fun x => r x ∧ a x) (q:=fun x => a x ∧ r x) (fun _ => and_comm)] at b
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have enough : 7692*(n:ℝ) ≤ 10000*num a := by exact_mod_cast good
  have cut : 2*(t:ℝ) ≤ n := by exact_mod_cast hi
  have two := abs_le.mp test
  have a₁ : 769*t ≤ 1000*num (fun x => a x ∧ r x) := by
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    apply le_of_mul_le_mul_right _ pos
    have le := mul_le_mul_of_nonneg_right two.1 pos.le
    rw [sub_mul,div_mul_cancel₀ _ pos.ne'] at le
    nlinarith only [le,mul_le_mul_of_nonneg_right enough (Nat.cast_nonneg t),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) pos.le]
  have a₂ : 769*n + 1000*num (fun x => a x ∧ r x) ≤ 1000*num a + 769*t := by
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    apply le_of_mul_le_mul_right _ pos
    have le := mul_le_mul_of_nonneg_right two.2 pos.le
    rw [sub_mul,div_mul_cancel₀ _ pos.ne'] at le
    nlinarith only [le,mul_le_mul_of_nonneg_right enough (show 0 ≤ (n:ℝ)-t by linarith),
      mul_le_mul_of_nonneg_right cut pos.le,sq_nonneg (n:ℝ)]
  omega

theorem ordinarySplit (G : Graph X Y Z) (c : Z → Prop)
    (nx : Fintype.card X = n) (ny : Fintype.card Y = n) (nz : Fintype.card Z ≤ 2*n)
    (large : 10^32 ≤ n) (lo : 17*n ≤ 100*t) (hi : 2*t ≤ n)
    (rows : ∀ i, 7692*n ≤ 10000*num (G.xy i))
    (cols : ∀ j, 7692*n ≤ 10000*num (fun i => G.xy i j)) :
    ∃ r s, GoodSplit n t G c r s := by
  obtain ⟨r,nr,dx⟩ := controlledSplit (I:=Y ⊕ Z)
    (Sum.elim (fun j i => G.xy i j) (fun l i => G.xz i l)) nx
    (by rw [Fintype.card_sum];omega) large lo hi
  obtain ⟨s,ns,dy⟩ := controlledSplit (I:=X ⊕ Z)
    (Sum.elim G.xy (fun l j => G.yz j l)) ny
    (by rw [Fintype.card_sum];omega) large lo hi
  have xx (i) := vacancyShare (G.xy i) s ns large hi (rows i) (dy (.inl i))
  have yy (j) := vacancyShare (fun i => G.xy i j) r nr large hi (cols j) (dx (.inl j))
  have le : 0.000001*(t:ℝ) ≤ 0.000001*n :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast (show t ≤ n by omega)) (by norm_num)
  exact ⟨r,s,nr,ns,fun i _ => (xx i).1,fun j _ => (yy j).1,
    fun i _ => (xx i).2,fun j _ => (yy j).2,
    fun l _ => (dx (.inr l)).trans le,fun l _ => (dy (.inr l)).trans le⟩

end RotaSmallExcess
