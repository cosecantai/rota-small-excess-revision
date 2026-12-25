module
public import RotaSmallExcess.Main
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Finset.Sum
public import Mathlib.Basic.Real.Basic

@[expose] public section
namespace RotaSmallExcess.Quota
open Finset
open scoped Classical

variable {X Y : Type} [Fintype X] [DecidableEq Y]

private theorem oneOption (A : X → Finset Y) {d : ℕ} {L D : ℝ}
    (dp : 0 < D) (le : L ≤ D) (gap : (Fintype.card X:ℝ)*(D-L) ≤ d*D)
    (left : ∀ x, L ≤ (A x).card)
    (right : ∀ y, ((univ.filter fun x => y ∈ A x).card:ℝ) ≤ D) :
    ∃ f : X → Y ⊕ Fin d, Function.Injective f ∧ ∀ x y, f x = Sum.inl y → y ∈ A x := by
  let T (x : X) := (A x).disjSum (univ : Finset (Fin d))
  have hall : ∀ s : Finset X, s.card ≤ (s.biUnion T).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl|⟨w,hw⟩
    · simp
    let U := s.biUnion A
    have rel : (s.card:ℝ)*L ≤ (U.card:ℝ)*D := by
      rw [← nsmul_eq_mul,← nsmul_eq_mul]
      apply card_nsmul_le_card_nsmul (fun x y => y ∈ A x)
      · intro x hx
        apply (left x).trans
        exact Nat.cast_le.mpr (card_le_card fun y hy => mem_filter.mpr
          ⟨mem_biUnion.mpr ⟨x,hx,hy⟩,hy⟩)
      · intro y _
        apply le_trans _ (right y)
        exact Nat.cast_le.mpr (card_le_card fun x hx => mem_filter.mpr
          ⟨mem_univ _,(mem_filter.mp hx).2⟩)
    have sub : U.disjSum (univ : Finset (Fin d)) ⊆ s.biUnion T := by
      intro z hz
      rcases z with y|i
      · obtain ⟨x,hx,h⟩ := mem_biUnion.mp (inl_mem_disjSum.mp hz)
        exact mem_biUnion.mpr ⟨x,hx,inl_mem_disjSum.mpr h⟩
      · exact mem_biUnion.mpr ⟨w,hw,inr_mem_disjSum.mpr (mem_univ _)⟩
    apply le_trans _ (card_le_card sub)
    rw [card_disjSum,card_univ,Fintype.card_fin]
    have ub : (s.card:ℝ) ≤ Fintype.card X := by exact_mod_cast card_le_univ s
    have bound : (s.card:ℝ) ≤ U.card + (d:ℝ) := by
      apply le_of_mul_le_mul_right _ dp
      nlinarith only [rel,gap,mul_le_mul_of_nonneg_right ub (sub_nonneg.mpr le)]
    exact_mod_cast bound
  obtain ⟨f,inj,good⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  exact ⟨f,inj,fun x y eq => inl_mem_disjSum.mp (show Sum.inl y ∈ T x by rw [← eq];exact good x)⟩

/-- Repeated Hall matchings on a nearly regular reserve graph. There are
d dummy columns in each option. Every option thus uses at least |X|-d
actual cells and no two options use the same cell. -/
theorem reserveOptions (A : X → Finset Y) {d k : ℕ} {L D : ℝ}
    (dp : 0 < D) (le : L ≤ D) (gap : (Fintype.card X:ℝ)*(D-L) ≤ d*D)
    (left : ∀ x, L + (k:ℝ) ≤ (A x).card)
    (right : ∀ y, ((univ.filter fun x => y ∈ A x).card:ℝ) ≤ D) :
    ∃ f : Fin k → X → Y ⊕ Fin d, (∀ j, Function.Injective (f j)) ∧
      (∀ j x y, f j x = Sum.inl y → y ∈ A x) ∧
      ∀ j l x y, f j x = Sum.inl y → f l x = Sum.inl y → j = l := by
  induction k generalizing A with
  | zero => exact ⟨Fin.elim0,fun j => Fin.elim0 j,fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩
  | succ k ih =>
    obtain ⟨g,gi,ge⟩ := oneOption A dp le gap (fun x => by
      have := left x
      linarith [Nat.cast_nonneg (α:=ℝ) (k+1)]) right
    let B x := (A x).filter fun y => g x ≠ Sum.inl y
    have lb x : L + (k:ℝ) ≤ (B x).card := by
      have sub : (A x).card ≤ (B x).card + 1 := by
        have h := card_filter_add_card_filter_not (s := A x) (fun y => g x = Sum.inl y)
        have c : ((A x).filter fun y => g x = Sum.inl y).card ≤ 1 := by
          apply card_le_one.mpr
          intro y hy z hz
          exact Sum.inl.inj ((mem_filter.mp hy).2.symm.trans (mem_filter.mp hz).2)
        exact h.ge.trans ((Nat.add_le_add_right c _).trans_eq (add_comm _ _))
      have subR : ((A x).card:ℝ) ≤ (B x).card + 1 := by exact_mod_cast sub
      have := left x
      rw [Nat.cast_add,Nat.cast_one] at this
      linarith
    have ub y : ((univ.filter fun x => y ∈ B x).card:ℝ) ≤ D := by
      apply le_trans _ (right y)
      exact Nat.cast_le.mpr (card_le_card fun x hx => mem_filter.mpr
        ⟨mem_univ _,(mem_filter.mp (mem_filter.mp hx).2).1⟩)
    obtain ⟨f,fi,fe,fu⟩ := ih B lb ub
    refine ⟨Fin.cases g f,?_,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact gi
      | succ j => exact fi j
    · intro j
      cases j using Fin.cases with
      | zero => exact ge
      | succ j => exact fun x y h => (mem_filter.mp (fe j x y h)).1
    · intro j l x y h e
      cases j using Fin.cases <;> cases l using Fin.cases
      · rfl
      · exact False.elim ((mem_filter.mp (fe _ x y e)).2 h)
      · exact False.elim ((mem_filter.mp (fe _ x y h)).2 e)
      · exact congrArg Fin.succ (fu _ _ x y h e)

end RotaSmallExcess.Quota
