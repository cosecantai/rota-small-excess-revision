module
public import RotaSmallExcess.FinishSplit
public import RotaSmallExcess.OrdinarySplit
public import RotaSmallExcess.Sampling

@[expose] public section
namespace RotaSmallExcess
open Finset
open scoped Classical

variable {n q t N₀ : ℕ} {Z : Type} [Fintype Z]

/-- Place just the first q+t labels and produce a suitable split.
All quota matching and completion are downstream of this property. -/
def SplitPlacement (M : Matroid Z) (B : Fin n → Z → Prop)
    (e : Z ≃ Fin (n+q)) (t : ℕ) : Prop :=
  ∃ (C : Fin n → Z → Prop) (T : Fin n → Fin n → Z → Prop) (r s : Fin n → Prop),
    (∀ j, M.IsBase {l | C j l}) ∧
    (∀ l, num (fun i => B i l) = num (fun j => C j l)) ∧
    Placed B C (early e (q+t)) T ∧
    GoodSplit n t (residual B C (early e (q+t)) T) (fun z => ¬early e (q+t) z) r s

/-- The crossing construction is only needed on these input profiles. -/
def CrossingsAt (n q : ℕ) : Prop :=
  ∀ {Z : Type} [Fintype Z] (M : Matroid Z) (B : Fin n → Z → Prop),
    (∀ i, M.IsBase {l | B i l}) → (∀ i, num (B i) = n) →
    (∀ l, ∃ i, B i l) → Fintype.card Z = n+q →
    ∀ (e : Z ≃ Fin (n+q)) (d : ℕ → ℕ), Antitone d →
    ∑ i ∈ range (n+q), d i = q*n →
    (∀ l, d (e l).val + num (fun i => B i l) = n) →
    ∀ t : ℕ, 170799*n ≤ 1000000*t → 10000*t ≤ 2002*n →
    10000*d (q+t) ≤ 2306*n → CrossingCase n q t d → SplitPlacement M B e t

private theorem ordinaryStart (M : Matroid Z) (B : Fin n → Z → Prop)
    (base : ∀ i, M.IsBase {l | B i l}) (rows : ∀ i, num (B i) = n)
    (used : ∀ l, ∃ i, B i l) (nz : Fintype.card Z = n+q)
    (e : Z ≃ Fin (n+q)) (d : ℕ → ℕ) (mono : Antitone d)
    (total : ∑ i ∈ range (n+q), d i = q*n)
    (deficit : ∀ l, d (e l).val + num (fun i => B i l) = n)
    (large : 10^32 ≤ n) (budget : 50*q ≤ 3*n)
    (lo : 170799*n ≤ 1000000*t) (ord : OrdinaryCase n q t) :
    SplitPlacement M B e t := by
  unfold OrdinaryCase at ord
  obtain ⟨C,T,targets,freq,h⟩ := ordinaryPlacement M B (by omega) (by omega)
    (show 12*(q+t) ≤ 5*n by omega) base rows used e d mono total deficit
  have cnt := num_early e (show q+t ≤ n+q by omega)
  obtain ⟨r,s,ok⟩ := ordinarySplit (residual B C (early e (q+t)) T)
    (fun z => ¬early e (q+t) z) (Fintype.card_fin _) (Fintype.card_fin _) (by omega)
    large (by omega : 17*n ≤ 100*t) (by omega)
    (fun i => by
      have a := h.freeRow i
      rw [Fintype.card_fin,cnt] at a
      change 7692*n ≤ 10000*num (vacancy T i)
      omega)
    (fun j => by
      have a := h.freeCol j
      rw [Fintype.card_fin,cnt] at a
      change 7692*n ≤ 10000*num (fun i => vacancy T i j)
      omega)
  exact ⟨C,T,r,s,targets,freq,h,ok⟩

private theorem finishPlaced {B C : Fin n → Z → Prop} {p : Z → Prop}
    {T : Fin n → Fin n → Z → Prop} (h : Placed B C p T)
    (sol : Decomposes (residual B C p T)) :
    ∃ V, Placed B C (fun _ => True) V := by
  obtain ⟨U,hU⟩ := sol
  have h' : Placed B C (fun l => ¬p l) U :=
    ⟨fun i j => (hU.xy i j).trans_le (bit_le _), hU.xz,hU.yz⟩
  have hf (i : Fin n) (j : Fin n) (l : Z) (he : U i j l) : vacancy T i j := by
    by_contra hne
    have hm := num_pos.mpr (show ∃ z, U i j z from ⟨l,he⟩)
    rw [hU.xy] at hm
    simp [residual,hne] at hm
  have merged := h.merge h' (by simp) hf
  rw [show (fun l => p l ∨ ¬p l) = (fun _ => True) by ext l; exact iff_true_intro (em _)] at merged
  exact ⟨_,merged⟩

/-- Crossing can occur only if q/n exceeds .2308 × .2306. -/
theorem crossingNecessary {d : ℕ → ℕ}
    (total : ∑ i ∈ range (n+q), d i = q*n) (tn : t ≤ n)
    (crossing : CrossingCase n q t d) : 665281*n < 12500000*q := by
  have high : (q+t)*(2306*n) < 10000*(q*n) := by
    rw [← total,mul_sum]
    calc
      _ = ∑ _ ∈ range (q+t), 2306*n := by simp
      _ < ∑ i ∈ range (q+t), 10000*d i := by
        apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by
          have := crossing.1
          omega))
        exact fun i hi => crossing.2.2.2 i (mem_range.mp hi)
      _ ≤ _ := sum_le_sum_of_subset (range_mono (by omega))
  by_contra! bad
  have x := Nat.mul_le_mul_right n bad
  have y := Nat.mul_le_mul_right n crossing.1.le
  nlinarith only [x,y,high]

def SplitGrid (n q : ℕ) : Prop :=
  ∀ {Z : Type} [Fintype Z] (M : Matroid Z) (B : Fin n → Z → Prop),
    (∀ i, M.IsBase {l | B i l}) → (∀ i, num (B i) = n) →
    (∀ l, ∃ i, B i l) → Fintype.card Z = n+q →
    ∃ f : Fin n → Fin n → Z, (∀ i, Set.range (f i) = {l | B i l}) ∧
      (∀ j, M.IsBase (Set.range (fun i => f i j))) ∧ (∀ i, Function.Injective (f i)) ∧
      (∀ j, Function.Injective (fun i => f i j))

/-- Unconditional below the crossing threshold. In the remainder of the
six percent range the only extra requirement is a crossing placement. -/
theorem packedGrid (ext : AtDensity 0.231 N₀) :
    ∃ N : ℕ, ∀ n q : ℕ, N ≤ n → 50*q ≤ 3*n →
      (12500000*q ≤ 665281*n ∨ CrossingsAt n q) → SplitGrid n q := by
  obtain ⟨N,cut⟩ := OrdinaryBudget.cutoffPacking
  refine ⟨N+2*N₀+10^32,?_⟩
  intro n q large budget proof Z _ M B base rows used nz
  obtain ⟨e,d,mono,total,deficit⟩ := sortDeficits (Fintype.card_fin _) nz rows
  have cols (C : Fin n → Z → Prop) (targets : ∀ j, M.IsBase {l | C j l}) (j) : num (C j) = n := by
    have h := (targets j).encard_eq_encard_of_isBase (base ⟨0,by omega⟩)
    rw [num_encard,num_encard,rows] at h
    exact_mod_cast h
  suffices done : ∃ C : Fin n → Z → Prop, ∃ V, (∀ j, M.IsBase {l | C j l}) ∧
      Placed B C (fun _ => True) V by
    obtain ⟨C,V,targets,hV⟩ := done
    obtain ⟨f,hf,hb,hinj,hj⟩ := hV.read (by simp [rows])
    exact ⟨f,hf,fun j => (hb j).symm ▸ targets j,hinj,hj⟩
  rcases cut n q (by omega) budget d mono total with
    ⟨t,size,vac,test⟩|⟨t,tn,lo,hi,cap,kind,pack⟩
  · obtain ⟨C,T,targets,freq,h⟩ := ordinaryPlacement M B (by omega) (by omega)
      (show 12*(q+t) ≤ 5*n by omega) base rows used e d mono total deficit
    have high (l : Z) (hl : ¬early e (q+t) l) : n ≤ num (fun i => B i l) + d (q+t) := by
      have := mono (show q+t ≤ (e l).val from Nat.le_of_not_gt hl)
      have := deficit l
      omega
    obtain ⟨V,hV,_⟩ := h.sampleComplete ext (Fintype.card_fin _) (Fintype.card_fin _)
      nz rows (cols C targets) freq (num_early e (by omega)) high (by omega) (by omega)
      size rfl vac test
    exact ⟨C,V,targets,hV⟩
  change OrdinaryCase n q t ∨ CrossingCase n q t d at kind
  have split : SplitPlacement M B e t := by
    rcases kind with ord|cross
    · exact ordinaryStart M B base rows used nz e d mono total deficit (by omega) budget lo ord
    rcases proof with small|prove
    · exact False.elim (Nat.not_lt_of_le small (crossingNecessary total tn cross))
    exact prove M B base rows used nz e d mono total deficit t lo hi cap cross
  obtain ⟨C,T,r,s,targets,freq,h,good⟩ := split
  have cnt := num_early e (show q+t ≤ n+q by omega)
  have bal : Balanced (residual B C (early e (q+t)) T) (fun _ => True) (fun _ => True)
      (fun z => ¬early e (q+t) z) 0 0 0 :=
    h.balanced (d:=n) (Fintype.card_fin _) (Fintype.card_fin _) rows (cols C targets)
      freq cnt (by intros;omega) (by omega) (by omega)
  obtain ⟨V,hV⟩ := finishPlaced h
    (good.solve ext (Fintype.card_fin _) (Fintype.card_fin _) e (by omega) (by omega)
      budget lo hi mono total kind (@pack) bal
      (fun i => by simpa [cnt,residual] using h.freeRow i)
      (fun j => by simpa [cnt,residual] using h.freeCol j)
      (fun z hz => by simpa [residual,hz] using deficit z))
  exact ⟨C,V,targets,hV⟩

end RotaSmallExcess
