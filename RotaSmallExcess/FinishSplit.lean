module
public import RotaSmallExcess.ApplyPacking
public import RotaSmallExcess.Plan

@[expose] public section
namespace RotaSmallExcess
open Finset
open scoped Classical

private theorem savingBound {n t d m r s : ℕ} {p : ℝ} (np : 0 < n)
    (freq : d+m = n) (tn : t ≤ n)
    (a : |(r:ℝ) - (m:ℝ)*t/n| ≤ 0.000001*n) (b : |(s:ℝ) - (m:ℝ)*t/n| ≤ 0.000001*n)
    (save : 0.7692*((n:ℝ)-t)+0.00003*n ≤ (1-(d:ℝ)/n)*(n-2*(t:ℝ)) + p) :
    0.769*((n:ℝ)-t) + r+s ≤ (m:ℝ) + p := by
  have pos : 0 < (n:ℝ) := by exact_mod_cast np
  have ratio : 1-(d:ℝ)/n = (m:ℝ)/n := by
    have h : (d:ℝ)+m = n := by exact_mod_cast freq
    field_simp
    linarith
  rw [ratio] at save
  have eq : (m:ℝ)/n*(n-2*(t:ℝ)) = m-2*((m:ℝ)*t/n) := by field_simp
  rw [eq] at save
  have le : (t:ℝ) ≤ n := by exact_mod_cast tn
  linarith [(abs_le.mp a).2,(abs_le.mp b).2]

private theorem afterSavings {n t d m r s D p left : ℕ} (np : 0 < n)
    (freq : d+m = n) (tn : t ≤ n) (dens : D = (769*(n-t)+999)/1000)
    (a : |(r:ℝ) - (m:ℝ)*t/n| ≤ 0.000001*n) (b : |(s:ℝ) - (m:ℝ)*t/n| ≤ 0.000001*n)
    (save : 0.7692*((n:ℝ)-t)+0.00003*n ≤ (1-(d:ℝ)/n)*(n-2*(t:ℝ)) + p)
    (split : left + r = m) : D + s ≤ left + p := by
  have lb := savingBound np freq tn a b save
  have sz : 769*n+1000*r+1000*s ≤ 1000*m+1000*p+769*t := by
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    linarith
  omega

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  {n t q : ℕ} {d : ℕ → ℕ} {G : Graph X Y Z} {r : X → Prop} {s : Y → Prop}

/-- A good split and a preselection budget suffice for the complete
triangle decomposition, including all exceptional rows and columns. -/
theorem GoodSplit.solve {N₀ : ℕ} (external : AtDensity 0.231 N₀)
    (nx : Fintype.card X = n) (ny : Fintype.card Y = n) (e : Z ≃ Fin (n+q))
    (large : 10^6 ≤ n) (enough : 2*N₀ ≤ n) (budget : 50*q ≤ 3*n)
    (lo : 170799*n ≤ 1000000*t) (hi : 10000*t ≤ 2002*n)
    (mono : Antitone d) (total : ∑ i ∈ range (n+q), d i = q*n)
    (kind : OrdinaryCase n q t ∨ CrossingCase n q t d)
    (pack : OrdinaryBudget.Preselect n t (fun i => (d (q+t+i):ℝ)/(n:ℝ)))
    (h : GoodSplit n t G (fun z => ¬ early e (q+t) z) r s)
    (bal : Balanced G (fun _ => True) (fun _ => True) (fun z => ¬ early e (q+t) z) 0 0 0)
    (rows : ∀ i, n ≤ num (G.xy i) + (q+t))
    (cols : ∀ j, n ≤ num (fun i => G.xy i j) + (q+t))
    (freq : ∀ z, ¬ early e (q+t) z → d (e z).val + num (fun i => G.xz i z) = n) :
    Decomposes G := by
  let l (i : Fin (n-t)) := e.symm ⟨q+t+i.val,by omega⟩
  have index (i) : (e (l i)).val = q+t+i.val := by simp [l]
  have late (i) : ¬ early e (q+t) (l i) := by unfold early;rw [index];omega
  have inj : Function.Injective l := by
    intro i j eq
    have x := index i
    rw [eq,index] at x
    exact Fin.ext (by omega)
  have sizes (i) : d (q+t+i.val) + num (fun x => G.xz x (l i)) = n := by
    rw [← index]
    exact freq _ (late i)
  have ratio (i : Fin (n-t)) : (1-(d (q+t+i):ℝ)/n)*t =
      (num (fun x => G.xz x (l i)):ℝ)*t/n := by
    have eq : (d (q+t+i):ℝ)+num (fun x => G.xz x (l i)) = n := by exact_mod_cast sizes i
    have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    field_simp
    nlinarith
  obtain ⟨W,placed,save⟩ := applyPacking (D:=fun i => (d (q+t+i):ℝ)/(n:ℝ)) (@pack) nx ny l inj (G:=G) (r:=r) (s:=s)
    (fun i => by
      rw [ratio]
      linarith [(abs_le.mp (h.rx _ (late i))).1])
    (fun i => by
      rw [ratio,bal.z.eq]
      linarith [(abs_le.mp (h.ry _ (late i))).1]) h.dx h.dy
  let D := (769*(n-t)+999)/1000
  let U := n-(q+t)-t
  let B := 145*n/1000
  let rare (z : Z) := early e (q+t+B) z ∧ ¬ early e (q+t) z
  have few : num rare ≤ B := by
    have x := num_split (early e (q+t+B)) (early e (q+t))
    have eq : num (fun z => early e (q+t+B) z ∧ early e (q+t) z) =
        num (early e (q+t)) := num_ext fun z => ⟨And.right,fun h => ⟨by unfold early at *;omega,h⟩⟩
    rw [eq,num_early e (by omega),num_early e (by omega)] at x
    unfold rare
    omega
  have ub : 10000*(q+t) ≤ 2602*n := by
    rcases kind with ⟨h,_⟩|⟨_,h,_⟩ <;> omega
  have nc : num (fun z => ¬early e (q+t) z) = n-t := by
    have z := num_not (early e (q+t))
    rw [num_early e (by omega),Fintype.card_congr e,Fintype.card_fin] at z
    omega
  apply placed.reduce (N₀:=N₀) (test:=fun N W => (1-(0.231:ℝ))*N ≤ W) external nx ny nc
    h.nr h.ns (by omega : 0 < U) (by omega : 0 < D) (by omega : n-t ≤ U+(q+t))
    (by omega) _ (by omega) bal _ _ _ _ _ rare few (by omega)
  · intro z hz hn
    have f := commonFrequency mono total large budget lo hi kind (e z).val
      (by unfold rare early at hn;unfold early at hz;omega)
    have a := freq z hz
    have b := num_split (fun i => G.xz i z) r
    have bound : num (fun i => G.xz i z ∧ r i) ≤ t :=
      (num_mono fun _ h => h.2).trans h.nr.le
    omega
  · have lower : 769*((n-t:ℕ):ℝ) ≤ 1000*D := by
      exact_mod_cast (show 769*(n-t) ≤ 1000*D by omega)
    linarith
  · intro i
    have a := rows i
    have b := num_split (G.xy i) s
    have c : num (fun j => G.xy i j ∧ s j) ≤ t := (num_mono fun _ x => x.2).trans h.ns.le
    omega
  · intro i hi
    have := h.sx i hi
    omega
  · intro j
    have a := cols j
    have b := num_split (fun i => G.xy i j) r
    have c : num (fun i => G.xy i j ∧ r i) ≤ t := (num_mono fun _ x => x.2).trans h.nr.le
    omega
  · intro j hj
    have := h.sy j hj
    omega
  intro z hz
  let i : Fin (n-t) := ⟨(e z).val - (q+t),by have := (e z).isLt;omega⟩
  have eq : z = l i := by
    apply e.injective
    apply Fin.ext
    rw [index]
    unfold early at hz
    dsimp [i]
    omega
  rw [eq]
  have hz := late i
  have bound := save i
  rw [← Nat.cast_sum] at bound
  have y := h.ry _ hz
  rw [← bal.z.eq] at y
  exact afterSavings (by omega) (sizes i) (by omega) rfl (h.rx _ hz) y bound
    (num_split _ _)

end RotaSmallExcess
