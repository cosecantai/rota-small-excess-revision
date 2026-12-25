module
public import RotaSmallExcess.Reserve
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum

@[expose] public section

namespace RotaSmallExcess.Packing
open Finset Hypergraph
open scoped Classical
set_option synthInstance.maxSize 1024

abbrev Vertex (I X Y K : Type) := (X × Y) ⊕ (I × X) ⊕ (I × Y) ⊕ (I × K)
abbrev Tag (I X Y K : Type) := Σ _ : I, (X × Y) × K

variable {I X Y K : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq I] [DecidableEq K]

def edge (e : Tag I X Y K) : Finset (Vertex I X Y K) :=
  {.inl e.2.1, .inr (.inl (e.1,e.2.1.1)), .inr (.inr (.inl (e.1,e.2.1.2))),
    .inr (.inr (.inr (e.1,e.2.2)))}

@[simp] theorem memCell (e : Tag I X Y K) (a : X × Y) :
    Sum.inl a ∈ edge e ↔ a = e.2.1 := by simp [edge]

@[simp] theorem memRow (e : Tag I X Y K) (i : I) (x : X) :
    Sum.inr (.inl (i,x)) ∈ edge e ↔ i = e.1 ∧ x = e.2.1.1 := by simp [edge]

@[simp] theorem memCol (e : Tag I X Y K) (i : I) (y : Y) :
    Sum.inr (.inr (.inl (i,y))) ∈ edge e ↔ i = e.1 ∧ y = e.2.1.2 := by simp [edge]

@[simp] theorem memToken (e : Tag I X Y K) (i : I) (k : K) :
    Sum.inr (.inr (.inr (i,k))) ∈ edge e ↔ i = e.1 ∧ k = e.2.2 := by simp [edge]

theorem edgeInj : Function.Injective (edge (I:=I) (X:=X) (Y:=Y) (K:=K)) := by
  rintro ⟨i,a,k⟩ ⟨j,b,t⟩ eq
  have h : a = b := (memCell ⟨j,b,t⟩ a).mp (by rw [← eq];simp)
  have w := (memToken (X:=X) (Y:=Y) ⟨j,b,t⟩ i k).mp (by rw [← eq];simp)
  exact congrArg₂ (fun i z => (⟨i,z⟩ : Tag I X Y K)) w.1 (Prod.ext h w.2)

theorem edgeSize (e : Tag I X Y K) : (edge e).card = 4 := by simp [edge]

variable [Nonempty (Tag I X Y K)]

noncomputable def decode := Function.invFun (edge (I:=I) (X:=X) (Y:=Y) (K:=K))
@[simp] theorem decodeEdge (e : Tag I X Y K) : decode (edge e) = e :=
  Function.leftInverse_invFun edgeInj e

noncomputable def weight (S : I → Finset (X × Y)) (e : Finset (Vertex I X Y K)) : ℝ :=
  ((S (decode e).1).card : ℝ)⁻¹

variable [Fintype I]
def tags (S : I → Finset (X × Y)) (T : I → Finset K) : Finset (Tag I X Y K) :=
  univ.sigma fun i => S i ×ˢ T i

noncomputable def ordinary (S : I → Finset (X × Y)) (T : I → Finset K) := (tags S T).image edge

theorem mass (S : I → Finset (X × Y)) (T : I → Finset K)
    (p : Finset (Vertex I X Y K) → Prop) [DecidablePred p] :
    ∑ e ∈ (ordinary S T).filter p, weight S e =
    ∑ i, (((S i ×ˢ T i).filter (fun a => p (edge ⟨i,a⟩))).card:ℝ) / (S i).card := by
  unfold ordinary
  rw [filter_image,sum_image (edgeInj.injOn)]
  unfold tags
  rw [sum_filter,sum_sigma]
  apply sum_congr rfl
  intro i _
  simp only [weight,decodeEdge,div_eq_mul_inv]
  rw [← sum_filter,sum_const,nsmul_eq_mul]

theorem total (S : I → Finset (X × Y)) (T : I → Finset K)
    (pos : ∀ i, (S i).Nonempty) :
    ∑ e ∈ ordinary S T, weight S e = ∑ i, ((T i).card:ℝ) := by
  have h := mass S T (fun _ => True)
  simp only [filter_true_of_mem (fun _ _ => trivial),card_product,Nat.cast_mul] at h
  rw [h]
  apply sum_congr rfl
  intro i _
  have np : 0 < ((S i).card:ℝ) := by exact_mod_cast (pos i).card_pos
  field_simp

private theorem localLoad (S : I → Finset (X × Y)) (T : I → Finset K)
    (v : Vertex I X Y K) (i : I)
    (only : ∀ a : Tag I X Y K, v ∈ edge a → i = a.1) :
    weightedLoad (ordinary S T) (weight S) v =
    (((S i ×ˢ T i).filter fun a => v ∈ edge ⟨i,a⟩).card:ℝ) / (S i).card := by
  unfold weightedLoad
  rw [mass,sum_eq_single_of_mem i (mem_univ _)]
  intro j _ ne
  have h : ∀ a, v ∉ edge (⟨j,a⟩ : Tag I X Y K) := fun a ha =>
    ne (only ⟨j,a⟩ ha).symm
  simp [h]

theorem loads (S : I → Finset (X × Y)) (T : I → Finset K)
    {m : ℕ} (size : ∀ i, m ≤ (S i).card) (budget : ∑ i, (T i).card ≤ m)
    (pos : 0 < m)
    (row : ∀ i x, ((S i).filter fun a => a.1 = x).card * (T i).card ≤ (S i).card)
    (col : ∀ i y, ((S i).filter fun a => a.2 = y).card * (T i).card ≤ (S i).card)
    (v : Vertex I X Y K) : weightedLoad (ordinary S T) (weight S) v ≤ 1 := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast pos
  have sp (i) : 0 < ((S i).card:ℝ) := by exact_mod_cast (pos.trans_le (size i))
  rcases v with a|⟨i,x⟩|⟨i,y⟩|⟨i,k⟩
  · rw [weightedLoad,mass]
    calc
      _ ≤ ∑ i, ((T i).card:ℝ)/m := by
        apply sum_le_sum
        intro i _
        have sub : ((S i ×ˢ T i).filter fun z => Sum.inl a ∈ edge ⟨i,z⟩) ⊆
            {a} ×ˢ T i := by
          intro z hz
          exact mem_product.mpr ⟨mem_singleton.mpr ((memCell _ _).mp (mem_filter.mp hz).2).symm,
            (mem_product.mp (mem_filter.mp hz).1).2⟩
        apply div_le_div₀ (by positivity) _ mp (by exact_mod_cast size i)
        have sb := card_le_card sub
        rw [card_product,card_singleton,one_mul] at sb
        apply Nat.cast_le.mpr
        convert sb using 3
      _ ≤ 1 := by rw [←sum_div,div_le_iff₀ mp,one_mul];exact_mod_cast budget
  · rw [localLoad S T (Sum.inr (.inl (i,x))) i (fun e he => ((memRow e i x).mp he).1),div_le_iff₀ (sp i),one_mul]
    apply Nat.cast_le.mpr
    apply le_trans _ (row i x)
    rw [← card_product]
    apply card_le_card
    intro z hz
    simp only [mem_filter,mem_product,memRow] at hz ⊢
    exact ⟨⟨hz.1.1,hz.2.2.symm⟩,hz.1.2⟩
  · rw [localLoad S T (Sum.inr (.inr (.inl (i,y)))) i (fun e he => ((memCol e i y).mp he).1),div_le_iff₀ (sp i),one_mul]
    apply Nat.cast_le.mpr
    apply le_trans _ (col i y)
    rw [← card_product]
    apply card_le_card
    intro z hz
    simp only [mem_filter,mem_product,memCol] at hz ⊢
    exact ⟨⟨hz.1.1,hz.2.2.symm⟩,hz.1.2⟩
  · rw [localLoad S T (Sum.inr (.inr (.inr (i,k)))) i (fun e he => ((memToken e i k).mp he).1),div_le_iff₀ (sp i),one_mul]
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.fst
    · exact fun z hz => (mem_product.mp (mem_filter.mp hz).1).1
    intro z hz w hw eq
    exact Prod.ext eq (((memToken _ _ _).mp (mem_filter.mp hz).2).2.symm.trans
      ((memToken _ _ _).mp (mem_filter.mp hw).2).2)

private theorem pairBound {Z : Type} [Fintype Z]
    (S : I → Finset (X × Y)) (T : I → Finset K) {n m : ℕ}
    (size : ∀ i, m ≤ (S i).card) (mp : 0 < m)
    (u v : Vertex I X Y K) (i : I) (g : (X × Y) × K → Z)
    (small : Fintype.card Z ≤ n)
    (loc : ∀ a : Tag I X Y K, u ∈ edge a → v ∈ edge a → i = a.1)
    (inj : ∀ a b, u ∈ edge ⟨i,a⟩ → v ∈ edge ⟨i,a⟩ →
      u ∈ edge ⟨i,b⟩ → v ∈ edge ⟨i,b⟩ → g a = g b → a = b) :
    weightedCodegree (ordinary S T) (weight S) u v ≤ (n:ℝ)/m := by
  rw [weightedCodegree,mass,sum_eq_single_of_mem i (mem_univ _)]
  · apply div_le_div₀ (by positivity) _ (by exact_mod_cast mp) (by exact_mod_cast size i)
    apply Nat.cast_le.mpr
    apply le_trans _ small
    rw [← card_univ]
    apply card_le_card_of_injOn g (fun _ _ => mem_univ _)
    intro a ha b hb
    simp only [mem_coe,mem_filter] at ha hb
    exact inj a b ha.2.1 ha.2.2 hb.2.1 hb.2.2
  intro j _ ne
  have h : ∀ a, ¬(u ∈ edge ⟨j,a⟩ ∧ v ∈ edge ⟨j,a⟩) := fun a ha =>
    ne (loc ⟨j,a⟩ ha.1 ha.2).symm
  simp [h]

set_option maxHeartbeats 1000000 in
theorem pairs [Fintype X] [Fintype Y] [Fintype K]
    (S : I → Finset (X × Y)) (T : I → Finset K) {n m : ℕ}
    (size : ∀ i, m ≤ (S i).card) (mp : 0 < m)
    (nx : Fintype.card X ≤ n) (ny : Fintype.card Y ≤ n) (nk : Fintype.card K ≤ n)
    (u v : Vertex I X Y K) (ne : u ≠ v) :
    weightedCodegree (ordinary S T) (weight S) u v ≤ (n:ℝ)/m := by
  rcases u with a|⟨i,x⟩|⟨i,y⟩|⟨i,k⟩ <;> rcases v with b|⟨j,z⟩|⟨j,w⟩|⟨j,l⟩
  · obtain ⟨i,_⟩ := Classical.choice (inferInstance : Nonempty (Tag I X Y K))
    apply pairBound S T size mp _ _ i Prod.snd nk <;>
      simp only [memCell] <;> grind
  · apply pairBound S T size mp _ _ j Prod.snd nk <;>
      simp only [memCell,memRow] <;> grind
  · apply pairBound S T size mp _ _ j Prod.snd nk <;>
      simp only [memCell,memCol] <;> grind
  · apply pairBound S T size mp _ _ j Prod.snd nk <;>
      simp only [memCell,memToken] <;> grind
  · apply pairBound S T size mp _ _ i Prod.snd nk <;>
      simp only [memCell,memRow] <;> grind
  · apply pairBound S T size mp _ _ i Prod.snd nk <;>
      simp only [memRow] <;> grind
  · apply pairBound S T size mp _ _ i Prod.snd nk <;>
      simp only [memRow,memCol] <;> grind
  · apply pairBound S T size mp _ _ i (fun z => z.1.2) ny <;>
      simp only [memRow,memToken] <;> grind
  · apply pairBound S T size mp _ _ i Prod.snd nk <;>
      simp only [memCell,memCol] <;> grind
  · apply pairBound S T size mp _ _ i Prod.snd nk <;>
      simp only [memRow,memCol] <;> grind
  · apply pairBound S T size mp _ _ i Prod.snd nk <;>
      simp only [memCol] <;> grind
  · apply pairBound S T size mp _ _ i (fun z => z.1.1) nx <;>
      simp only [memCol,memToken] <;> grind
  · apply pairBound S T size mp _ _ i Prod.snd nk <;>
      simp only [memCell,memToken] <;> grind
  · apply pairBound S T size mp _ _ i (fun z => z.1.2) ny <;>
      simp only [memRow,memToken] <;> grind
  · apply pairBound S T size mp _ _ i (fun z => z.1.1) nx <;>
      simp only [memCol,memToken] <;> grind
  · apply pairBound S T size mp _ _ i Prod.snd nk <;>
      simp only [memToken] <;> grind

end RotaSmallExcess.Packing
