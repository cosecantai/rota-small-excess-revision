module
public import RotaSmallExcess.Packing

@[expose] public section
namespace RotaSmallExcess.Packing
open Finset Hypergraph
open scoped Classical
set_option synthInstance.maxSize 1024

variable {I X Y J : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq I]

def option (i : I) (a : X × Y) : Finset (Vertex I X Y X) := edge ⟨i,a,a.1⟩

private theorem optionInj (i : I) :
    Function.Injective (option (Y:=Y) (X:=X) i) := by
  intro a b h
  exact (memCell (⟨i,b,b.1⟩ : Tag I X Y X) a).mp
    (show Sum.inl a ∈ option i b by rw [← h];simp [option])

private theorem separate {a b : Tag I X Y X} (diff : a.1 ≠ b.1) (cell : a.2.1 ≠ b.2.1) :
    Disjoint (edge a) (edge b) := by
  rw [disjoint_left]
  intro v ha hb
  rcases v with z|⟨i,x⟩|⟨i,y⟩|⟨i,k⟩ <;>
    simp only [memCell,memRow,memCol,memToken] at ha hb <;> grind

private theorem optionsMatch (i : I) (F : Finset (X × Y))
    (row : Set.InjOn Prod.fst (↑F : Set (X × Y))) (col : Set.InjOn Prod.snd (↑F : Set (X × Y)))
    {R : Finset (Finset (Vertex I X Y X))} (sub : F.image (option i) ⊆ R) :
    IsMatching R (F.image (option i)) := by
  refine ⟨sub,?_⟩
  intro e he f hf ne
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hf
  have h : a ≠ b := fun eq => ne (eq ▸ rfl)
  have nx : a.1 ≠ b.1 := fun eq => h (row ha hb eq)
  have ny : a.2 ≠ b.2 := fun eq => h (col ha hb eq)
  rw [disjoint_left]
  intro v hv hw
  rcases v with z|⟨j,x⟩|⟨j,y⟩|⟨j,k⟩ <;> simp [option] at hv hw <;> grind

variable [Nonempty (Tag I X Y X)]

noncomputable def owner (e : Finset (Vertex I X Y X)) := (decode e).1
noncomputable def cell (e : Finset (Vertex I X Y X)) : Vertex I X Y X :=
  Sum.inl (decode e).2.1

def tokens (T : I → Finset X) (i : I) : Finset (Vertex I X Y X) :=
  (T i).image (fun x => Sum.inr (.inr (.inr (i,x))))

omit [Nonempty (Tag I X Y X)] in
@[simp] theorem tokenCount (T : I → Finset X) (i : I) :
    (tokens (Y:=Y) T i).card = (T i).card :=
  card_image_of_injective _ (by intro a b; simp)

variable [Fintype I] [Fintype J]
noncomputable def reserve (F : I → J → Finset (X × Y)) :=
  univ.biUnion (fun i => univ.biUnion fun j => (F i j).image (option i))

omit [Nonempty (Tag I X Y X)] in
private theorem existsTag (F : I → J → Finset (X × Y)) {e} (he : e ∈ reserve F) :
    ∃ i j a, a ∈ F i j ∧ option i a = e := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hi
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
  exact ⟨i,j,a,ha,rfl⟩

omit [Nonempty (Tag I X Y X)] in
private theorem existsOrd (S : I → Finset (X × Y)) (T : I → Finset X) {e}
    (he : e ∈ ordinary S T) : ∃ i a k, a ∈ S i ∧ k ∈ T i ∧ edge ⟨i,a,k⟩ = e := by
  obtain ⟨⟨i,a,k⟩,h,rfl⟩ := mem_image.mp he
  exact ⟨i,a,k,(mem_product.mp (mem_sigma.mp h).2).1,(mem_product.mp (mem_sigma.mp h).2).2,rfl⟩

/-- The concrete four-vertex encoding of the deleted-square matching
problem. The ordinary cells have total slack and the reserve supplies
a choice among many large matchings for each label. -/
theorem quotaMatching {δ ρ : ℝ} (dp : 0 < δ) (rp : 0 < ρ) (ru : ρ ≤ 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ {I X Y J : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq I]
        [Nonempty (Tag I X Y X)] [Fintype I] [Fintype X] [Fintype Y] [Fintype J] [Nonempty J]
        (S : I → Finset (X × Y)) (T : I → Finset X) (F : I → J → Finset (X × Y)) (m : ℕ),
      Fintype.card I ≤ 2*n → Fintype.card X ≤ n → Fintype.card Y ≤ n →
      ρ*n ≤ Fintype.card J → n^2 ≤ 1000*m →
      (∀ i, m ≤ (S i).card) → (∑ i, (T i).card ≤ m) →
      (∀ i x, ((S i).filter fun a => a.1 = x).card * (T i).card ≤ (S i).card) →
      (∀ i y, ((S i).filter fun a => a.2 = y).card * (T i).card ≤ (S i).card) →
      (∀ i j, Set.InjOn Prod.fst (↑(F i j) : Set (X × Y))) →
      (∀ i j, Set.InjOn Prod.snd (↑(F i j) : Set (X × Y))) →
      (∀ i j, (T i).card ≤ (F i j).card) →
      (∀ i j k a, a ∈ F i j → a ∈ F i k → j = k) →
      (∀ i j l a, a ∈ F i j → a ∉ S l) →
      ∃ M, IsMatching (reserve F ∪ ordinary S T) M ∧
        ∀ i, ((T i).card:ℝ) ≤ Quota.fill owner M i + δ*n := by
  obtain ⟨γ,gp,N,rounding⟩ := Quota.simultaneous dp rp ru
  obtain ⟨N',big⟩ := exists_nat_gt (1000/γ)
  refine ⟨N+N'+1,?_⟩
  intro n hn I X Y J _ _ _ _ _ _ _ _ _ S T F m ni nx ny nj large size budget row col
    first second enough unique separateCells
  have np : 0 < n := by omega
  have mp : 0 < m := by
    have h : 0 < n^2 := by positivity
    omega
  have ratio : (n:ℝ)/m ≤ γ := by
    have b : 1000/γ ≤ (n:ℝ) := big.le.trans (by exact_mod_cast (show N' ≤ n by omega))
    have ng := (div_le_iff₀ gp).mp b
    have h : (n:ℝ)^2 ≤ 1000*m := by exact_mod_cast large
    apply (div_le_iff₀ (by exact_mod_cast mp : 0 < (m:ℝ))).mpr
    nlinarith only [mul_le_mul_of_nonneg_right ng (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_right h gp.le]
  have vs : Fintype.card (Vertex I X Y X) ≤ 10*n^2 := by
    simp only [Vertex,Fintype.card_sum,Fintype.card_prod]
    nlinarith only [Nat.mul_le_mul nx ny,Nat.mul_le_mul ni nx,Nat.mul_le_mul ni ny,
      Nat.zero_le (n^2)]
  have sub (i j) : (F i j).image (option i) ⊆ reserve F := by
    intro e he
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨j,mem_univ _,he⟩⟩
  have sp (i) : (S i).Nonempty := card_pos.mp (mp.trans_le (size i))
  have full : (∑ i, ((tokens (Y:=Y) T i).card:ℝ)) = ∑ e ∈ ordinary S T, weight S e := by
    simp [total S T sp]
  suffices h : ∃ M, IsMatching (reserve F ∪ ordinary S T) M ∧
      ∀ i, ((tokens (Y:=Y) T i).card:ℝ) ≤ Quota.fill owner M i + δ*n by
    simpa using h
  apply rounding n (by omega) (ordinary S T) (reserve F) owner cell (tokens T)
    (weight S) (fun i j => (F i j).image (option i)) vs _ _ (by intro e;unfold weight;positivity)
    (loads S T size budget mp row col) (fun u v ne =>
      (pairs S T size mp nx ny nx u v ne).trans ratio) full nj
    (fun i j => optionsMatch i _ (first i j) (second i j) (sub i j))
  · intro i j e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    simp [owner,option]
  · intro i j
    rw [tokenCount,card_image_of_injective _ (optionInj i)]
    refine ⟨enough i j,?_⟩
    rw [← card_image_of_injOn (first i j)]
    exact (card_le_univ _).trans nx
  · intro i j e he k f hf eq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hf
    simp [cell,option] at eq
    subst b
    exact ⟨unique i j k a ha hb,rfl⟩
  · intro e he f hf h c
    obtain ⟨i,j,a,_,rfl⟩ := existsTag F he
    obtain ⟨l,k,b,_,rfl⟩ := existsTag F hf
    simp [owner,cell,option] at h c
    exact separate (a:=⟨i,a,a.1⟩) (b:=⟨l,b,b.1⟩) h c
  · intro e he f hf h
    obtain ⟨i,j,a,ha,rfl⟩ := existsTag F he
    obtain ⟨l,b,k,hb,_,rfl⟩ := existsOrd S T hf
    simp [owner,option] at h
    exact separate (a:=⟨i,a,a.1⟩) (b:=⟨l,b,k⟩) h
      (fun eq => separateCells i j l a ha ((show b = a from eq.symm) ▸ hb))
  · intro e he
    obtain ⟨i,a,k,_,_,rfl⟩ := existsOrd S T he
    exact (edgeSize _).le
  · intro e he
    obtain ⟨i,a,k,_,hk,rfl⟩ := existsOrd S T he
    exact ⟨Sum.inr (.inr (.inr (i,k))), by simp [tokens,owner,hk],by simp⟩

/-- Project a matching to cell sets. Pairwise disjointness accounts for
all three types of collisions, without any assumption on the quotas. -/
theorem project (S : I → Finset (X × Y)) (T : I → Finset X)
    (F : I → J → Finset (X × Y)) {M}
    (matchM : IsMatching (reserve F ∪ ordinary S T) M) :
    ∃ P : I → Finset (X × Y),
      (∀ i a, a ∈ P i → a ∈ S i ∨ ∃ j, a ∈ F i j) ∧
      (∀ i, (P i).card = Quota.fill owner M i) ∧
      (∀ i, Set.InjOn Prod.fst (↑(P i) : Set (X × Y))) ∧
      (∀ i, Set.InjOn Prod.snd (↑(P i) : Set (X × Y))) ∧
      ∀ i l a, a ∈ P i → a ∈ P l → i = l := by
  let c (e : Finset (Vertex I X Y X)) := (decode e).2.1
  let P i := (M.filter fun e => owner e = i).image c
  have valid (e) (he : e ∈ M) : edge (decode e) = e ∧
      (c e ∈ S (owner e) ∨ ∃ j, c e ∈ F (owner e) j) := by
    rcases mem_union.mp (matchM.subset he) with h|h
    · obtain ⟨i,j,a,ha,rfl⟩ := existsTag F h
      exact ⟨by simp [option],.inr ⟨j,by simpa [owner,c,option] using ha⟩⟩
    obtain ⟨i,a,k,ha,_,rfl⟩ := existsOrd S T h
    exact ⟨by simp,.inl (by simpa [owner,c] using ha)⟩
  have share (e) (he : e ∈ M) (f) (hf : f ∈ M) (v : Vertex I X Y X)
      (a : v ∈ edge (decode e)) (b : v ∈ edge (decode f)) : e = f := by
    rw [(valid e he).1] at a
    rw [(valid f hf).1] at b
    by_contra ne
    exact disjoint_left.mp (matchM.disjoint e he f hf ne) a b
  have single (e) (he : e ∈ M) (f) (hf : f ∈ M) (h : c e = c f) : e = f :=
    share e he f hf (.inl (c e)) ((memCell _ _).mpr rfl) ((memCell _ _).mpr h)
  refine ⟨P,?_,?_,?_,?_,?_⟩
  · intro i a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    rw [← (mem_filter.mp he).2]
    exact (valid e (mem_filter.mp he).1).2
  · intro i
    exact card_image_of_injOn fun e he f hf => single e (mem_filter.mp he).1 f (mem_filter.mp hf).1
  · intro i a ha b hb eq
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hb
    obtain ⟨h,r⟩ := mem_filter.mp he
    obtain ⟨g,s⟩ := mem_filter.mp hf
    exact congrArg c (share e h f g (.inr (.inl (i,(c e).1)))
      ((memRow _ _ _).mpr ⟨r.symm,rfl⟩) ((memRow _ _ _).mpr ⟨s.symm,eq⟩))
  · intro i a ha b hb eq
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hb
    obtain ⟨h,r⟩ := mem_filter.mp he
    obtain ⟨g,s⟩ := mem_filter.mp hf
    exact congrArg c (share e h f g (.inr (.inr (.inl (i,(c e).2))))
      ((memCol _ _ _).mpr ⟨r.symm,rfl⟩) ((memCol _ _ _).mpr ⟨s.symm,eq⟩))
  intro i l a ha hb
  obtain ⟨e,he,rfl⟩ := mem_image.mp ha
  obtain ⟨f,hf,eq⟩ := mem_image.mp hb
  obtain ⟨h,r⟩ := mem_filter.mp he
  obtain ⟨g,s⟩ := mem_filter.mp hf
  exact r.symm.trans ((congrArg owner (single f g e h eq)).symm.trans s)

end RotaSmallExcess.Packing
