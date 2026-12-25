module
public import RotaSmallExcess.Rare

public section
namespace RotaSmallExcess
open Finset
open scoped Classical

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

/-- A simple tripartite graph. Vertices outside the active parts are isolated. -/
structure Graph (X Y Z : Type) where
  xy : X → Y → Prop
  xz : X → Z → Prop
  yz : Y → Z → Prop

/-- A set of triangles covers every edge once and every nonedge zero times. -/
structure Covers (G : Graph X Y Z) (T : X → Y → Z → Prop) : Prop where
  xy : ∀ i j, num (T i j) = bit (G.xy i j)
  xz : ∀ i l, num (fun j => T i j l) = bit (G.xz i l)
  yz : ∀ j l, num (fun i => T i j l) = bit (G.yz j l)

@[expose] def Decomposes (G : Graph X Y Z) : Prop := ∃ T, Covers G T

/-- Each active vertex has equal degrees into the other two parts, both at least d. -/
structure Side (a : X → Prop) (r : X → Y → Prop) (s : X → Z → Prop) (d : ℕ) : Prop where
  eq : ∀ i, num (r i) = num (s i)
  low : ∀ i, a i → d ≤ num (r i)
  off : ∀ i, ¬ a i → num (r i) = 0

structure Balanced (G : Graph X Y Z) (a : X → Prop) (b : Y → Prop) (c : Z → Prop)
    (u v w : ℕ) : Prop where
  x : Side a G.xy G.xz u
  y : Side b (fun j i => G.xy i j) G.yz v
  z : Side c (fun l i => G.xz i l) (fun l j => G.yz j l) w

/-- Decompose every locally balanced graph whose part size and minimum
degree satisfy the given condition. Inactive vertices are isolated. -/
@[expose] def TriangleBound (P : ℕ → ℕ → Prop) (N₀ : ℕ) : Prop :=
  ∀ {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (G : Graph X Y Z)
    (a : X → Prop) (b : Y → Prop) (c : Z → Prop) (D : ℕ),
    num a = num c → num b = num c → N₀ ≤ num c → P (num c) D →
      Balanced G a b c D D D → Decomposes G

/-- The exact external input at density 801/1000. -/
@[expose] def TriangleThreshold (N₀ : ℕ) : Prop :=
  TriangleBound (fun n d => 801 * n ≤ 1000 * d) N₀

variable {a : X → Prop} {b : Y → Prop} {c : Z → Prop} {u v w : ℕ} {G : Graph X Y Z}

omit [Fintype X] in
private theorem Side.active {r : X → Y → Prop} {s : X → Z → Prop}
    (h : Side a r s u) {i j} (e : r i j) : a i := by
  by_contra hi
  exact (Nat.ne_of_gt (num_pos.mpr ⟨j,e⟩)) (h.off i hi)

omit [Fintype X] in
/-- The balancing invariant after deleting a vertex in an opposite part. -/
private theorem Side.shrink {r : X → Y → Prop} {s m : X → Z → Prop}
    (h : Side a r s (u+1)) (j : Y)
    (hm : ∀ i l, m i l → s i l) (hr : ∀ i, num (m i) = bit (r i j)) :
    Side a (fun i j' => j' ≠ j ∧ r i j') (fun i l => s i l ∧ ¬m i l) u := by
  constructor
  · intro i
    have h₁ := num_remove j (r i)
    have h₂ := num_split (s i) (m i)
    rw [num_ext (p := fun l => s i l ∧ m i l) (q := m i)
      (fun l => ⟨And.right, fun he => ⟨hm i l he,he⟩⟩), hr] at h₂
    have := h.eq i
    omega
  · intro i hi
    have := bit_le (r i j)
    have := h.low i hi
    have := num_remove j (r i)
    omega
  · intro i hi
    have := h.off i hi
    have := num_remove j (r i)
    omega

private def eraseX (G : Graph X Y Z) (i : X) (m : Y → Z → Prop) : Graph X Y Z where
  xy i' j := i' ≠ i ∧ G.xy i' j
  xz i' l := i' ≠ i ∧ G.xz i' l
  yz j l := G.yz j l ∧ ¬m j l

private theorem Balanced.erase (h : Balanced G a b c u (v+1) (w+1)) (i : X)
    {m : Y → Z → Prop} (hm : Matches (G.xy i) (G.xz i) G.yz m) :
    Balanced (eraseX G i m) (fun i' => i' ≠ i ∧ a i') b c u v w := by
  refine ⟨?_, h.y.shrink i hm.inside hm.row,
    h.z.shrink (m := fun l j => m j l) i (fun _ _ => hm.inside _ _) hm.col⟩
  constructor
  · intro i'
    by_cases he : i' = i <;> simp [eraseX,he,h.x.eq]
  · intro i' hi; simpa [eraseX,hi.1] using h.x.low i' hi.2
  · intro i' hi
    by_cases he : i' = i
    · simp [eraseX,he]
    · simpa [eraseX,he] using h.x.off i' (fun h' => hi ⟨he,h'⟩)

private theorem unerase {i : X} {m : Y → Z → Prop}
    (hm : Matches (G.xy i) (G.xz i) G.yz m) (sol : Decomposes (eraseX G i m)) :
    Decomposes G := by
  obtain ⟨T,hT⟩ := sol
  refine ⟨fun i' j l => if i' = i then m j l else T i' j l,?_,?_,?_⟩
  · intro i' j
    by_cases h : i' = i
    · subst i'; simpa using hm.row j
    · simpa [eraseX,h] using hT.xy i' j
  · intro i' l
    by_cases h : i' = i
    · subst i'; simpa using hm.col l
    · simpa [eraseX,h] using hT.xz i' l
  · intro j l
    have h := hT.yz j l
    have ht : ¬T i j l := by
      intro he
      have hn := num_pos.mpr (show ∃ k, T i j k from ⟨l,he⟩)
      rw [hT.xy] at hn
      simp [eraseX] at hn
    have H := num_remove i (fun i' => if i' = i then m j l else T i' j l)
    have e : num (fun i' => i' ≠ i ∧ (if i' = i then m j l else T i' j l)) =
        num (fun i' => T i' j l) := by
      apply num_ext; intro i'; by_cases he : i' = i <;> simp [he,ht]
    rw [e,h] at H
    rw [← H]
    by_cases hm' : m j l
    · simp [eraseX,hm',hm.inside j l hm']
    · simp [eraseX,hm']

private theorem nextMatch {e : ℕ} (h : Balanced G a b c u v w)
    (large : 2*e ≤ u) (by' : num c ≤ v+e) (bz : num b ≤ w+e)
    (i : X) (hi : a i) : ∃ m, Matches (G.xy i) (G.xz i) G.yz m := by
    -- Complete the relation outside the active parts. Those vertices cannot
    -- belong to a neighbourhood of i and hence cannot occur in the matching.
    let A (j : Y) (z : Z) := G.yz j z ∨ ¬ c z ∨ ¬ b j
    have l (j : Y) (hj : G.xy i j) : Fintype.card Z ≤ num (A j) + e := by
      have h₁ := h.y.low j (h.y.active hj)
      rw [h.y.eq] at h₁
      have sub : num (fun z => G.yz j z ∨ ¬ c z) ≤ num (A j) :=
        num_mono fun _ hz => hz.imp_right Or.inl
      rw [num_union (fun z hz hn => by
        have hp := num_pos.mpr (show ∃ y, G.yz y z from ⟨j,hz⟩)
        rw [← h.z.eq] at hp
        obtain ⟨u,hu⟩ := num_pos.mp hp
        exact hn (h.z.active hu))] at sub
      have := num_not c
      omega
    have r (z : Z) (hz : G.xz i z) : Fintype.card Y ≤ num (fun j => A j z) + e := by
      have h₁ := h.z.low z (h.z.active hz)
      rw [h.z.eq] at h₁
      have sub : num (fun j => G.yz j z ∨ ¬ b j) ≤ num (fun j => A j z) :=
        num_mono fun _ hj => hj.imp_right Or.inr
      rw [num_union (fun j hj hn => by
        have hp := num_pos.mpr (show ∃ u, G.yz j u from ⟨z,hj⟩)
        rw [← h.y.eq] at hp
        obtain ⟨u,hu⟩ := num_pos.mp hp
        exact hn (h.y.active hu))] at sub
      have := num_not b
      omega
    obtain ⟨m,hm'⟩ := matching (A := A) (h.x.eq i) l r (large.trans (h.x.low i hi))
    have hm : Matches (G.xy i) (G.xz i) G.yz m := by
      refine ⟨?_,hm'.row,hm'.col⟩
      intro j z he
      have hj := num_pos.mpr (show ∃ u, m j u from ⟨z,he⟩)
      have hz := num_pos.mpr (show ∃ u, m u z from ⟨j,he⟩)
      rw [hm'.row] at hj
      rw [hm'.col] at hz
      have bj := h.y.active (show G.xy i j by by_contra bad; simp [bad] at hj)
      have cz := h.z.active (show G.xz i z by by_contra bad; simp [bad] at hz)
      exact (hm'.inside j z he).resolve_right (by simp [bj,cz])
    exact ⟨m,hm⟩

/-- Delete x-side vertices, obtaining all their triangles by finite matchings. -/
theorem eliminateX {d k e : ℕ} (h : Balanced G a b c u (v+k) (w+k))
    (size : num a = d+k) (large : 2*e ≤ u)
    (by' : num c ≤ v+e) (bz : num b ≤ w+e)
    (finish : ∀ (G' : Graph X Y Z) (a' : X → Prop), num a' = d →
      Balanced G' a' b c u v w → Decomposes G') :
    Decomposes G := by
  induction k generalizing G a with
  | zero => exact finish G a size h
  | succ k ih =>
    obtain ⟨i,hi⟩ := num_pos.mp (show 0 < num a by omega)
    obtain ⟨m,hm⟩ := nextMatch h large (by omega) (by omega) i hi
    apply unerase hm
    apply ih (h.erase i hm)
    have hnum := num_remove i a
    rw [show bit (a i) = 1 by simp [hi]] at hnum
    omega

private def flip (G : Graph X Y Z) : Graph Y X Z where
  xy j i := G.xy i j
  xz := G.yz
  yz := G.xz

private theorem Balanced.flipGraph (h : Balanced G a b c u v w) :
    Balanced (flip G) b a c v u w :=
  ⟨h.y, h.x, funSide⟩ where
    funSide : Side c (fun l j => G.yz j l) (fun l i => G.xz i l) w :=
      ⟨fun l => (h.z.eq l).symm, fun l hl => (h.z.low l hl).trans_eq (h.z.eq l),
        fun l hl => (h.z.eq l).symm.trans (h.z.off l hl)⟩

private theorem unflip (h : Decomposes (flip G)) : Decomposes G := by
  obtain ⟨T,hT⟩ := h
  exact ⟨fun i j l => T j i l,fun i j => hT.xy j i,hT.yz,hT.xz⟩

/-- Remove t rows, then t columns. Each elimination produces full triangles,
and the final graph has equal parts and sufficient partite minimum degree. -/
theorem reduceToEqualParts {n t D N₀ : ℕ} {P : ℕ → ℕ → Prop}
    (external : TriangleBound P N₀)
    (nx : Fintype.card X = n) (ny : Fintype.card Y = n) (nc : num c = n-t)
    (nt : t ≤ n) (large : 2*(n-t) ≤ 3*D)
    (bound : P (n-t) D) (enough : N₀ ≤ n-t)
    (h : Balanced G (fun _ => True) (fun _ => True) c
      (D+t) (D+t) (D+t+t)) : Decomposes G := by
  apply eliminateX (v := D) (w := D+t) (d := n-t) (k := t) (e := n-t-D) h
  · rw [num_one]; omega
  · omega
  · omega
  · rw [num_one]; omega
  intro G' a' ha h'
  apply unflip
  apply eliminateX (v := D) (w := D) (d := n-t) (k := t) (e := n-t-D) h'.flipGraph
  · rw [num_one]; omega
  · omega
  · omega
  · omega
  intro G'' b' hb h''
  exact external G'' b' a' c D (hb.trans nc.symm) (ha.trans nc.symm)
    (by rwa [nc]) (by rwa [nc]) h''

/-- A fixed survivor set, with lower bounds measured on its own incidences. -/
private theorem keepRowsWith {k : ℕ} (vp : 0 < v) (wp : 0 < w) (h : Balanced G a b c u v w)
    (s : X → Prop) (sub : ∀ i, s i → a i) (size : num a = num s + k)
    (ys : ∀ j, b j → v ≤ num (fun i => G.xy i j ∧ s i))
    (zs : ∀ l, c l → w ≤ num (fun i => G.xz i l ∧ s i))
    (L : Z → ℕ) (extra : ∀ l, c l → L l ≤ num (fun i => G.xz i l ∧ s i))
    (pick : ∀ (H : Graph X Y Z) (d : X → Prop), Balanced H d b c u v w →
      (∀ l, c l → L l ≤ num (fun i => H.xz i l ∧ s i)) →
      ∀ i, d i → ∃ m, Matches (H.xy i) (H.xz i) H.yz m)
    (finish : ∀ H : Graph X Y Z, Balanced H s b c u v w →
       (∀ i, s i → ∀ j, H.xy i j ↔ G.xy i j) →
       (∀ i, s i → ∀ l, H.xz i l ↔ G.xz i l) →
       (∀ j l, H.yz j l → G.yz j l) → Decomposes H) :
    Decomposes G := by
  have count : num (fun i => a i ∧ ¬s i) = k := by
    have h₁ := num_split a s
    rw [num_ext (p := fun i => a i ∧ s i) (q := s) (fun i => ⟨And.right,fun t => ⟨sub i t,t⟩⟩)] at h₁
    omega
  clear size
  induction k generalizing G a with
  | zero =>
    have eq : a = s := by
      ext i
      exact ⟨fun ha => Classical.byContradiction fun hn =>
        (Nat.ne_of_gt (num_pos.mpr ⟨i,ha,hn⟩)) count,sub i⟩
    subst a
    exact finish G h (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) (fun _ _ => id)
  | succ k ih =>
    obtain ⟨i,hi,notin⟩ := num_pos.mp (show 0 < num (fun i => a i ∧ ¬s i) by omega)
    obtain ⟨m,hm⟩ := pick G a h extra i hi
    apply unerase hm
    let H := eraseX G i m
    have ne (x : X) (hx : s x) : x ≠ i := fun eq => notin (eq ▸ hx)
    have keep (x : X) (hx : s x) (j : Y) : H.xy x j ↔ G.xy x j := and_iff_right (ne x hx)
    have keep' (x : X) (hx : s x) (l : Z) : H.xz x l ↔ G.xz x l := and_iff_right (ne x hx)
    have hy (j : Y) (hj : b j) : v ≤ num (fun x => H.xy x j ∧ s x) :=
      (ys j hj).trans (num_mono fun x hx => ⟨(keep x hx.2 j).mpr hx.1,hx.2⟩)
    have hz (l : Z) (hl : c l) : w ≤ num (fun x => H.xz x l ∧ s x) :=
      (zs l hl).trans (num_mono fun x hx => ⟨(keep' x hx.2 l).mpr hx.1,hx.2⟩)
    have weak : Balanced G a b c u ((v-1)+1) ((w-1)+1) := by
      rwa [Nat.sub_add_cancel vp,Nat.sub_add_cancel wp]
    have bare := weak.erase i hm
    have h' : Balanced H (fun x => x ≠ i ∧ a x) b c u v w :=
      ⟨bare.x,⟨bare.y.eq,fun j hj => (hy j hj).trans (num_mono fun _ hx => hx.1),bare.y.off⟩,
        ⟨bare.z.eq,fun l hl => (hz l hl).trans (num_mono fun _ hx => hx.1),bare.z.off⟩⟩
    have saved (l : Z) (hl : c l) : L l ≤ num (fun x => H.xz x l ∧ s x) :=
      (extra l hl).trans (num_mono fun x hx => ⟨(keep' x hx.2 l).mpr hx.1,hx.2⟩)
    apply ih h' (fun x hx => ⟨ne x hx,sub x hx⟩) hy hz saved
    · intro W wH xy xz yz
      exact finish W wH (fun x hx j => (xy x hx j).trans (keep x hx j))
        (fun x hx l => (xz x hx l).trans (keep' x hx l)) (fun j l he => (yz j l he).1)
    · have z := num_remove i (fun x => a x ∧ ¬s x)
      rw [show bit (a i ∧ ¬s i) = 1 by simp [hi,notin],count] at z
      simpa only [and_assoc] using (show num (fun x => x ≠ i ∧ a x ∧ ¬s x) = k by omega)

/-- A fixed survivor set, with lower bounds measured on its own incidences. -/
theorem keepRows {e k : ℕ} (vp : 0 < v) (wp : 0 < w) (h : Balanced G a b c u v w)
    (large : 2*e ≤ u) (by' : num c ≤ v+e) (bz : num b ≤ w+e)
    (s : X → Prop) (sub : ∀ i, s i → a i) (size : num a = num s + k)
    (ys : ∀ j, b j → v ≤ num (fun i => G.xy i j ∧ s i))
    (zs : ∀ l, c l → w ≤ num (fun i => G.xz i l ∧ s i))
    (finish : ∀ H : Graph X Y Z, Balanced H s b c u v w →
       (∀ i, s i → ∀ j, H.xy i j ↔ G.xy i j) →
       (∀ i, s i → ∀ l, H.xz i l ↔ G.xz i l) →
       (∀ j l, H.yz j l → G.yz j l) → Decomposes H) :
    Decomposes G := by
  exact keepRowsWith vp wp h s sub size ys zs (fun _ => w) zs
    (fun _ _ bal _ => nextMatch bal large by' bz) finish

/-- Delete prescribed rows and columns, charging each surviving label
only for its actual deleted requests. -/
theorem directedReduction {n t D U N₀ : ℕ} {P : ℕ → ℕ → Prop}
    (external : TriangleBound P N₀)
    (nx : Fintype.card X = n) (ny : Fintype.card Y = n) (nc : num c = n-t)
    (r : X → Prop) (s : Y → Prop) (nr : num r = t) (ns : num s = t)
    (dp : 0 < D) (large : 2*(n-D) ≤ U) (dense : 2*(n-t-D) ≤ D)
    (bound : P (n-t) D) (enough : N₀ ≤ n-t)
    (h : Balanced G (fun _ => True) (fun _ => True) c U D D)
    (x : ∀ i, D ≤ num (fun j => G.xy i j ∧ ¬s j))
    (y : ∀ j, D ≤ num (fun i => G.xy i j ∧ ¬r i))
    (z : ∀ l, c l → D + num (fun j => G.yz j l ∧ s j) ≤ num (fun i => G.xz i l ∧ ¬r i)) :
    Decomposes G := by
  have hr := num_not r
  have hs := num_not s
  have rx : num (fun i => ¬r i) = n-t := by omega
  have sy : num (fun j => ¬s j) = n-t := by omega
  apply keepRows (k:=t) dp dp h large (by omega) (by rw [num_one];omega)
    (fun i => ¬r i) (by simp) (by rw [num_one];omega) (fun j _ => y j)
    (fun l hl => (Nat.le_add_right _ _).trans (z l hl))
  intro H b xy xz yz
  apply unflip
  have hb : Balanced (flip H) (fun _ => True) (fun i => ¬r i) c D D D :=
    ⟨b.flipGraph.x,⟨b.flipGraph.y.eq,fun i hi =>
      (x i).trans (num_mono fun j hj => (xy i hi j).mpr hj.1),b.flipGraph.y.off⟩,b.flipGraph.z⟩
  apply keepRows (k:=t) dp dp hb dense (by omega) (by omega)
    (fun j => ¬s j) (by simp) (by rw [num_one];omega)
  · intro i hi
    exact (x i).trans (num_mono fun j hj => ⟨(xy i hi j).mpr hj.1,hj.2⟩)
  · intro l hl
    have loss : num (fun j => H.yz j l ∧ s j) ≤ num (fun j => G.yz j l ∧ s j) :=
      num_mono fun j hj => ⟨yz j l hj.1,hj.2⟩
    have remain : num (fun i => G.xz i l ∧ ¬r i) ≤ num (fun i => H.xz i l) :=
      num_mono fun i hi => (xz i hi.2 l).mpr hi.1
    have h₁ := z l hl
    have h₂ := b.z.eq l
    have h₃ := num_split (fun j => H.yz j l) s
    change D ≤ num (fun j => H.yz j l ∧ ¬s j)
    omega
  · intro K bal _ _ _
    exact external K _ _ _ D (sy.trans nc.symm) (rx.trans nc.symm)
      (by rwa [nc]) (by rwa [nc]) bal

/-- Hall elimination with an exceptional family of labels. G is the
residual triangle graph after any preselection. Both deleted and
surviving columns have at least U surviving row neighbours. -/
theorem rareReduction {n t D U N₀ e B : ℕ} {P : ℕ → ℕ → Prop}
    (external : TriangleBound P N₀)
    (nx : Fintype.card X = n) (ny : Fintype.card Y = n) (nc : num c = n-t)
    (r : X → Prop) (s : Y → Prop) (nr : num r = t) (ns : num s = t)
    (up : 0 < U) (dp : 0 < D) (cap : n-t ≤ U+e)
    (dense : 2*(n-t-D) ≤ U)
    (bound : P (n-t) D) (enough : N₀ ≤ n-t)
    (h : Balanced G (fun _ => True) (fun _ => True) c U U D)
    (x : ∀ i, ¬r i → D ≤ num (fun j => G.xy i j ∧ ¬s j))
    (y : ∀ j, U ≤ num (fun i => G.xy i j ∧ ¬r i))
    (y' : ∀ j, ¬s j → D ≤ num (fun i => G.xy i j ∧ ¬r i))
    (z : ∀ l, c l → D + num (fun j => G.yz j l ∧ s j) ≤ num (fun i => G.xz i l ∧ ¬r i))
    (rare : Z → Prop) (few : num rare ≤ B) (weak : n+B ≤ D+U)
    (strong : ∀ l, c l → ¬rare l → n+e ≤ num (fun i => G.xz i l ∧ ¬r i) + U) :
    Decomposes G := by
  have hr := num_not r
  have hs := num_not s
  have rx : num (fun i => ¬r i) = n-t := by omega
  have sy : num (fun j => ¬s j) = n-t := by omega
  let L (l : Z) := if rare l then 0 else n+e-U
  have ls (l : Z) (hl : c l) : L l ≤ num (fun i => G.xz i l ∧ ¬r i) := by
    unfold L
    split
    · omega
    next hl' => have := strong l hl hl';omega
  apply keepRowsWith (k:=t) up dp h (fun i => ¬r i) (by simp) (by rw [num_one];omega)
    (fun j _ => y j) (fun l hl => (Nat.le_add_right _ _).trans (z l hl)) L ls
  · intro H a bal saved i hi
    let A (l : Z) (j : Y) := H.yz j l ∨ ¬ c l
    have u := bal.x.low i hi
    rw [bal.x.eq] at u
    have left (l : Z) (hl : H.xz i l) :
        n+B ≤ num (A l) + num (H.xz i) := by
      have h₁ := bal.z.low l (bal.z.active hl)
      rw [bal.z.eq] at h₁
      have sub : num (fun j => H.yz j l) ≤ num (A l) := num_mono fun _ h => Or.inl h
      omega
    have strong' (l : Z) (hl : H.xz i l) (hn : ¬ rare l) :
        n+e ≤ num (A l) + num (H.xz i) := by
      have h₁ := saved l (bal.z.active hl)
      simp only [L,hn,ite_false] at h₁
      have sub : num (fun i => H.xz i l ∧ ¬r i) ≤ num (fun i => H.xz i l) :=
        num_mono fun _ h => h.1
      rw [bal.z.eq] at sub
      have sub' : num (fun j => H.yz j l) ≤ num (A l) := num_mono fun _ h => Or.inl h
      omega
    have right (j : Y) (_ : H.xy i j) :
        Fintype.card Z ≤ num (fun l => A l j) + e := by
      have h₁ := bal.y.low j trivial
      rw [bal.y.eq] at h₁
      have eq : num (fun l => A l j) = num (H.yz j) + num (fun l => ¬ c l) :=
        num_union fun l hz off => by
          have p := num_pos.mpr (show ∃ j, H.yz j l from ⟨j,hz⟩)
          rw [← bal.z.eq] at p
          exact off (bal.z.active (num_pos.mp p).choose_spec)
      have := num_not c
      omega
    obtain ⟨m,hm⟩ := rareMatching (A:=A) (bal.x.eq i).symm rare few
      (by rw [ny];exact left) (k:=e) (by rw [ny];exact strong') right
    refine ⟨fun j l => m l j,?_,hm.col,hm.row⟩
    intro j l he
    have hp := num_pos.mpr (show ∃ j, m l j from ⟨j,he⟩)
    rw [hm.row] at hp
    exact (hm.inside l j he).resolve_right (not_not.mpr (bal.z.active
      (show H.xz i l by by_contra bad;simp [bad] at hp)))
  intro H b xy xz yz
  apply unflip
  have hb : Balanced (flip H) (fun _ => True) (fun i => ¬r i) c U D D :=
    ⟨b.flipGraph.x,⟨b.flipGraph.y.eq,fun i hi =>
      (x i hi).trans (num_mono fun j hj => (xy i hi j).mpr hj.1),b.flipGraph.y.off⟩,b.flipGraph.z⟩
  apply keepRows (k:=t) dp dp hb dense (by omega) (by omega)
    (fun j => ¬s j) (by simp) (by rw [num_one];omega)
  · intro i hi
    exact (x i hi).trans (num_mono fun j hj => ⟨(xy i hi j).mpr hj.1,hj.2⟩)
  · intro l hl
    have loss : num (fun j => H.yz j l ∧ s j) ≤ num (fun j => G.yz j l ∧ s j) :=
      num_mono fun j hj => ⟨yz j l hj.1,hj.2⟩
    have remain : num (fun i => G.xz i l ∧ ¬r i) ≤ num (fun i => H.xz i l) :=
      num_mono fun i hi => (xz i hi.2 l).mpr hi.1
    have h₁ := z l hl
    have h₂ := b.z.eq l
    have h₃ := num_split (fun j => H.yz j l) s
    change D ≤ num (fun j => H.yz j l ∧ ¬s j)
    omega
  · intro K bal xy' _ _
    have low (j : Y) (hj : ¬s j) : D ≤ num (K.xy j) :=
      (y' j hj).trans (num_mono fun i hi => (xy' j hj i).mpr ((xy i hi.2 j).mpr hi.1))
    exact external K _ _ _ D (sy.trans nc.symm) (rx.trans nc.symm)
      (by rwa [nc]) (by rwa [nc]) ⟨⟨bal.x.eq,low,bal.x.off⟩,bal.y,bal.z⟩

end RotaSmallExcess
