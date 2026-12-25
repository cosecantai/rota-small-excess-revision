module
public import BKLOT.Reserve

@[expose] public section
namespace RotaSmallExcess.Quota
open Finset BKLO.Bern
open scoped Classical

/-- A common sparse reserve of cells. The tests may include the
neighbourhood of each row or column in every label's regular factor. -/
theorem cellSample {ρ δ : ℝ} (rp : 0 ≤ ρ) (ru : ρ ≤ 1) (dp : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ {V I : Type} [Fintype V] [DecidableEq V]
      [Fintype I] (T : I → Finset V), Fintype.card I ≤ 4*n^2 →
      (∀ i, (T i).card ≤ n) →
      ∃ R : Finset V, ∀ i, |(((T i ∩ R).card:ℝ) - ρ*(T i).card)| ≤ δ*n := by
  obtain ⟨N,lim⟩ := exists_nat_gt (600 * 16^5 * 2 / (2*δ)^10)
  refine ⟨N+1,?_⟩
  intro n hn V I _ _ _ T size small
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have np' : 0 < (n:ℝ) := by linarith
  let U := (univ : Finset V)
  let dev (i : I) (R : Finset V) := ((T i ∩ R).card:ℝ) - ρ*(T i).card
  let high i := U.powerset.filter (fun R => δ*n ≤ dev i R)
  let low i := U.powerset.filter (fun R => dev i R ≤ -(δ*n))
  let bad i := high i ∪ low i
  let b := fun v : V => ({v} : Finset V)
  have sub (i : I) : ∀ z ∈ T i, b z ⊆ U := fun _ _ => subset_univ _
  have dis (i : I) : ∀ z ∈ T i, ∀ y ∈ T i, z ≠ y → Disjoint (b z) (b y) := by
    intro z _ y _ ne
    simp [b,ne]
  have diff (i : I) (R : Finset V) :
      dev i R = (blockCount (T i) b R : ℝ) - blockMean ρ (T i) b := by
    simp [dev,blockCount,blockMean,b,filter_mem_eq_inter,mul_comm]
  let E := Real.exp (-((δ*n)^2/(4*n)))
  have wtpos := wt_nonneg rp ru U
  have test (i : I) : ∑ R ∈ bad i, wt ρ U R ≤ 2*E := by
    have small' : ((T i).card:ℝ) ≤ n := by exact_mod_cast small i
    have a : ∑ R ∈ high i, wt ρ U R ≤ E := by
      apply tail_upper ρ rp ru (sub i) (dis i) np' small' (mul_pos dp np') (filter_subset _ _)
      intro R hR
      have h : δ*n ≤ dev i R := (mem_filter.mp hR).2
      rw [diff] at h
      linarith
    have c : ∑ R ∈ low i, wt ρ U R ≤ E := by
      apply tail_lower ρ rp ru (sub i) (dis i) np' small' (mul_pos dp np') (filter_subset _ _)
      intro R hR
      have h : dev i R ≤ -(δ*n) := (mem_filter.mp hR).2
      rw [diff] at h
      linarith
    exact (BKLOT.sum_union_le_real' _ _ _ wtpos).trans (by linarith)
  have allSub : univ.biUnion bad ⊆ U.powerset := by
    intro R hR
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hR
    exact (union_subset (filter_subset _ _) (filter_subset _ _) : bad i ⊆ U.powerset) hi
  have rare : ∑ R ∈ univ.biUnion bad, wt ρ U R < 1 := by
    have smallE : 5 * 2 * (n:ℝ)^4 * E < 1 := by
      have eq : (δ*n)^2 / (4*(n:ℝ)) = (2*δ)^2*n/16 := by field_simp;ring
      unfold E
      rw [eq]
      exact BKLOT.poly_lt_exp5 (by positivity) (by norm_num)
        (lim.trans_le (by exact_mod_cast (show N ≤ n by omega)))
    apply lt_of_le_of_lt (BKLOT.sum_biUnion_le_real' univ bad _ wtpos)
    apply lt_of_le_of_lt (sum_le_sum (fun i _ => test i))
    rw [sum_const,nsmul_eq_mul,card_univ]
    have sz : (Fintype.card I:ℝ) ≤ 4*(n:ℝ)^2 := by exact_mod_cast size
    have sz' : (Fintype.card I:ℝ) * 2 ≤ 5*2*(n:ℝ)^4 := by
      nlinarith only [sz,sq_nonneg (n:ℝ),show (n:ℝ)^2 ≤ (n:ℝ)^4 by
        exact pow_le_pow_right₀ np (by decide)]
    rw [← mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right sz' (Real.exp_pos _).le) smallE
  obtain ⟨R,hR,good⟩ := exists_of_sum_lt_one U allSub rare
  refine ⟨R,?_⟩
  intro i
  have h : R ∉ bad i := fun h => good (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
  have hu : ¬ δ*n ≤ dev i R := fun hu => h (mem_union.mpr (.inl (mem_filter.mpr
    ⟨mem_powerset.mpr hR,hu⟩)))
  have hl : ¬ dev i R ≤ -(δ*n) := fun hl => h (mem_union.mpr (.inr (mem_filter.mpr
    ⟨mem_powerset.mpr hR,hl⟩)))
  exact abs_le.mpr ⟨(lt_of_not_ge hl).le,(lt_of_not_ge hu).le⟩

end RotaSmallExcess.Quota
