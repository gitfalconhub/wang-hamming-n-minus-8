import WangEight.EvenTotals
import WangEight.OddLarge

namespace WangEight.Odd
open Finset

theorem outside_nonneg (b : Fin 3) (h : ℤ) (xs : List ℤ)
    (hj : xs.length=0 ∨ 6<xs.length) : 0 ≤ supportDeficit b h xs := by
  rcases hj with hj|hj
  · obtain rfl := List.length_eq_zero_iff.mp hj
    unfold supportDeficit supportHits
    simp only [List.length_nil,List.replicate_zero,patternHits, hit]
    fin_cases b <;> simp <;> split <;> omega
  · unfold supportDeficit supportHits
    rw [patternHits_too_many _ _ _ _ _ _ _ (by simpa using hj),
      patternHits_too_many _ _ _ _ _ _ _ (by simpa using hj)]
    simp

theorem sorted_deficits {α : Type*} [LinearOrder α] (b : Fin 3) (h : ℤ)
    (S : Finset α) (x : α → ℤ) (j : ℕ) :
    signedDeficit b h ((S.sort (·≤·)).map x) j =
      ∑ T ∈ S.powersetCard j, supportDeficit b h ((T.sort (·≤·)).map x) := by
  simpa only [signedDeficit,Even.sublistsLen_map_eq,List.map_map,Function.comp_def] using
    Even.sorted_subsets_sum S j (fun t => supportDeficit b h (t.map x))

theorem of_local (b : Fin 3) (h : ℤ) (xs : List ℤ) (hx : 7≤xs.length)
    (hl : ∀ ys ∈ xs.sublistsLen 7, 0 ≤ localMargin b h ys xs.length) :
    0 ≤ ∑ j ∈ Icc 1 6, signedDeficit b h xs j := by
  let S : Finset (Fin xs.length) := univ
  have hg : 0 ≤ ∑ j ∈ Icc 1 6, ∑ T ∈ S.powersetCard j,
      supportDeficit b h ((T.sort (·≤·)).map xs.get) := by
    apply WangEight.global_nonneg_of_seven S (by simpa [S] using hx)
    intro T hT
    have hem : (T.sort (·≤·)).map xs.get ∈ xs.sublistsLen 7 := by
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hT
      apply List.mem_sublistsLen.mpr
      refine ⟨?_,by simp [hcard]⟩
      have sub : (T.sort (·≤·)).Sublist (S.sort (·≤·)) := by
        let l := (S.sort (·≤·)).filter (· ∈ T)
        have hlset : l.toFinset = T := by ext i; simp [l,S]
        have hls : l.Sublist (S.sort (·≤·)) := List.filter_sublist
        have hsort := (List.toFinset_sort _ (List.Nodup.sublist hls (S.sort_nodup _))).2
          (List.Pairwise.sublist hls (S.pairwise_sort _))
        rw [←hlset,hsort]
        exact hls
      have e := sub.map xs.get
      simpa only [S,Fin.sort_univ,←List.ofFn_eq_map,List.ofFn_get] using e
    have row := hl _ hem
    rw [localMargin_eq_sum] at row
    simpa only [sorted_deficits,S,card_univ,Fintype.card_fin] using row
  simp_rw [←sorted_deficits] at hg
  simpa only [S,Fin.sort_univ,←List.ofFn_eq_map,List.ofFn_get] using hg

private theorem reference_sum (b : Fin 3) (xs : List ℤ) :
    (xs.sublists.map (fun ys => supportHits b 0 (List.replicate ys.length 0))).sum =
    ((List.replicate xs.length (0:ℤ)).sublists.map (supportHits b 0)).sum := by
  rw [Even.sum_by_size, Even.sum_by_size, List.length_replicate]
  congr 1
  apply List.map_congr_left
  intro j _
  trans (xs.length.choose j) • supportHits b 0 (List.replicate j 0)
  · have H : ((xs.sublistsLen j).map
        (fun ys => supportHits b 0 (List.replicate ys.length 0))) =
        (xs.sublistsLen j).map (fun _ => supportHits b 0 (List.replicate j 0)) :=
      List.map_congr_left (fun _ hy => by rw [List.length_of_sublistsLen hy])
    rw [H,List.map_const',List.sum_replicate,List.length_sublistsLen]
  · symm
    let ys := List.replicate xs.length (0:ℤ)
    have H : (ys.sublistsLen j).map (supportHits b 0) =
        (ys.sublistsLen j).map (fun _ => supportHits b 0 (List.replicate j 0)) := by
      apply List.map_congr_left
      intro zs hz
      obtain ⟨sub,len⟩ := List.mem_sublistsLen.mp hz
      rw [List.eq_replicate_iff.mpr ⟨len, fun a ha => List.eq_of_mem_replicate (sub.subset ha)⟩]
    change ((ys.sublistsLen j).map (supportHits b 0)).sum = _
    rw [H,List.map_const',List.sum_replicate,List.length_sublistsLen]
    simp [ys]

theorem supports_of_margins (b : Fin 3) (h : ℤ) (xs : List ℤ) (hx : 7≤xs.length)
    (hl : ∀ ys ∈ xs.sublistsLen 7, 0 ≤ localMargin b h ys xs.length) :
    (xs.sublists.map (supportHits b h)).sum ≤
    ((List.replicate xs.length (0:ℤ)).sublists.map (supportHits b 0)).sum := by
  have hp : 0 ≤ (xs.sublists.map (supportDeficit b h)).sum := by
    rw [Even.sum_by_size]
    change 0 ≤ ((List.range (xs.length+1)).map (signedDeficit b h xs)).sum
    rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
    have sub : Icc 1 6 ⊆ range (xs.length+1) := by
      intro j hj
      obtain ⟨_,hu⟩ := mem_Icc.mp hj
      exact mem_range.mpr (by omega)
    apply (of_local b h xs hx hl).trans (sum_le_sum_of_subset_of_nonneg sub ?_)
    intro j _ hj
    apply List.sum_nonneg
    intro v hv
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hv
    apply outside_nonneg
    rw [List.length_of_sublistsLen hy]
    simp only [mem_Icc,not_and] at hj
    omega
  rw [←reference_sum]
  have sums (l : List (List ℤ)) (f g : List ℤ → ℕ) :
      (l.map (fun z => (f z : ℤ)-(g z : ℤ))).sum = ((l.map f).sum : ℤ)-((l.map g).sum : ℤ) := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]; ring
  unfold supportDeficit at hp
  rw [sums xs.sublists (fun ys => supportHits b 0 (List.replicate ys.length 0)) (supportHits b h)] at hp
  exact_mod_cast sub_nonneg.mp hp

end WangEight.Odd
