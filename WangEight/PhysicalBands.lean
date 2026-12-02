import WangEight.PhysicalWords
import WangEight.WordTheorems

/-! Physical hypotheses can be applied after forming the prefix walk of the
actual center. Every positional seven-subset inherits the same budget. -/
namespace WangEight.Physical
open WangEight.Words WangEight.Prefix WangEight.Endpoints

theorem selected_sublist (xs : List ℤ) (t : Finset (Fin xs.length)) :
    ((t.sort (·≤·)).map xs.get).Sublist xs := by
  let u : Finset (Fin xs.length) := Finset.univ
  let ys := (u.sort (·≤·)).filter (·∈t)
  have hy : ys.toFinset=t := by ext i; simp [ys,u]
  have hp : ys.toFinset.sort (·≤·) = ys :=
    (List.toFinset_sort _ (List.Nodup.filter _ (u.sort_nodup _))).2
      (List.Pairwise.sublist List.filter_sublist (u.pairwise_sort _))
  rw [hy] at hp
  have su : (t.sort (·≤·)).Sublist (u.sort (·≤·)) := by rw [hp]; exact List.filter_sublist
  have hm := su.map xs.get
  simpa only [u,Fin.sort_univ,←List.ofFn_eq_map,List.ofFn_get] using hm

theorem Walk.selected {m a h xs} (w : Walk m a h xs) (t : Finset (Fin xs.length)) :
    Walk m a h ((t.sort (·≤·)).map xs.get) := w.sublist (selected_sublist xs t)

private theorem scan_middle {n d : ℕ} (hd : 2*d+2≤n) (y : Word n) :
    middle d y = 2*scan (accept (n-2*d-2)) (heights (spins y) 0) 0 (-1) (-total y) := by
  cases n with
  | zero => omega
  | succ n => exact middle_eq_scan hd y

theorem even_band {m : ℕ} (hm : 3≤m) (b : Fin 3) (y : Word (2*m))
    (profiles : ∀ (h : ℤ) (xs : List ℤ), 0≤h → xs.length=m → Walk m 0 h xs →
      (xs.sublists.map (Even.supportHits b h)).sum ≤
      ((List.replicate m (0:ℤ)).sublists.map (Even.supportHits b 0)).sum) :
    middle (m-1-b.val) y ≤ middle (m-1-b.val) (alternating (2*m)) := by
  have hb := b.isLt
  have hd : 2*(m-1-b.val)+2 ≤ 2*m := by omega
  have hw : 2*m - 2*(m-1-b.val)-2=2*b.val := by omega
  obtain ⟨v,same,pos⟩ : ∃ v : Word (2*m), (∀ d, middle d v=middle d y) ∧ 0≤total v := by
    by_cases hp : 0≤total y
    · exact ⟨y,fun _ => rfl,hp⟩
    · refine ⟨opposite y, fun d => Normalization.middle_opposite d y, ?_⟩
      change 0 ≤ Normalization.totalSpin (opposite y)
      rw [Normalization.total_opposite]
      change 0 ≤ -total y
      omega
  obtain ⟨h,xs,hx,ht,he,hwalk⟩ := even_word_walk m v
  obtain ⟨hrt,hre⟩ := reference_even m
  rw [←same,scan_middle hd v,scan_middle hd,hw,he,ht,hre,hrt]
  rw [show -(2*h) = -2*h by ring,even_scan]
  rw [show -(0:ℤ) = -2*0 by ring,even_scan]
  exact Nat.mul_le_mul_left _ (profiles h xs (by omega) hx hwalk)

theorem odd_band {m : ℕ} (hm : 3≤m) (b : Fin 3) (y : Word (2*m+1))
    (profiles : ∀ (h : ℤ) (xs : List ℤ), 0≤h → xs.length=m → Walk m 0 h xs →
      (xs.sublists.map (Odd.supportHits b h)).sum ≤
      ((List.replicate m (0:ℤ)).sublists.map (Odd.supportHits b 0)).sum) :
    middle (m-1-b.val) y ≤ middle (m-1-b.val) (alternating (2*m+1)) := by
  have hb := b.isLt
  have hd : 2*(m-1-b.val)+2 ≤ 2*m+1 := by omega
  have hw : 2*m+1 - 2*(m-1-b.val)-2=2*b.val+1 := by omega
  obtain ⟨z,same,hpos,last⟩ := Normalization.odd_normalize m y
  obtain ⟨h,xs,hh,hx,ht,he,hwalk⟩ := odd_word_walk m z hpos last
  obtain ⟨hrt,hre⟩ := reference_odd m
  rw [←same,scan_middle hd z,scan_middle hd,hw,he,ht,hre,hrt,odd_scan]
  have ref := odd_scan b 0 (List.replicate m 0)
  simp only [mul_zero,zero_add] at ref
  rw [ref]
  exact Nat.mul_le_mul_left _ (profiles h xs hh hx hwalk)

end WangEight.Physical
