import WangEight.PhysicalShape
import WangEight.PhysicalBands

namespace WangEight.Physical
open WangEight.Words

theorem exists_shape (ys : List ℤ) (hlen : ys.length=7) : ∃ x : WangEight.Odd.Shape,
    WangEight.Odd.shapeList x = ys := by
  obtain ⟨a,t,rfl⟩ := List.exists_cons_of_length_pos (l:=ys) (by omega)
  obtain ⟨b,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hlen; omega)
  obtain ⟨c,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hlen; omega)
  obtain ⟨d,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hlen; omega)
  obtain ⟨e,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hlen; omega)
  obtain ⟨f,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hlen; omega)
  obtain ⟨g,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hlen; omega)
  obtain rfl : t=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hlen; omega)
  exact ⟨![a,b,c,d,e,f,g],rfl⟩

/-- The checker uses these inequalities to prune the finite seven-tuples.
The anchored condition retains the absolute translation at odd length. -/
structure Limits (m : ℕ) (h : ℤ) (x : WangEight.Odd.Shape) : Prop where
  positiveOrientation : 0 ≤ h
  terminal : |h| ≤ m
  anchored : anchoredCost x h ≤ m
  cyclic : cyclicCost x h ≤ m
  offsets : ∀ i, |WangEight.Odd.omitOffsets x h i|+3 ≤ m
  variation : Physical.variation (WangEight.Odd.omitOffsets x h) ≤ 2*(m:ℤ)+7

theorem Walk.limits {m h} {x : WangEight.Odd.Shape} (w : Walk m 0 h (WangEight.Odd.shapeList x))
    (hh : 0≤h) : Limits m h x :=
  ⟨hh,w.total_bound,w.anchored_bound,w.cyclic_bound,w.offset_bound,w.variation_bound⟩

private theorem sums_sub {α : Type*} (xs : List α) (f g : α → ℕ) :
    (xs.map (fun z => (f z : ℤ)-(g z : ℤ))).sum = ((xs.map f).sum : ℤ)-((xs.map g).sum : ℤ) := by
  induction xs with
  | nil => simp
  | cons a l ih => simp [ih]; ring

/-- A finite row checker for all shapes satisfying the numeric physical bounds
suffices for the entire even word band at this length. -/
theorem even_band_of_local {m : ℕ} (hm : 7≤m) (b : Fin 3) (y : Word (2*m))
    (cert : ∀ h x, Limits m h x → 0≤Even.localMargin b h (WangEight.Odd.shapeList x) m) :
    middle (m-1-b.val) y ≤ middle (m-1-b.val) (alternating (2*m)) := by
  apply even_band (by omega)
  intro h xs hp hx w
  let U : Finset (Fin xs.length) := Finset.univ
  have cap : 7≤U.card := by simpa [U,hx] using hm
  have hc := Even.global_of_local b h U xs.get cap (by
    intro t ht
    obtain ⟨_,len⟩ := Finset.mem_powersetCard.mp ht
    obtain ⟨x,xe⟩ := exists_shape ((t.sort (·≤·)).map xs.get) (by simp [len])
    have sel := w.selected t
    rw [←xe] at sel ⊢
    simpa [U,hx] using cert h x (sel.limits hp))
  rw [show U=Finset.univ by rfl, Fin.sort_univ,←List.ofFn_eq_map,List.ofFn_get] at hc
  have H := Even.main_sum_nonneg b h xs hc (by omega)
  rw [←hx,←Even.reference_total]
  unfold Even.supportDeficit at H
  rw [sums_sub] at H
  exact_mod_cast sub_nonneg.mp H

end WangEight.Physical
