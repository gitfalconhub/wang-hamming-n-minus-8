import WangEight.EvenReplay
import WangEight.EvenRegroup

namespace WangEight.Even

theorem signed_eq_ref_sub_mass (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) :
    signedDeficit b h (shapeList x) j=(referenceCount b j:ℤ)-mass b h x j := by
  let l := (shapeList x).sublistsLen j
  have point : l.map (supportDeficit b h) = l.map
      (fun v => (supportHits b 0 (List.replicate j 0):ℤ) - supportHits b h v) :=
    List.map_congr_left (fun _ hv => by rw [supportDeficit,List.length_of_sublistsLen hv])
  have sum_aux (t : List (List ℤ)) (c : ℤ) :
      (t.map (fun v => c-(supportHits b h v:ℤ))).sum =
      (t.length:ℤ)*c-((t.map (supportHits b h)).sum:ℤ) := by
    induction t with
    | nil => simp
    | cons v vs ih => simp [ih]; ring
  change (l.map (supportDeficit b h)).sum=_
  rw [point,sum_aux]
  simp [referenceCount,l,mass,List.length_sublistsLen,shapeList,WangEight.Odd.shapeList]

theorem lower_at (b : Fin 3) (w : Shape) (e : ℤ) (j : ℕ) (hj : 1≤j) (hj' : j≤5)
    (he : e=0 ∨ e=1) (cache : cacheTest b j=true) :
    cached b (shapeList (parityShape w)) e j ≤
      signedDeficit b (decodeH w) (shapeList (decodeX w e)) j := by
  rw [cache_use b j cache w e he,sectorLower,fromList_shape,quickCaps_eq _ _ _ _ hj hj',
    ←decoded_caps b w e j,signed_eq_ref_sub_mass,mass_grouped b _ _ _ hj hj']
  have h := groupValues_le_caps b (decodeH w) (decodeX w e) j hj'
  omega

theorem costSum_offsets (b : Fin 3) (x : Shape) (h : ℤ) :
    costSum b (shapeList (offsets x h))=signedDeficit b h (shapeList x) 6 := by
  rw [top_shape]
  simp [costSum,shapeList,WangEight.Odd.shapeList,Fin.sum_univ_succ]

private theorem weight_nonneg (m j : ℕ) : 0≤weight m j := by unfold weight;positivity

/-- Core soundness of the finite verifier. The center enters through the
universal geometric bound on its seven six-support offsets. -/
theorem verified_length (b : Fin 3) (m : ℕ) (cert : checkLength b m=true)
    (cache : ∀ j, 1≤j → j≤5 → cacheTest b j=true) (h : ℤ) (x : Shape)
    (box : ∀ i, |offsets x h i|+3≤(m:ℤ)) : 0≤localMargin b h (shapeList x) m := by
  let w := offsets x h
  let ws := shapeList w
  let e := x 0%2
  let r := shapeList (parityShape w)
  let lo := cached b r e
  let d := signedDeficit b h (shapeList x)
  have he : e=0 ∨ e=1 := by dsimp [e];omega
  have rmem : r∈bitRows 7 := by
    have H := mod_in_bits (shapeList w)
    rwa [list_mod_shape] at H
  have ok := List.all_eq_true.mp (List.all_eq_true.mp cert r rmem) e (by rcases he with h|h <;> simp [h])
  have bbox (v : ℤ) (hv : v∈ws) : |v|+3≤(m:ℤ) := by
    change v∈[w 0,w 1,w 2,w 3,w 4,w 5,w 6] at hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with h|h|h|h|h|h|h <;> subst v <;> apply box
  have num := replay_sound b m lo (rough m lo) e ws [] 0 bbox (by
    simpa only [ws,list_mod_shape,sector] using ok)
  have dc (j : ℕ) : d j=signedDeficit b (decodeH w) (shapeList (decodeX w e)) j :=
    deficit_decoded b h x j
  have lower (j : ℕ) (hj : 1≤j) (hj' : j≤5) : lo j ≤ d j := by
    rw [dc j]
    exact lower_at b w e j hj hj' he (cache j hj hj')
  have lc : costSum b ws = d 6 := costSum_offsets b x h
  simp only [List.reverse_nil,List.nil_append,zero_add,lc] at num
  change 0≤weightedSum m d
  have cmp (a₁ a₂ a₃ a₄ a₅ : ℤ) (h₁ : a₁≤d 1) (h₂ : a₂≤d 2) (h₃ : a₃≤d 3)
      (h₄ : a₄≤d 4) (h₅ : a₅≤d 5) :
      weight m 1*a₁+weight m 2*a₂+weight m 3*a₃+weight m 4*a₄+
        weight m 5*a₅+weight m 6*d 6 ≤ weightedSum m d := by
    unfold weightedSum
    gcongr <;> first | assumption | exact weight_nonneg _ _
  have lo1 := lower 1 (by decide) (by decide)
  have lo2 := lower 2 (by decide) (by decide)
  have lo3 := lower 3 (by decide) (by decide)
  have lo4 := lower 4 (by decide) (by decide)
  have lo5 := lower 5 (by decide) (by decide)
  rcases num with coarse|extra
  · exact coarse.trans (cmp _ _ _ _ _ lo1 lo2 lo3 lo4 lo5)
  · by_cases h0 : d 6=0
    · have all (j) : d j=0 := fixed_zero b h (shapeList x) rfl h0 j
      simp [weightedSum,all]
    · have fh : fromList ws=w := fromList_shape w
      simp only [finish,if_neg h0,fh,fastD5_eq,←dc 5,←dc 4] at extra
      unfold rough at extra
      split at extra
      · rename_i hn
        have e5 := cmp _ _ _ _ _ lo1 lo2 lo3 lo4 (le_refl (d 5))
        linarith only [e5,hn]
      · have hn := of_decide_eq_true extra
        have e4 := cmp _ _ _ _ _ lo1 lo2 lo3 (le_refl (d 4)) (le_refl (d 5))
        linarith only [e4,hn]

end WangEight.Even
