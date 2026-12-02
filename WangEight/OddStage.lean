import WangEight.OddStageDefs
import WangEight.OddParityBounds

namespace WangEight.Odd

theorem decode_parity (w : Shape) (e : ℤ) :
    decodeH w % 2 = decodeH (parities w) % 2 ∧
    ∀ i, decodeX w e i % 2 = decodeX (parities w) e i % 2 := by
  constructor
  · unfold decodeH parities; omega
  · intro i; fin_cases i <;> simp [decodeX,parities] <;> omega

theorem origin_parity (h : ℤ) (x : Shape) :
    ∀ i, x i % 2 = decodeX (omitOffsets x h) (x 0 % 2) i % 2 := by
  intro i
  have hv := congrFun (decodeX_omit x h) i
  fin_cases i <;> simp [decodeX] at hv ⊢ <;> omega

theorem rank_floor (b : Fin 3) {j : ℕ} (jr : j=4 ∨ j=5) (h : ℤ) (x : Shape) (tests : capChecks b) :
    cachedLower b h x j + gain b h x j ≤ signedDeficit b h (shapeList x) j := by
  have hg := group_gain_bound b h x j (by omega)
  rw [←Regroup.mass_grouped b h x j (by omega) (by omega), ←cached_eq_caps b h x j (by omega) (by omega) tests] at hg
  rw [signed_eq_ref_sub_mass b h x j (by omega)]
  unfold cachedLower
  omega

theorem stage_credit_bound (b : Fin 3) (m : ℕ) (h : ℤ) (x : Shape) (tests : capChecks b) :
    let w := omitOffsets x h
    let e := x 0%2
    let s := setup b m (parities w) e
    let y := decodeX w e
    s.credit + weight m 6*(fastTop b w) + weight m 5*rankGain b 5 s.fifth h y +
      weight m 4*rankGain b 4 s.fourth h y ≤ localMargin b h (shapeList x) m := by
  dsimp only
  let w := omitOffsets x h
  let e := x 0%2
  let p := parities w
  let y := decodeX w e
  let z := decodeX p e
  have hp := decode_parity w e
  have hh : h%2 = decodeH p%2 := (congrArg (fun u : ℤ => u%2) (decodeH_omit x h).symm).trans hp.1
  have eqlo (j : ℕ) : cachedLower b (decodeH p) z j = cachedLower b h x j := by
    unfold cachedLower
    rw [←cachedCap_congr b h (decodeH p) x z j (fun i => (origin_parity h x i).trans (hp.2 i)) hh]
  have eqgain (j : ℕ) (jr : j=4 ∨ j=5) :
      rankGain b j (prepareGain b j (decodeH p) z) h y = gain b h x j :=
    (rankGain_eq _ jr _ _ _ _ hp.2 hh).trans (gain_origin b h x j).symm
  change baseCredit m (cachedLower b (decodeH p) z) + weight m 6*(fastTop b w) +
    weight m 5*rankGain b 5 (prepareGain b 5 (decodeH p) z) h y +
    weight m 4*rankGain b 4 (prepareGain b 4 (decodeH p) z) h y ≤ _
  rw [eqgain 5 (by decide),eqgain 4 (by decide),fastTop_eq]
  unfold localMargin weightedSum baseCredit
  simp only [eqlo,signedDeficit_six]
  have wn (j : ℕ) : 0≤weight m j := Int.natCast_nonneg _
  have lower (j : ℕ) (hl : 1≤j) (hu : j≤5) := mul_le_mul_of_nonneg_left (cachedLower_le b h x j hl hu tests) (wn j)
  have h1 := lower 1 (by decide) (by decide)
  have h2 := lower 2 (by decide) (by decide)
  have h3 := lower 3 (by decide) (by decide)
  have h4 := mul_le_mul_of_nonneg_left (rank_floor b (j:=4) (by decide) h x tests) (wn 4)
  have h5 := mul_le_mul_of_nonneg_left (rank_floor b (j:=5) (by decide) h x tests) (wn 5)
  rw [mul_add] at h4 h5
  dsimp [w] at *
  omega

end WangEight.Odd
