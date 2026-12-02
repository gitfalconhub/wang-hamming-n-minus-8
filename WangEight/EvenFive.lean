import WangEight.EvenScoring
import WangEight.EvenFinite

namespace WangEight.Even

/-- Four independent signs, evaluated at an even offset. -/
def hit4 (b : Fin 3) (w : ℤ) : ℕ :=
  match b.val, w.natAbs with
  | 0,0 => 6 | 0,1 => 4 | 0,2 => 1
  | 1,0 => 14 | 1,1 => 11 | 1,2 => 5 | 1,3 => 1
  | 2,0 => 16 | 2,1 => 15 | 2,2 => 11 | 2,3 => 5 | 2,4 => 1
  | _,_ => 0

theorem hit4_eq (b : Fin 3) (w : ℤ) : hit4 b w=freeSigns b 4 (2*w) := by
  have hb := b.isLt
  by_cases hw : -4≤w ∧ w≤4
  · obtain ⟨hl,hu⟩ := hw; interval_cases w <;> fin_cases b <;> decide
  · rw [freeSigns_vanish b 4 (2*w) (by omega)]
    have hn : 4<w.natAbs := by omega
    unfold hit4
    generalize w.natAbs=q at hn ⊢
    obtain ⟨t,ht⟩ : ∃ t : ℕ, q=t+5 := ⟨q-5,by omega⟩
    rw [ht]; fin_cases b <;> rfl

def fiveHits (b : Fin 3) (h : ℤ) : List ℤ → ℕ
  | [a,c,d,e,f] =>
    hit4 b (-c+d-e+f-h+orient a) +
    hit4 b (-a+d-e+f-h-orient c) +
    hit4 b (-a+c-e+f-h+orient d) +
    hit4 b (-a+c-d+f-h-orient e) +
    hit4 b (-a+c-d+e-h+orient f)
  | _ => 0

theorem five_eq (b : Fin 3) (h : ℤ) (l : List ℤ) (hl : l.length=5) :
    supportHits b h l = fiveHits b h l := by
  obtain ⟨a,t,rfl⟩ := List.exists_cons_of_length_pos (l:=l) (by omega)
  obtain ⟨c,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hl; omega)
  obtain ⟨d,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hl; omega)
  obtain ⟨e,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hl; omega)
  obtain ⟨f,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hl; omega)
  have ht : t=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hl; omega)
  subst t
  rw [supportHits_eq_raw]
  norm_num [raw,phase,fiveHits,hit4_eq]
  ring_nf

def fastD5 (b : Fin 3) (h : ℤ) (xs : List ℤ) : ℤ :=
  (xs.length.choose 5 : ℤ) * fiveHits b 0 [0,0,0,0,0] -
    (((xs.sublistsLen 5).map (fiveHits b h)).sum : ℕ)

theorem fastD5_eq (b : Fin 3) (h : ℤ) (xs : List ℤ) :
    fastD5 b h xs = signedDeficit b h xs 5 := by
  unfold fastD5 signedDeficit
  symm
  let l := xs.sublistsLen 5
  have step := List.map_congr_left (l:=l) (f:=supportDeficit b h)
    (g:=fun ys => (fiveHits b 0 [0,0,0,0,0] : ℤ) - fiveHits b h ys) (by
      intro ys hy
      have hlen := List.length_of_sublistsLen hy
      rw [supportDeficit,hlen,five_eq b h ys hlen,five_eq b 0 _ (by simp)]
      rfl)
  rw [show xs.sublistsLen 5=l by rfl,step]
  have tsum {l : List (List ℤ)} (c : ℤ) :
      (l.map (fun ys => c-(fiveHits b h ys : ℤ))).sum =
        (l.length : ℤ)*c-((l.map (fiveHits b h)).sum : ℕ) := by
    induction l with
    | nil => simp
    | cons y ys ih => simp [ih]; ring
  rw [tsum]
  simp [l,List.length_sublistsLen]

end WangEight.Even
