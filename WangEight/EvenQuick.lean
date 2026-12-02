import WangEight.EvenShards
namespace WangEight.Even

/-- Exact six-single deficits indexed by absolute height. -/
def tableCost (b : Fin 3) (w : ℤ) : ℤ :=
  match b.val,w.natAbs with
  | _,0 => 0
  | 0,1 => 5 | 0,2 => 14 | 0,3 => 19 | 0,_ => 20
  | 1,1 => 9 | 1,2 => 28 | 1,3 => 43 | 1,4 => 49 | 1,_ => 50
  | _,1 => 5 | _,2 => 20 | _,3 => 40 | _,4 => 55 | _,5 => 61 | _,_ => 62

theorem tableCost_eq (b : Fin 3) (w : ℤ) : tableCost b w=singleCost b w := by
  have hb := b.isLt
  by_cases hw : -5≤w ∧ w≤5
  · obtain ⟨hl,hu⟩ := hw; interval_cases w <;> fin_cases b <;> decide
  · have h := freeSigns_vanish b 6 (2*w) (by omega)
    simp only [singleCost,h,Nat.cast_zero,sub_zero]
    have hn : 5<w.natAbs := by omega
    unfold tableCost
    generalize w.natAbs=q at hn ⊢
    obtain ⟨t,ht⟩ : ∃ t : ℕ, q=t+6 := ⟨q-6,by omega⟩
    rw [ht]; fin_cases b <;> rfl

def hit2 (b : Fin 3) (w : ℤ) : ℕ :=
  match b.val,w.natAbs with
  | 0,0 => 2 | 0,1 => 1
  | 1,0 => 4 | 1,1 => 3 | 1,2 => 1
  | 2,0 => 4 | 2,1 => 4 | 2,2 => 3 | 2,3 => 1
  | _,_ => 0

theorem hit2_eq (b : Fin 3) (w : ℤ) : hit2 b w=freeSigns b 2 (2*w) := by
  have hb := b.isLt
  by_cases hw : -3≤w ∧ w≤3
  · obtain ⟨hl,hu⟩ := hw; interval_cases w <;> fin_cases b <;> decide
  · rw [freeSigns_vanish b 2 (2*w) (by omega)]
    have hn : 3<w.natAbs := by omega
    unfold hit2
    generalize w.natAbs=q at hn ⊢
    obtain ⟨t,ht⟩ : ∃ t : ℕ, q=t+4 := ⟨q-4,by omega⟩
    rw [ht]; fin_cases b <;> rfl

def fourHits (b : Fin 3) (h : ℤ) : List ℤ → ℕ
  | [a,c,d,e] =>
    hit4 b (-h-a+c-d+e) +
    hit2 b (-h-a+c+orient d+orient e) +
    hit2 b (-h-a-orient c+d+orient e) +
    hit2 b (-h-a-orient c-orient d+e) +
    hit2 b (-h+orient a-c+d+orient e) +
    hit2 b (-h+orient a-c-orient d+e) +
    hit2 b (-h+orient a+orient c-d+e)
  | _ => 0

theorem four_eq (b : Fin 3) (h : ℤ) (l : List ℤ) (hl : l.length=4) :
    supportHits b h l = fourHits b h l := by
  obtain ⟨a,t,rfl⟩ := List.exists_cons_of_length_pos (l:=l) (by omega)
  obtain ⟨c,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hl; omega)
  obtain ⟨d,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hl; omega)
  obtain ⟨e,t,rfl⟩ := List.exists_cons_of_length_pos (l:=t) (by simp only [List.length_cons] at hl; omega)
  have ht : t=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hl; omega)
  subst t
  rw [supportHits_eq_raw]
  norm_num [raw,phase,fourHits,hit2_eq,hit4_eq]
  ring_nf

def fastD4 (b : Fin 3) (h : ℤ) (xs : List ℤ) : ℤ :=
  (xs.length.choose 4 : ℤ) * fourHits b 0 [0,0,0,0] -
    (((xs.sublistsLen 4).map (fourHits b h)).sum : ℕ)

theorem fastD4_eq (b : Fin 3) (h : ℤ) (xs : List ℤ) :
    fastD4 b h xs = signedDeficit b h xs 4 := by
  unfold fastD4 signedDeficit
  symm
  let l := xs.sublistsLen 4
  have step := List.map_congr_left (l:=l) (f:=supportDeficit b h)
    (g:=fun ys => (fourHits b 0 [0,0,0,0] : ℤ) - fourHits b h ys) (by
      intro ys hy
      have hlen := List.length_of_sublistsLen hy
      rw [supportDeficit,hlen,four_eq b h ys hlen,four_eq b 0 _ (by simp)]
      rfl)
  rw [show xs.sublistsLen 4=l by rfl,step]
  have tsum {l : List (List ℤ)} (c : ℤ) :
      (l.map (fun ys => c-(fourHits b h ys : ℤ))).sum =
        (l.length : ℤ)*c-((l.map (fourHits b h)).sum : ℕ) := by
    induction l with
    | nil => simp
    | cons y ys ih => simp [ih]; ring
  rw [tsum]
  simp [l,List.length_sublistsLen]

def quickFinish (b : Fin 3) (m : ℕ) (lo : ℕ→ℤ) (base e : ℤ) (ws : List ℤ) (loss : ℤ) : Bool :=
  if loss=0 then true else
    let w := fromList ws
    let h := decodeH w
    let xs := shapeList (decodeX w e)
    let margin := base+weight m 6*loss + weight m 5*(fastD5 b h xs - lo 5)
    if 0≤margin then true else decide (0≤margin+weight m 4*(fastD4 b h xs - lo 4))

theorem quickFinish_eq (b : Fin 3) (m : ℕ) (lo : ℕ→ℤ) (base e : ℤ) (ws : List ℤ) (loss : ℤ) :
    quickFinish b m lo base e ws loss=finish b m lo base e ws loss := by simp [quickFinish,finish,fastD4_eq]

def quickReplay (b : Fin 3) (m : ℕ) (lo : ℕ→ℤ) (base e : ℤ) : List ℤ → List ℤ → ℤ → Bool
  | [],rev,loss =>
    if 0≤base+weight m 6*loss then true else quickFinish b m lo base e rev.reverse loss
  | p::ps,rev,loss =>
    if 0≤base+weight m 6*(loss+leastSum b (p::ps)) then true
    else (options m p).all (fun w => quickReplay b m lo base e ps (w::rev) (loss+tableCost b w))

theorem quickReplay_eq (b : Fin 3) (m : ℕ) (lo : ℕ→ℤ) (base e : ℤ) (ps rev : List ℤ) (loss : ℤ) :
    quickReplay b m lo base e ps rev loss=replay b m lo base e ps rev loss := by
  induction ps generalizing rev loss with
  | nil => simp [quickReplay,replay,quickFinish_eq]
  | cons p ps ih => simp [quickReplay,replay,ih,tableCost_eq]

def quickSlice (b : Fin 3) (m : ℕ) (p : List ℤ) : Bool :=
  (bitRows 4).all (fun suf => ([0,1]:List ℤ).all (fun e=>
    let r:=p++suf
    let lo:=cached b r e
    quickReplay b m lo (rough m lo) e r [] 0))

theorem slice_eq_quick (b : Fin 3) (m : ℕ) (p : List ℤ) : slice b m p=quickSlice b m p := by
  simp [slice,sector,quickSlice,quickReplay_eq]

end WangEight.Even
