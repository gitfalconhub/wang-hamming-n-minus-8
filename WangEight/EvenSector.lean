import WangEight.EvenTable

namespace WangEight.Even

def posCount (g : Group) (x : Shape) : ℕ := (g.doubles.map (marked (fun i => orient (x i)))).count 1

def quickCaps (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) : ℕ :=
  (groups.map (fun g => quickCap b j g.singles.length (posCount g x)
    ((alternating (g.singles.map x)-h)%2))).sum

private theorem group_geometry : groups.all (fun g =>
    decide ((g.singles.length=0 ∨ g.singles.length=2 ∨ g.singles.length=4) ∧
      g.singles.length+g.doubles.length=7)) = true := by decide

theorem quickCaps_eq (b : Fin 3) (h : ℤ) (x : Shape) (j : ℕ) (hj : 1≤j) (hj' : j≤5) :
    quickCaps b h x j = caps b h x j := by
  unfold quickCaps caps
  congr 1
  apply List.map_congr_left
  intro g hg
  have geo := of_decide_eq_true (List.all_eq_true.mp group_geometry _ hg)
  let u := fun i => orient (x i)
  have hu (i) : u i=1 ∨ u i= -1 := by dsimp [u,orient]; split <;> simp
  rw [envelope_table _ _ _ _ hu]
  apply quickCap_sound _ _ _ _ _ _ hj hj' geo.1
  · have hp := (signs_perm _ (marked_unit u hu g)).length_eq
    simp only [List.length_map, canonical, List.length_append, List.length_replicate] at hp
    unfold posCount
    dsimp only [u] at hp ⊢
    omega
  · omega

def fromList : List ℤ → Shape
  | [a,c,d,e,f,g,k] => ![a,c,d,e,f,g,k]
  | _ => fun _ => 0

theorem fromList_shape (w : Shape) : fromList (shapeList w)=w := by
  funext i; fin_cases i <;> rfl

def bitRows : ℕ → List (List ℤ)
  | 0 => [[]]
  | n+1 => ((bitRows n).map (0::·)) ++ ((bitRows n).map (1::·))

theorem mod_in_bits (v : List ℤ) : (v.map (·%2))∈bitRows v.length := by
  induction v with
  | nil => simp [bitRows]
  | cons w ws ih =>
    by_cases he : w%2=0
    · simp [he,bitRows,ih]
    · simp [show w%2=1 by omega,bitRows,ih]

def parityShape (w : Shape) : Shape := fun i=>w i%2

theorem list_mod_shape (w : Shape) :
    (shapeList w).map (·%2)=shapeList (parityShape w) := rfl

theorem decode_parities (w : Shape) (z : ℤ) :
    (∀ i, decodeX w z i%2=decodeX (parityShape w) z i%2) ∧
      decodeH w%2=decodeH (parityShape w)%2 := by
  constructor
  · intro i
    fin_cases i <;> simp [decodeX,WangEight.Odd.decodeX,parityShape] <;> omega
  · simp [decodeH,WangEight.Odd.decodeH,parityShape]
    omega

theorem decoded_caps (b : Fin 3) (w : Shape) (z : ℤ) (j : ℕ) :
    caps b (decodeH w) (decodeX w z) j =
      caps b (decodeH (parityShape w)) (decodeX (parityShape w) z) j := by
  obtain ⟨hx,hh⟩ := decode_parities w z
  exact caps_congr b _ _ _ _ _ hx hh

def referenceCount (b : Fin 3) (j : ℕ) : ℕ :=
  (Nat.choose 7 j)*supportHits b 0 (List.replicate j 0)

def sectorLower (b : Fin 3) (row : List ℤ) (z : ℤ) (j : ℕ) : ℤ :=
  let w:=fromList row
  (referenceCount b j:ℤ)-quickCaps b (decodeH w) (decodeX w z) j

end WangEight.Even
