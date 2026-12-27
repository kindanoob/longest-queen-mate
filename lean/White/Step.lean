import White.Cell
namespace QMate

/-- distances from Black's king to the right, upper, left and lower wall; 8 stands for "8 or more" -/
structure Geo where
  r : Nat
  u : Nat
  l : Nat
  d : Nat

/-- Black may step in direction i -/
def usable (g : Geo) (i : Nat) : Bool :=
  !(D1 i == 1 && g.r == 0) && !(D2 i == 1 && g.u == 0) && !(D1 i == -1 && g.l == 0) && !(D2 i == -1 && g.d == 0)

def full : Nat := mk (fun _ _ _ _ => true)
def cL : Nat := mk (fun _ _ c1 _ => decide (c1 = -8))
def cR : Nat := mk (fun _ _ c1 _ => decide (c1 = 8))
def cNL : Nat := mk (fun _ _ c1 _ => decide (c1 ≠ -8))
def cNR : Nat := mk (fun _ _ c1 _ => decide (c1 ≠ 8))
def cD : Nat := mk (fun _ _ _ c2 => decide (c2 = -8))
def cU : Nat := mk (fun _ _ _ c2 => decide (c2 = 8))
def cND : Nat := mk (fun _ _ _ c2 => decide (c2 ≠ -8))
def cNU : Nat := mk (fun _ _ _ c2 => decide (c2 ≠ 8))

/-- S(c1') for every column c1' in which the queen can be after Black's king moved by d along the first axis -/
def trX (d : Int) (S : Nat) : Nat :=
  if d = 0 then S
  else if d = 1 then (((shi S (-1)) &&& cNL) &&& (S ||| cNR)) ||| (S &&& cL)
  else (((shi S 1) &&& cNR) &&& (S ||| cNL)) ||| (S &&& cR)
def trY (d : Int) (S : Nat) : Nat :=
  if d = 0 then S
  else if d = 1 then (((shi S (-17)) &&& cND) &&& (S ||| cNU)) ||| (S &&& cD)
  else (((shi S 17) &&& cNU) &&& (S ||| cND)) ||| (S &&& cU)

theorem trX_spec {d : Int} (hd : -1 ≤ d ∧ d ≤ 1) {S : Nat} {w1 w2 c1 c2 q : Int} (hb : Box w1 w2 c1 c2) (hq : clamp q = c1)
    (h : mem (trX d S) w1 w2 c1 c2 = true) : mem S w1 w2 (clamp (q - d)) c2 = true := by
  have hb' := hb
  unfold Box at hb'
  unfold trX at h
  split at h
  · rename_i h0; subst h0; rw [Int.sub_zero, hq]; exact h
  · split at h
    · rename_i h1; subst h1
      simp only [mem_or, mem_and, cNL, cNR, cL, mem_mk _ hb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases hl : c1 = -8
      · have : clamp (q - 1) = c1 := by unfold clamp at *; omega
        rw [this]
        rcases h with h | h
        · exact absurd hl h.1.2
        · exact h.1
      · have hx : Box w1 w2 (c1 - 1) c2 := by unfold Box; omega
        rw [mem_shi S (-1) hb hx (by omega)] at h
        rcases h with h | h
        · rcases (by unfold clamp at *; omega : clamp (q - 1) = c1 - 1 ∨ (clamp (q - 1) = c1 ∧ c1 = 8)) with e | e
          · rw [e]; exact h.1.1
          · rw [e.1]; rcases h.2 with g | g
            · exact g
            · exact absurd e.2 g
        · exact absurd h.2 hl
    · have h1 : d = -1 := by omega
      subst h1
      simp only [mem_or, mem_and, cNL, cNR, cR, mem_mk _ hb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases hl : c1 = 8
      · have : clamp (q - -1) = c1 := by unfold clamp at *; omega
        rw [this]
        rcases h with h | h
        · exact absurd hl h.1.2
        · exact h.1
      · have hx : Box w1 w2 (c1 + 1) c2 := by unfold Box; omega
        rw [mem_shi S 1 hb hx (by omega)] at h
        rcases h with h | h
        · rcases (by unfold clamp at *; omega : clamp (q - -1) = c1 + 1 ∨ (clamp (q - -1) = c1 ∧ c1 = -8)) with e | e
          · rw [e]; exact h.1.1
          · rw [e.1]; rcases h.2 with g | g
            · exact g
            · exact absurd e.2 g
        · exact absurd h.2 hl

theorem trY_spec {d : Int} (hd : -1 ≤ d ∧ d ≤ 1) {S : Nat} {w1 w2 c1 c2 q : Int} (hb : Box w1 w2 c1 c2) (hq : clamp q = c2)
    (h : mem (trY d S) w1 w2 c1 c2 = true) : mem S w1 w2 c1 (clamp (q - d)) = true := by
  have hb' := hb
  unfold Box at hb'
  unfold trY at h
  split at h
  · rename_i h0; subst h0; rw [Int.sub_zero, hq]; exact h
  · split at h
    · rename_i h1; subst h1
      simp only [mem_or, mem_and, cND, cNU, cD, mem_mk _ hb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases hl : c2 = -8
      · have : clamp (q - 1) = c2 := by unfold clamp at *; omega
        rw [this]
        rcases h with h | h
        · exact absurd hl h.1.2
        · exact h.1
      · have hx : Box w1 w2 c1 (c2 - 1) := by unfold Box; omega
        rw [mem_shi S (-17) hb hx (by omega)] at h
        rcases h with h | h
        · rcases (by unfold clamp at *; omega : clamp (q - 1) = c2 - 1 ∨ (clamp (q - 1) = c2 ∧ c2 = 8)) with e | e
          · rw [e]; exact h.1.1
          · rw [e.1]; rcases h.2 with g | g
            · exact g
            · exact absurd e.2 g
        · exact absurd h.2 hl
    · have h1 : d = -1 := by omega
      subst h1
      simp only [mem_or, mem_and, cND, cNU, cU, mem_mk _ hb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases hl : c2 = 8
      · have : clamp (q - -1) = c2 := by unfold clamp at *; omega
        rw [this]
        rcases h with h | h
        · exact absurd hl h.1.2
        · exact h.1
      · have hx : Box w1 w2 c1 (c2 + 1) := by unfold Box; omega
        rw [mem_shi S 17 hb hx (by omega)] at h
        rcases h with h | h
        · rcases (by unfold clamp at *; omega : clamp (q - -1) = c2 + 1 ∨ (clamp (q - -1) = c2 ∧ c2 = -8)) with e | e
          · rw [e]; exact h.1.1
          · rw [e.1]; rcases h.2 with g | g
            · exact g
            · exact absurd e.2 g
        · exact absurd h.2 hl

def trk (i : Nat) (S : Nat) : Nat := trY (D2 i) (trX (D1 i) S)

theorem D_bd (i : Nat) : (-1 ≤ D1 i ∧ D1 i ≤ 1) ∧ (-1 ≤ D2 i ∧ D2 i ≤ 1) ∧ ¬(D1 i = 0 ∧ D2 i = 0) := by
  have := D_cases i; omega

theorem clamp_bd (q : Int) : -8 ≤ clamp q ∧ clamp q ≤ 8 := by unfold clamp; omega

theorem trk_spec {i : Nat} {S : Nat} {w1 w2 c1 c2 q1 q2 : Int} (hb : Box w1 w2 c1 c2) (h1 : clamp q1 = c1) (h2 : clamp q2 = c2)
    (h : mem (trk i S) w1 w2 c1 c2 = true) : mem S w1 w2 (clamp (q1 - D1 i)) (clamp (q2 - D2 i)) = true := by
  have hi := D_bd i
  have h' := trY_spec hi.2.1 hb h2 h
  refine trX_spec hi.1 ?_ h1 h'
  have := clamp_bd (q2 - D2 i)
  unfold Box at *; omega

/-- meet and join over the eight directions -/
def meet (f : Nat → Nat) : Nat → Nat | 0 => f 0 | n+1 => meet f n &&& f (n+1)
def join (f : Nat → Nat) : Nat → Nat | 0 => f 0 | n+1 => join f n ||| f (n+1)

theorem mem_meet {f : Nat → Nat} {n : Nat} {a b c d : Int} (h : mem (meet f n) a b c d = true) : ∀ i, i ≤ n → mem (f i) a b c d = true := by
  induction n with
  | zero => intro i hi; have : i = 0 := by omega
            subst this; exact h
  | succ n ih =>
    rw [meet, mem_and, Bool.and_eq_true] at h
    intro i hi
    by_cases e : i = n+1
    · subst e; exact h.2
    · exact ih h.1 i (by omega)
theorem mem_join {f : Nat → Nat} {n : Nat} {a b c d : Int} (h : mem (join f n) a b c d = true) : ∃ i, i ≤ n ∧ mem (f i) a b c d = true := by
  induction n with
  | zero => exact ⟨0, by omega, h⟩
  | succ n ih =>
    rw [join, mem_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨i, hi, h⟩ := ih h; exact ⟨i, by omega, h⟩
    · exact ⟨n+1, by omega, h⟩

end QMate
