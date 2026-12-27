import White.Bits
/-!
One step of the table: from the winning sets one move earlier to the winning set now.
Everything is relative to Black's king.  The board enters only through a `Geo`: the distances to the four walls, cut off at 8.
-/
namespace QMate

/-- directions 0..7: right, left, up, down, and the four diagonals -/
def D1 : Nat → Int | 0 => 1 | 1 => -1 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 1 | 6 => -1 | _ => -1
def D2 : Nat → Int | 0 => 0 | 1 => 0 | 2 => 1 | 3 => -1 | 4 => 1 | 5 => -1 | 6 => 1 | _ => -1

def clamp (x : Int) : Int := max (-8) (min 8 x)

def near (a1 a2 t1 t2 : Int) : Bool := decide (a1 - t1 ≤ 1 ∧ t1 - a1 ≤ 1 ∧ a2 - t2 ≤ 1 ∧ t2 - a2 ≤ 1)

/-- the queen on c attacks t in direction (d1, d2), White's king on w not in between -/
def attD (d1 d2 w1 w2 c1 c2 t1 t2 : Int) : Bool :=
  let k := if d1 = 0 then (t2 - c2) * d2 else (t1 - c1) * d1
  let j := if d1 = 0 then (w2 - c2) * d2 else (w1 - c1) * d1
  decide (0 < k ∧ t1 - c1 = k * d1 ∧ t2 - c2 = k * d2 ∧ ¬(0 < j ∧ j < k ∧ w1 - c1 = j * d1 ∧ w2 - c2 = j * d2))

def inn (c : Int) : Bool := decide (-8 < c ∧ c < 8)

/-- a queen in cell c certainly attacks t -/
def att (w1 w2 c1 c2 t1 t2 : Int) : Bool :=
  if inn c1 && inn c2 then
    attD 1 0 w1 w2 c1 c2 t1 t2 || attD (-1) 0 w1 w2 c1 c2 t1 t2 || attD 0 1 w1 w2 c1 c2 t1 t2 || attD 0 (-1) w1 w2 c1 c2 t1 t2 ||
    attD 1 1 w1 w2 c1 c2 t1 t2 || attD 1 (-1) w1 w2 c1 c2 t1 t2 || attD (-1) 1 w1 w2 c1 c2 t1 t2 || attD (-1) (-1) w1 w2 c1 c2 t1 t2
  else if inn c2 then decide (c2 = t2 ∧ ¬(w2 = t2 ∧ (0 < c1 → t1 < w1) ∧ (c1 < 0 → w1 < t1)))
  else if inn c1 then decide (c1 = t1 ∧ ¬(w1 = t1 ∧ (0 < c2 → t2 < w2) ∧ (c2 < 0 → w2 < t2)))
  else false

theorem D_cases (i : Nat) :
    (D1 i = 1 ∧ D2 i = 0) ∨ (D1 i = -1 ∧ D2 i = 0) ∨ (D1 i = 0 ∧ D2 i = 1) ∨ (D1 i = 0 ∧ D2 i = -1) ∨
    (D1 i = 1 ∧ D2 i = 1) ∨ (D1 i = 1 ∧ D2 i = -1) ∨ (D1 i = -1 ∧ D2 i = 1) ∨ (D1 i = -1 ∧ D2 i = -1) := by
  match i with
  | 0 => simp [D1, D2]
  | 1 => simp [D1, D2]
  | 2 => simp [D1, D2]
  | 3 => simp [D1, D2]
  | 4 => simp [D1, D2]
  | 5 => simp [D1, D2]
  | 6 => simp [D1, D2]
  | n+7 => simp [D1, D2]

theorem exists_dir {d1 d2 : Int} (h : -1 ≤ d1 ∧ d1 ≤ 1 ∧ -1 ≤ d2 ∧ d2 ≤ 1) (h0 : ¬(d1 = 0 ∧ d2 = 0)) :
    ∃ i, i ≤ 7 ∧ D1 i = d1 ∧ D2 i = d2 := by
  have : (d1 = 1 ∧ d2 = 0) ∨ (d1 = -1 ∧ d2 = 0) ∨ (d1 = 0 ∧ d2 = 1) ∨ (d1 = 0 ∧ d2 = -1) ∨
    (d1 = 1 ∧ d2 = 1) ∨ (d1 = 1 ∧ d2 = -1) ∨ (d1 = -1 ∧ d2 = 1) ∨ (d1 = -1 ∧ d2 = -1) := by omega
  rcases this with h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h
  · exact ⟨0, by simp [D1, D2]⟩
  · exact ⟨1, by simp [D1, D2]⟩
  · exact ⟨2, by simp [D1, D2]⟩
  · exact ⟨3, by simp [D1, D2]⟩
  · exact ⟨4, by simp [D1, D2]⟩
  · exact ⟨5, by simp [D1, D2]⟩
  · exact ⟨6, by simp [D1, D2]⟩
  · exact ⟨7, by simp [D1, D2]⟩

theorem sees_of_attD {d1 d2 w1 w2 c1 c2 t1 t2 : Int} (hd : Dir (d1, d2)) (h : attD d1 d2 w1 w2 c1 c2 t1 t2 = true) :
    Sees (w1, w2) (c1, c2) (t1, t2) := by
  unfold attD at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨hk, h1, h2, h3⟩ := h
  refine ⟨(d1, d2), hd, (if d1 = 0 then (t2 - c2) * d2 else (t1 - c1) * d1).toNat, by omega, ?_, ?_, ?_⟩
  · simp only [Int.toNat_of_nonneg (Int.le_of_lt hk)]; omega
  · simp only [Int.toNat_of_nonneg (Int.le_of_lt hk)]; omega
  · intro j j0 jk hh
    simp only at hh
    apply h3
    obtain ⟨a, b⟩ := hh
    have hd' : (d1 = 1 ∨ d1 = -1 ∨ d1 = 0) ∧ (d1 = 0 → d2 = 1 ∨ d2 = -1) := by
      unfold Dir at hd; simp only at hd; omega
    have e : (if d1 = 0 then (w2 - c2) * d2 else (w1 - c1) * d1) = j := by
      by_cases hz : d1 = 0
      · rcases hd'.2 hz with h | h <;> subst h <;> simp only [hz, ite_true] <;> omega
      · rcases hd'.1 with h | h | h
        · subst h; simp; omega
        · subst h; simp; omega
        · exact absurd h hz
    rw [e]
    refine ⟨by omega, ?_, by omega, by omega⟩
    have := Int.toNat_of_nonneg (Int.le_of_lt hk)
    omega

theorem dir_mk {d1 d2 : Int} (h : (-1 ≤ d1 ∧ d1 ≤ 1 ∧ -1 ≤ d2 ∧ d2 ≤ 1) ∧ ¬(d1 = 0 ∧ d2 = 0)) : Dir (d1, d2) := by
  unfold Dir; simp only; omega

theorem clamp_inn {q c : Int} (h : clamp q = c) (hc : inn c = true) : q = c := by
  unfold clamp at h; unfold inn at hc; simp at hc; omega

/-- certain attacks are attacks -/
theorem sees_of_att {w1 w2 c1 c2 t1 t2 q1 q2 : Int} (hw : -7 ≤ w1 ∧ w1 ≤ 7 ∧ -7 ≤ w2 ∧ w2 ≤ 7)
    (ht : -1 ≤ t1 ∧ t1 ≤ 1 ∧ -1 ≤ t2 ∧ t2 ≤ 1) (h1 : clamp q1 = c1) (h2 : clamp q2 = c2)
    (h : att w1 w2 c1 c2 t1 t2 = true) : Sees (w1, w2) (q1, q2) (t1, t2) := by
  unfold att at h
  split at h
  · rename_i hi
    simp only [Bool.and_eq_true] at hi
    rw [clamp_inn h1 hi.1, clamp_inn h2 hi.2]
    simp only [Bool.or_eq_true] at h
    rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h <;> exact sees_of_attD (dir_mk (by omega)) h
  · split at h
    · rename_i hn hi
      rw [clamp_inn h2 hi]
      simp only [decide_eq_true_eq] at h
      have hc1 : ¬ (inn c1 = true) := by intro hc; exact hn (by simp [hc, hi])
      unfold inn at hc1; simp only [decide_eq_true_eq] at hc1
      unfold clamp at h1
      rcases (by omega : 8 ≤ q1 ∨ q1 ≤ -8) with hq | hq
      · refine ⟨(-1, 0), dir_mk (by omega), (q1 - t1).toNat, by omega, by simp only; omega, by simp only; omega, ?_⟩
        intro j j0 jk hh; simp only at hh; omega
      · refine ⟨(1, 0), dir_mk (by omega), (t1 - q1).toNat, by omega, by simp only; omega, by simp only; omega, ?_⟩
        intro j j0 jk hh; simp only at hh; omega
    · split at h
      · rename_i hn hn2 hi
        rw [clamp_inn h1 hi]
        simp only [decide_eq_true_eq] at h
        unfold inn at hn2; simp only [decide_eq_true_eq] at hn2
        unfold clamp at h2
        rcases (by omega : 8 ≤ q2 ∨ q2 ≤ -8) with hq | hq
        · refine ⟨(0, -1), dir_mk (by omega), (q2 - t2).toNat, by omega, by simp only; omega, by simp only; omega, ?_⟩
          intro j j0 jk hh; simp only at hh; omega
        · refine ⟨(0, 1), dir_mk (by omega), (t2 - q2).toNat, by omega, by simp only; omega, by simp only; omega, ?_⟩
          intro j j0 jk hh; simp only at hh; omega
      · exact absurd h (by simp)

/-- if the queen's square is known, every attack is seen by `att` -/
theorem att_of_sees {w1 w2 c1 c2 t1 t2 : Int} (hi : inn c1 = true ∧ inn c2 = true)
    (h : Sees (w1, w2) (c1, c2) (t1, t2)) : att w1 w2 c1 c2 t1 t2 = true := by
  obtain ⟨⟨d1, d2⟩, hd, k, k0, e1, e2, hj⟩ := h
  simp only at e1 e2 hj
  have key : attD d1 d2 w1 w2 c1 c2 t1 t2 = true := by
    unfold Dir at hd; simp only at hd
    have hd' : (d1 = 1 ∨ d1 = -1 ∨ d1 = 0) ∧ (d1 = 0 → d2 = 1 ∨ d2 = -1) := by omega
    have e : (if d1 = 0 then (t2 - c2) * d2 else (t1 - c1) * d1) = k := by
      by_cases hz : d1 = 0
      · rcases hd'.2 hz with h | h <;> subst h <;> simp only [hz, ite_true] <;> omega
      · rcases hd'.1 with h | h | h
        · subst h; simp; omega
        · subst h; simp; omega
        · exact absurd h hz
    unfold attD
    simp only [decide_eq_true_eq]
    rw [e]
    refine ⟨by omega, by omega, by omega, ?_⟩
    rintro ⟨a, b, c, d⟩
    generalize (if d1 = 0 then (w2 - c2) * d2 else (w1 - c1) * d1) = j at a b c d
    have : ((j.toNat : Nat) : Int) = j := Int.toNat_of_nonneg (Int.le_of_lt a)
    refine hj j.toNat (by omega) (by omega) ⟨?_, ?_⟩ <;> rw [this] <;> omega
  unfold att
  simp only [hi.1, hi.2, Bool.and_self, ite_true]
  unfold Dir at hd; simp only at hd
  have : (d1 = 1 ∧ d2 = 0) ∨ (d1 = -1 ∧ d2 = 0) ∨ (d1 = 0 ∧ d2 = 1) ∨ (d1 = 0 ∧ d2 = -1) ∨
    (d1 = 1 ∧ d2 = 1) ∨ (d1 = 1 ∧ d2 = -1) ∨ (d1 = -1 ∧ d2 = 1) ∨ (d1 = -1 ∧ d2 = -1) := by omega
  rcases this with h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;> simp [key]

end QMate
