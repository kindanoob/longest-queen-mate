import White.Sound
namespace QMate

theorem anyD_iff {f : Nat → Bool} {n : Nat} : anyD f n = true ↔ ∃ i, i ≤ n ∧ f i = true := by
  induction n with
  | zero => constructor
            · intro h; exact ⟨0, by omega, h⟩
            · rintro ⟨i, hi, h⟩; have : i = 0 := by omega
              subst this; exact h
  | succ n ih =>
    rw [anyD, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨n+1, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      by_cases e : i = n+1
      · subst e; exact Or.inr h
      · exact Or.inl ⟨i, by omega, h⟩

/-- the four kinds of queen lines: row, column, diagonal, antidiagonal -/
def onLn (kd : Nat) (s t1 t2 : Int) : Bool :=
  match kd with | 0 => decide (t2 = s) | 1 => decide (t1 = s) | 2 => decide (t1 - t2 = s) | _ => decide (t1 + t2 = s)

/-- finite fact: one queen line and White's king cannot take all squares away from Black's king outside a corner -/
def lnCheck : Bool :=
  (List.range 16).all fun z => corner z || (List.range 4).all fun kd => (List.range 5).all fun s => (List.range 7).all fun a => (List.range 7).all fun b =>
    let w1 : Int := (a : Int) - 3; let w2 : Int := (b : Int) - 3; let s' : Int := (s : Int) - 2
    near w1 w2 0 0 || (onLn kd s' 0 0 && !onLn kd s' w1 w2) ||
      anyD (fun i => usz z i && !near w1 w2 (D1 i) (D2 i) && !onLn kd s' (D1 i) (D2 i)) 7

theorem lnCheck_true : lnCheck = true := by decide +kernel

theorem ln_escape {z kd : Nat} {s w1 w2 : Int} (hz : z < 16) (hc : corner z = false) (hkd : kd < 4) (hs : -2 ≤ s ∧ s ≤ 2)
    (hw : near w1 w2 0 0 = false) :
    (onLn kd s 0 0 = true ∧ onLn kd s w1 w2 = false) ∨
      ∃ i, i ≤ 7 ∧ usz z i = true ∧ near w1 w2 (D1 i) (D2 i) = false ∧ onLn kd s (D1 i) (D2 i) = false := by
  -- move White's king to the 7 x 7 window without changing what is near Black's king
  have key : ∀ a b : Int, -3 ≤ a → a ≤ 3 → -3 ≤ b → b ≤ 3 → near a b 0 0 = false →
      (onLn kd s 0 0 = true ∧ onLn kd s a b = false) ∨
      ∃ i, i ≤ 7 ∧ usz z i = true ∧ near a b (D1 i) (D2 i) = false ∧ onLn kd s (D1 i) (D2 i) = false := by
    intro a b a1 a2 b1 b2 hn
    have h := lnCheck_true
    unfold lnCheck at h
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
    have h := (h z hz).resolve_left (by simp [hc]) kd hkd (s + 2).toNat (by omega) (a + 3).toNat (by omega) (b + 3).toNat (by omega)
    have ea : (((a + 3).toNat : Nat) : Int) - 3 = a := by omega
    have eb : (((b + 3).toNat : Nat) : Int) - 3 = b := by omega
    have es : (((s + 2).toNat : Nat) : Int) - 2 = s := by omega
    simp only [ea, eb, es] at h
    rcases h with (h | h) | h
    · rw [hn] at h; exact absurd h (by simp)
    · left; simpa using h
    · right
      obtain ⟨i, hi, h⟩ := anyD_iff.mp h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨i, hi, h.1.1, h.1.2, h.2⟩
  by_cases hin : -3 ≤ w1 ∧ w1 ≤ 3 ∧ -3 ≤ w2 ∧ w2 ≤ 3
  · exact key w1 w2 hin.1 hin.2.1 hin.2.2.1 hin.2.2.2 hw
  · -- far away: White's king is near none of the squares; use a harmless square instead
    have far : ∀ i, near w1 w2 (D1 i) (D2 i) = false := by
      intro i
      have := D_bd i
      unfold near; simp only [decide_eq_false_iff_not]; omega
    have main : ∀ a b : Int, -3 ≤ a → a ≤ 3 → -3 ≤ b → b ≤ 3 → near a b 0 0 = false → onLn kd s a b = true →
      ∃ i, i ≤ 7 ∧ usz z i = true ∧ near w1 w2 (D1 i) (D2 i) = false ∧ onLn kd s (D1 i) (D2 i) = false := by
      intro a b a1 a2 b1 b2 hn hl
      rcases key a b a1 a2 b1 b2 hn with h | ⟨i, hi, h1, _, h3⟩
      · rw [hl] at h; exact absurd h.2 (by simp)
      · exact ⟨i, hi, h1, far i, h3⟩
    right
    have hk : kd = 0 ∨ kd = 1 ∨ kd = 2 ∨ kd = 3 := by omega
    rcases hk with rfl | rfl | rfl | rfl
    · exact main 3 s (by omega) (by omega) (by omega) (by omega) (by unfold near; simp) (by simp [onLn])
    · exact main s 3 (by omega) (by omega) (by omega) (by omega) (by unfold near; simp) (by simp [onLn])
    · by_cases h0 : 0 ≤ s
      · exact main 3 (3 - s) (by omega) (by omega) (by omega) (by omega) (by unfold near; simp) (by simp [onLn]; omega)
      · exact main (3 + s) 3 (by omega) (by omega) (by omega) (by omega) (by unfold near; simp) (by simp [onLn]; omega)
    · by_cases h0 : 0 ≤ s
      · exact main 3 (s - 3) (by omega) (by omega) (by omega) (by omega) (by unfold near; simp) (by simp [onLn]; omega)
      · exact main (3 + s) (-3) (by omega) (by omega) (by omega) (by omega) (by unfold near; simp) (by simp [onLn]; omega)

/-- which line a far queen attacks along -/
theorem far_line {q1 q2 : Int} (hq : 8 ≤ q1 ∨ q1 ≤ -8 ∨ 8 ≤ q2 ∨ q2 ≤ -8) :
    ∃ kd s, kd < 4 ∧ (-2 ≤ s ∧ s ≤ 2) ∧ (∀ x t1 t2 : Int, ∀ y : Int, -1 ≤ t1 → t1 ≤ 1 → -1 ≤ t2 → t2 ≤ 1 → Sees (x, y) (q1, q2) (t1, t2) → onLn kd s t1 t2 = true) ∧
      ((onLn kd s q1 q2 = true) ∨ ∀ x t1 t2 : Int, ∀ y : Int, -1 ≤ t1 → t1 ≤ 1 → -1 ≤ t2 → t2 ≤ 1 → ¬Sees (x, y) (q1, q2) (t1, t2)) := by
  have lin : ∀ x y t1 t2 : Int, Sees (x, y) (q1, q2) (t1, t2) → q1 = t1 ∨ q2 = t2 ∨ q1 - q2 = t1 - t2 ∨ q1 + q2 = t1 + t2 := by
    rintro x y t1 t2 ⟨⟨d1, d2⟩, hd, k, k0, e1, e2, _⟩
    unfold Dir at hd; simp only at hd e1 e2
    have : (d1 = 1 ∧ d2 = 0) ∨ (d1 = -1 ∧ d2 = 0) ∨ (d1 = 0 ∧ d2 = 1) ∨ (d1 = 0 ∧ d2 = -1) ∨
      (d1 = 1 ∧ d2 = 1) ∨ (d1 = 1 ∧ d2 = -1) ∨ (d1 = -1 ∧ d2 = 1) ∨ (d1 = -1 ∧ d2 = -1) := by omega
    rcases this with h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;> omega
  by_cases r : -1 ≤ q2 ∧ q2 ≤ 1
  · refine ⟨0, q2, by omega, by omega, ?_, Or.inl (by simp [onLn])⟩
    intro x t1 t2 y a b c d h; have := lin x y t1 t2 h; simp [onLn]; omega
  by_cases r1 : -1 ≤ q1 ∧ q1 ≤ 1
  · refine ⟨1, q1, by omega, by omega, ?_, Or.inl (by simp [onLn])⟩
    intro x t1 t2 y a b c d h; have := lin x y t1 t2 h; simp [onLn]; omega
  by_cases r2 : -2 ≤ q1 - q2 ∧ q1 - q2 ≤ 2
  · refine ⟨2, q1 - q2, by omega, by omega, ?_, Or.inl (by simp [onLn])⟩
    intro x t1 t2 y a b c d h; have := lin x y t1 t2 h; simp [onLn]; omega
  by_cases r3 : -2 ≤ q1 + q2 ∧ q1 + q2 ≤ 2
  · refine ⟨3, q1 + q2, by omega, by omega, ?_, Or.inl (by simp [onLn])⟩
    intro x t1 t2 y a b c d h; have := lin x y t1 t2 h; simp [onLn]; omega
  · refine ⟨0, 0, by omega, by omega, ?_, Or.inr ?_⟩ <;>
    · intro x t1 t2 y a b c d h; have := lin x y t1 t2 h; omega

/-- a far queen never stalemates Black's king outside a corner -/
theorem far_no_stale {z : Nat} {w1 w2 q1 q2 : Int} (hz : z < 16) (hc : corner z = false) (hw : near w1 w2 0 0 = false)
    (hq : 8 ≤ q1 ∨ q1 ≤ -8 ∨ 8 ≤ q2 ∨ q2 ≤ -8) :
    Sees (w1, w2) (q1, q2) (0, 0) ∨
      ∃ i, i ≤ 7 ∧ usz z i = true ∧ near w1 w2 (D1 i) (D2 i) = false ∧ ¬Sees (w1, w2) (q1, q2) (D1 i, D2 i) := by
  obtain ⟨kd, s, hkd, hs, hat, hl⟩ := far_line hq
  rcases ln_escape hz hc hkd hs hw with ⟨h0, hwl⟩ | ⟨i, hi, hu, hn, ho⟩
  · rcases hl with hl | hl
    · left
      have hk : kd = 0 ∨ kd = 1 ∨ kd = 2 ∨ kd = 3 := by omega
      rcases hk with rfl | rfl | rfl | rfl <;> simp only [onLn, decide_eq_true_eq, decide_eq_false_iff_not] at h0 hwl hl
      · by_cases p : 0 < q1
        · exact ⟨(-1, 0), dir_mk (by omega), q1.toNat, by omega, by simp only; omega, by simp only; omega,
            fun j a b h => by simp only at h; omega⟩
        · exact ⟨(1, 0), dir_mk (by omega), (-q1).toNat, by omega, by simp only; omega, by simp only; omega,
            fun j a b h => by simp only at h; omega⟩
      · by_cases p : 0 < q2
        · exact ⟨(0, -1), dir_mk (by omega), q2.toNat, by omega, by simp only; omega, by simp only; omega,
            fun j a b h => by simp only at h; omega⟩
        · exact ⟨(0, 1), dir_mk (by omega), (-q2).toNat, by omega, by simp only; omega, by simp only; omega,
            fun j a b h => by simp only at h; omega⟩
      · by_cases p : 0 < q1
        · exact ⟨(-1, -1), dir_mk (by omega), q1.toNat, by omega, by simp only; omega, by simp only; omega,
            fun j a b h => by simp only at h; omega⟩
        · exact ⟨(1, 1), dir_mk (by omega), (-q1).toNat, by omega, by simp only; omega, by simp only; omega,
            fun j a b h => by simp only at h; omega⟩
      · by_cases p : 0 < q1
        · exact ⟨(-1, 1), dir_mk (by omega), q1.toNat, by omega, by simp only; omega, by simp only; omega,
            fun j a b h => by simp only at h; omega⟩
        · exact ⟨(1, -1), dir_mk (by omega), (-q1).toNat, by omega, by simp only; omega, by simp only; omega,
            fun j a b h => by simp only at h; omega⟩
    · -- the queen attacks nothing here; any free square will do
      right
      rcases ln_escape (z := z) (kd := 1) (s := 2) hz hc (by omega) (by omega) hw with ⟨h0, _⟩ | ⟨i, hi, hu, hn, _⟩
      · exact absurd h0 (by simp [onLn])
      · have := D_bd i
        exact ⟨i, hi, hu, hn, hl _ _ _ _ (by omega) (by omega) (by omega) (by omega)⟩
  · right
    refine ⟨i, hi, hu, hn, fun h => ?_⟩
    have := D_bd i
    have := hat _ _ _ _ (by omega) (by omega) (by omega) (by omega) h
    rw [ho] at this; exact absurd this (by simp)

end QMate
