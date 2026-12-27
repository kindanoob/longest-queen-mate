import White.WalkWin
import White.Table
/-!
The finite check of the hand-over.  Everything is written with numbers that do not change when all wall distances grow by 1 and k by 2, once the walls are at least 9 away:
w = offset of White's king, A = k - (F - Y), Z = X - Y, dx, dy = distance from the target point, H = h - Y.
-/
namespace QMate
set_option exponentiation.threshold 300

def imp (c : Prop) [Decidable c] (b : Bool) : Bool := !decide c || b
theorem imp_elim {c : Prop} [Decidable c] {b : Bool} (h : imp c b = true) (hc : c) : b = true := by
  unfold imp at h; simpa [hc] using h

def full289 : Nat := 2 ^ 289 - 1
def slice (S : Nat) (w1 w2 : Int) : Nat := (S >>> (289 * (w1 + 7) + 4335 * (w2 + 7)).toNat) &&& full289
/-- the queen square with offset (q1, q2) is in the slice -/
def cel (P : Nat) (q1 q2 : Int) : Bool := P.testBit (clamp q1 + 8 + 17 * (clamp q2 + 8)).toNat

theorem slice_cel (S : Nat) {w1 w2 q1 q2 : Int} (h : -7 ≤ w1 ∧ w1 ≤ 7 ∧ -7 ≤ w2 ∧ w2 ≤ 7) :
    cel (slice S w1 w2) q1 q2 = mem S w1 w2 (clamp q1) (clamp q2) := by
  have h1 : -8 ≤ clamp q1 ∧ clamp q1 ≤ 8 := by unfold clamp; omega
  have h2 : -8 ≤ clamp q2 ∧ clamp q2 ≤ 8 := by unfold clamp; omega
  unfold cel slice mem addr full289
  generalize clamp q1 = c1 at *
  generalize clamp q2 = c2 at *
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  have e1 : (289 * (w1 + 7) + 4335 * (w2 + 7)).toNat + (c1 + 8 + 17 * (c2 + 8)).toNat = (c1 + 8 + 17 * (c2 + 8) + 289 * (w1 + 7) + 4335 * (w2 + 7)).toNat := by omega
  have e2 : (c1 + 8 + 17 * (c2 + 8)).toNat < 289 := by omega
  rw [e1]; simp [e2]

theorem cel_full (q1 q2 : Int) : cel full289 q1 q2 = true := by
  have h1 : -8 ≤ clamp q1 ∧ clamp q1 ≤ 8 := by unfold clamp; omega
  have h2 : -8 ≤ clamp q2 ∧ clamp q2 ≤ 8 := by unfold clamp; omega
  unfold cel full289
  rw [Nat.testBit_two_pow_sub_one]
  simp only [decide_eq_true_eq]; omega

theorem cel_congr {P : Nat} {q1 q2 q1' q2' : Int} (h1 : clamp q1 = clamp q1') (h2 : clamp q2 = clamp q2') : cel P q1 q2 = cel P q1' q2' := by
  unfold cel; rw [h1, h2]

def fan (P : Nat) (n : Nat) (f g : Int → Int) : Bool := (List.range n).all fun j => cel P (f j) (g j)
theorem fan_get {P n : Nat} {f g : Int → Int} (h : fan P n f g = true) {j : Nat} (hj : j < n) : cel P (f j) (g j) = true := by
  unfold fan at h; rw [List.all_eq_true] at h; exact h j (List.mem_range.mpr hj)

/-- the numbers the check works with -/
structure Inv where
  w1 : Int
  w2 : Int
  A : Int
  Z : Int
  dx : Int
  dy : Int
  H : Int
  l9 : Int
  sp : Bool
  xp : Bool
  xm : Bool
  yp : Bool
  ym : Bool

/-- types for which every queen square has to be won -/
def allQ (v : Inv) : Bool :=
  decide (v.dx ≤ 0 ∧ v.dy ≤ 0 ∧ 0 ≤ v.A ∧ 0 ≤ v.A + v.Z) || decide (v.dy ≤ 0 ∧ 0 ≤ v.A ∧ -1 ≤ v.dx ∧ v.dx ≤ 1) ||
  decide (v.dx ≤ 0 ∧ 0 ≤ v.A + v.Z ∧ -1 ≤ v.dy ∧ v.dy ≤ 1)

/-- the queen is on a line or in a cone behind White's king -/
def behind (P : Nat) (v : Inv) : Bool :=
  imp (v.sp = false ∧ v.dx ≤ 0 ∧ v.dy ≤ 0 ∧ v.Z = -1 ∧ 0 ≤ v.A) (fan P 18 (fun j => v.w1 + 1 - j) (fun j => v.w2 - j)) &&
  imp (v.dy ≤ 0 ∧ 0 ≤ v.A ∧ v.dx = 2 ∧ v.xp = true) (fan P 18 (fun j => v.w1 + j - 1) (fun j => v.w2 - j)) &&
  imp (v.dy ≤ 0 ∧ 0 ≤ v.A ∧ v.dx = -2 ∧ v.xm = true) (fan P 18 (fun j => v.w1 + 1 - j) (fun j => v.w2 - j)) &&
  imp (v.dx ≤ 0 ∧ 0 ≤ v.A + v.Z ∧ v.dy = 2 ∧ v.yp = true) (fan P 18 (fun j => v.w1 - j) (fun j => v.w2 + j - 1)) &&
  imp (v.dx ≤ 0 ∧ 0 ≤ v.A + v.Z ∧ v.dy = -2 ∧ v.ym = true) (fan P 18 (fun j => v.w1 - j) (fun j => v.w2 + 1 - j)) &&
  imp (v.sp = false ∧ v.dx ≤ 0 ∧ -2 ≤ v.dy ∧ v.dy ≤ 2 ∧ 0 ≤ v.A + v.Z + 1)
    ((List.range 18).all fun j => (List.range (2 * j + 3)).all fun i =>
      decide (j = 0 ∧ i = 1) || cel P (v.w1 - (j : Int)) (v.w2 + (i : Int) - (j : Int) - 1))

/-- special shapes: the queen is on (h,h), (h+1,h+1), on rank h, or on the corner diagonal beyond (h,h) -/
def special (P : Nat) (v : Inv) : Bool :=
  ((List.range 2).all fun ρ =>
    imp ((v.dx ≤ 0 ∧ v.dy ≤ 0 ∧ v.Z = 0 ∧ 0 ≤ v.A + 1 ∧ 1 ≤ v.H + ρ) ∨
         (¬(v.w1 = -4 ∧ v.w2 = -4) ∧ v.dy ≤ 0 ∧ 0 ≤ v.A + 1 ∧ ((-1 ≤ v.dx ∧ v.dx ≤ 1) ∨ (-2 ≤ v.dx ∧ v.dx ≤ 2 ∧ v.H + ρ ≤ 0 ∧ v.H + ρ + v.w2 < 0))) ∨
         (v.dx ≤ 0 ∧ 0 ≤ v.A + v.Z + 1 ∧ ((-1 ≤ v.dy ∧ v.dy ≤ 1) ∨ (-2 ≤ v.dy ∧ v.dy ≤ 2 ∧ v.H - v.Z + ρ ≤ 0 ∧ v.H - v.Z + ρ + v.w1 < 0))))
      (cel P (v.H - v.Z + ρ + v.w1) (v.H + ρ + v.w2))) &&
  ((List.range 17).all fun i =>
    imp (1 - v.l9 ≤ (i : Int) - 8 ∧
        ((v.dx ≤ 0 ∧ v.dy ≤ 0 ∧ v.Z = 0 ∧ 0 ≤ v.A + 1 ∧ (i : Int) - 8 ≤ max (-8) (v.w1 + 1) ∧ (i : Int) - 8 ≤ max (-8) (v.H + v.w1 - 1)) ∨
         (¬(v.w1 = -4 ∧ v.w2 = -4) ∧ v.dy ≤ 0 ∧ 0 ≤ v.A + 1 ∧ ((-1 ≤ v.dx ∧ v.dx ≤ 1) ∨ (-2 ≤ v.dx ∧ v.dx ≤ 2 ∧ v.H ≤ 0 ∧ v.H + v.w2 < 0)) ∧ (i : Int) - 8 ≤ max (-8) (v.w1 + 1 - v.Z)) ∨
         (v.dx ≤ 0 ∧ 0 ≤ v.A + v.Z + 1 ∧ -1 ≤ v.dy ∧ v.dy ≤ 1 ∧ (i : Int) - 8 ≤ max (-8) (v.w1 + 1) ∧ ((i : Int) - 8 ≤ max (-8) v.w1 ∨ 2 ≤ v.H))))
      (cel P ((i : Int) - 8) (v.H + v.w2))) &&
  ((List.range (max v.Z 1 - v.H + 1).toNat).all fun i =>
    imp ((v.dx ≤ 0 ∧ v.dy ≤ 0 ∧ v.Z = 1 ∧ v.H ≤ 1 ∧ 0 ≤ v.A + 2 ∧ v.H + i ≤ 1 ∧ v.H + i - v.Z + v.w1 < 0 ∧ v.H + i + v.w2 < 0) ∨
         (¬(v.w1 = -4 ∧ v.w2 = -4) ∧ v.dy ≤ 0 ∧ -2 ≤ v.dx ∧ v.dx ≤ 2 ∧ (v.H + i ≤ 0 ∨ (v.H + i = 1 ∧ 1 ≤ v.Z ∧ -1 ≤ v.dx ∧ v.dx ≤ 1 ∧ v.H + i - v.Z + v.w1 < 0)) ∧
            v.H + i + v.w2 < 0 ∧ v.H ≤ 1 ∧ v.Z ≤ 1 ∧ 0 ≤ v.A + 2) ∨
         (v.dx ≤ 0 ∧ -2 ≤ v.dy ∧ v.dy ≤ 2 ∧ v.H + i ≤ v.Z ∧ v.H + i - v.Z + v.w1 < 0 ∧ -1 ≤ v.Z - v.H ∧ 1 ≤ v.Z ∧ 0 ≤ v.A + v.Z + 1))
      (cel P (v.H + i - v.Z + v.w1) (v.H + i + v.w2)))

def nearOK (P : Nat) (v : Inv) : Bool := P == full289 || (!allQ v && behind P v && (!v.sp || special P v))

/-- the numbers belong to the position -/
structure InvOf (v : Inv) (m n h F : Int) (SP : Prop) (k X Y x y : Int) : Prop where
  w1 : v.w1 = X - x
  w2 : v.w2 = Y - y
  A : v.A = k - F + Y
  Z : v.Z = X - Y
  dx : v.dx = X - T m x
  dy : v.dy = Y - T n y
  H : v.H = h - Y
  l9 : v.l9 = min x 9
  sp : v.sp = true ↔ SP
  xp : v.xp = true ↔ T m (x+1) = T m x + 1
  xm : v.xm = true ↔ T m (x-1) = T m x - 1
  yp : v.yp = true ↔ T n (y+1) = T n y + 1
  ym : v.ym = true ↔ T n (y-1) = T n y - 1

section
variable {m n s h F : Int} {SP : Prop} {k X Y a b x y : Int} {v : Inv} {P : Nat}

theorem near_all (V : InvOf v m n h F SP k X Y x y) (hb : (!allQ v) = true)
    (h1 : (X ≤ T m x ∧ Y ≤ T n y ∧ F - X ≤ k ∧ F - Y ≤ k) ∨ (Y ≤ T n y ∧ F - Y ≤ k ∧ T m x - 1 ≤ X ∧ X ≤ T m x + 1) ∨
      (X ≤ T m x ∧ F - X ≤ k ∧ T n y - 1 ≤ Y ∧ Y ≤ T n y + 1)) : False := by
  have e3 := V.A; have e4 := V.Z; have e5 := V.dx; have e6 := V.dy
  unfold allQ at hb
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hb
  obtain ⟨⟨b1, b2⟩, b3⟩ := hb
  rcases h1 with h | h | h
  · exact b1 (by omega)
  · exact b2 (by omega)
  · exact b3 (by omega)

set_option maxHeartbeats 4000000 in
theorem near_sound (V : InvOf v m n h F SP k X Y x y) (hw : -6 ≤ X - x ∧ X - x ≤ 6 ∧ -6 ≤ Y - y ∧ Y - y ≤ 6) (hx : 0 ≤ x)
    (hc : Cls m n s h F SP k X Y a b x y) (ho : nearOK P v = true) : cel P (a - x) (b - y) = true := by
  unfold nearOK at ho
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ho
  rcases ho with ho | ⟨⟨hA, hB⟩, hS⟩
  · rw [eq_of_beq ho]; exact cel_full _ _
  have e1 := V.w1; have e2 := V.w2; have e3 := V.A; have e4 := V.Z; have e5 := V.dx; have e6 := V.dy; have e7 := V.H; have e8 := V.l9
  unfold behind at hB
  simp only [Bool.and_eq_true] at hB
  obtain ⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩ := hB
  have hS' : SP → special P v = true := by
    intro sp; have := V.sp.mpr sp; simpa [this] using hS
  have nsp : ¬SP → v.sp = false := by
    intro sp; cases hh : v.sp
    · rfl
    · exact absurd (V.sp.mp hh) sp
  clear hS
  cases hc with
  | a h1 d => exact (near_all V hA (Or.inl ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2⟩)).elim
  | l h1 d =>
    obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := h1
    have := fan_get (imp_elim b1 ⟨nsp a0, by omega, by omega, by omega, by omega⟩) (j := (min 17 (X + 1 - a)).toNat) (by omega)
    rw [← this]
    apply cel_congr <;> unfold clamp <;> omega
  | ly h1 d =>
    obtain ⟨a1, a2, a3⟩ := h1
    rcases a3 with a3 | a3 | a3
    · exact (near_all V hA (Or.inr (Or.inl ⟨a1, a2, a3.1, a3.2⟩))).elim
    · have := fan_get (imp_elim b2 ⟨by omega, by omega, by omega, V.xp.mpr a3.2.2.2⟩) (j := (min 17 (Y - b)).toNat) (by omega)
      rw [← this]
      apply cel_congr <;> unfold clamp <;> omega
    · have := fan_get (imp_elim b3 ⟨by omega, by omega, by omega, V.xm.mpr a3.2.2.2⟩) (j := (min 17 (Y - b)).toNat) (by omega)
      rw [← this]
      apply cel_congr <;> unfold clamp <;> omega
  | lx h1 d =>
    obtain ⟨a1, a2, a3⟩ := h1
    rcases a3 with a3 | a3 | a3
    · exact (near_all V hA (Or.inr (Or.inr ⟨a1, a2, a3.1, a3.2⟩))).elim
    · have := fan_get (imp_elim b4 ⟨by omega, by omega, by omega, V.yp.mpr a3.2.2.2⟩) (j := (min 17 (X - a)).toNat) (by omega)
      rw [← this]
      apply cel_congr <;> unfold clamp <;> omega
    · have := fan_get (imp_elim b5 ⟨by omega, by omega, by omega, V.ym.mpr a3.2.2.2⟩) (j := (min 17 (X - a)).toNat) (by omega)
      rw [← this]
      apply cel_congr <;> unfold clamp <;> omega
  | ct h1 d =>
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h1
    have := imp_elim b6 ⟨nsp a0, by omega, by omega, by omega, by omega⟩
    rw [List.all_eq_true] at this
    have := this (min 17 (X - a)).toNat (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at this
    have := this (max 0 (min (2 * min 17 (X - a) + 2) (b - Y + min 17 (X - a) + 1))).toNat (List.mem_range.mpr (by omega))
    rw [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with this | this
    · exfalso; omega
    · rw [← this]
      apply cel_congr <;> unfold clamp <;> omega
  | sb h1 d =>
    obtain ⟨a0, a1, a2, a3, a4, a5⟩ := h1
    have := hS' a0
    unfold special at this
    simp only [Bool.and_eq_true] at this
    obtain ⟨⟨c1, c2⟩, _⟩ := this
    rcases a5 with a5 | a5
    · rw [List.all_eq_true] at c1
      have := imp_elim (c1 (a - h).toNat (List.mem_range.mpr (by omega))) (Or.inl (by omega))
      rw [← this]
      apply cel_congr <;> congr 1 <;> omega
    · rw [List.all_eq_true] at c2
      have := imp_elim (c2 (clamp (a - x) + 8).toNat (List.mem_range.mpr (by unfold clamp; omega))) ⟨by unfold clamp; omega, Or.inl (by unfold clamp; omega)⟩
      rw [← this]
      apply cel_congr
      · unfold clamp; omega
      · congr 1; omega
  | ys h1 d =>
    obtain ⟨a0, a1, a2, a3, a4⟩ := h1
    have dd : ¬(v.w1 = -4 ∧ v.w2 = -4) := by unfold Apart at d; omega
    have := hS' a0
    unfold special at this
    simp only [Bool.and_eq_true] at this
    obtain ⟨⟨c1, c2⟩, _⟩ := this
    rcases a3 with a3 | a3
    · rw [List.all_eq_true] at c1
      have := imp_elim (c1 (a - h).toNat (List.mem_range.mpr (by omega))) (Or.inr (Or.inl (by omega)))
      rw [← this]
      apply cel_congr <;> congr 1 <;> omega
    · rw [List.all_eq_true] at c2
      have := imp_elim (c2 (clamp (a - x) + 8).toNat (List.mem_range.mpr (by unfold clamp; omega))) ⟨by unfold clamp; omega, Or.inr (Or.inl (by unfold clamp; omega))⟩
      rw [← this]
      apply cel_congr
      · unfold clamp; omega
      · congr 1; omega
  | xs h1 d =>
    obtain ⟨a0, a1, a2, a3⟩ := h1
    have := hS' a0
    unfold special at this
    simp only [Bool.and_eq_true] at this
    obtain ⟨⟨c1, c2⟩, _⟩ := this
    rcases a3 with a3 | a3
    · rw [List.all_eq_true] at c1
      have := imp_elim (c1 (a - h).toNat (List.mem_range.mpr (by omega))) (Or.inr (Or.inr (by omega)))
      rw [← this]
      apply cel_congr <;> congr 1 <;> omega
    · rw [List.all_eq_true] at c2
      have := imp_elim (c2 (clamp (a - x) + 8).toNat (List.mem_range.mpr (by unfold clamp; omega))) ⟨by unfold clamp; omega, Or.inr (Or.inr (by unfold clamp; omega))⟩
      rw [← this]
      apply cel_congr
      · unfold clamp; omega
      · congr 1; omega
  | hb h1 d =>
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h1
    have := hS' a0
    unfold special at this
    simp only [Bool.and_eq_true] at this
    have c3 := this.2
    rw [List.all_eq_true] at c3
    have := imp_elim (c3 (a - h).toNat (List.mem_range.mpr (by omega))) (Or.inl (by omega))
    rw [← this]
    apply cel_congr <;> congr 1 <;> omega
  | yh h1 d =>
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h1
    have dd : ¬(v.w1 = -4 ∧ v.w2 = -4) := by unfold Apart at d; omega
    have := hS' a0
    unfold special at this
    simp only [Bool.and_eq_true] at this
    have c3 := this.2
    rw [List.all_eq_true] at c3
    have := imp_elim (c3 (a - h).toNat (List.mem_range.mpr (by omega))) (Or.inr (Or.inl (by omega)))
    rw [← this]
    apply cel_congr <;> congr 1 <;> omega
  | xh h1 d =>
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h1
    have := hS' a0
    unfold special at this
    simp only [Bool.and_eq_true] at this
    have c3 := this.2
    rw [List.all_eq_true] at c3
    have := imp_elim (c3 (a - h).toNat (List.mem_range.mpr (by omega))) (Or.inr (Or.inr (by omega)))
    rw [← this]
    apply cel_congr <;> congr 1 <;> omega
end
end QMate
