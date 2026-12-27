import White.EvenWin
import White.NearRun
import White.Full
/-!
Even squares: the finite check of the hand-over.  The numbers in `IE` do not change when all wall distances grow by 1 and k by 2, once the walls are at least 9 away.
`q1, q2` = queen offset cut off at 8.
-/
namespace QMate
set_option exponentiation.threshold 300

structure IE where
  w1 : Int
  w2 : Int
  A : Int
  Z : Int
  dx : Int
  dy : Int
  H : Int
  l9 : Int
  r9 : Int
  d9 : Int
  u9 : Int
  xp : Bool
  xm : Bool
  big : Bool

/-- types for which every queen square has to be won -/
def allE (v : IE) : Prop :=
  (v.dx ≤ 0 ∧ v.dy ≤ 0 ∧ 0 ≤ v.A ∧ 0 ≤ v.A + v.Z ∧ (v.Z ≠ 0 ∨ 1 ≤ v.A ∨ (v.big = true ∧ v.l9 + v.w1 = 0))) ∨ (v.dy ≤ 0 ∧ 0 ≤ v.A ∧ -1 ≤ v.dx ∧ v.dx ≤ 1)

/-- the queen square is on the board and not the square of White's king -/
def onE (v : IE) (q1 q2 : Int) : Prop := -v.l9 ≤ q1 ∧ q1 ≤ v.r9 ∧ -v.d9 ≤ q2 ∧ q2 ≤ v.u9 ∧ ¬(q1 = v.w1 ∧ q2 = v.w2)
def c4 (v : IE) : Prop := v.w1 = -4 ∧ v.w2 = -4

/-- p, q = offset of the central square (s, s) from Black's king -/
def rA (v : IE) (p q q1 q2 : Int) : Prop := v.dx ≤ 0 ∧ v.dy ≤ 0 ∧ 0 ≤ v.A ∧ v.Z = 0 ∧ (p-1 ≤ q1 ∨ q1 = 8 ∨ q-1 ≤ q2 ∨ q2 = 8) ∧
  (q1 = 8 ∨ q1 = -8 ∨ q2 = 8 ∨ q2 = -8 ∨ q1 - p ≠ q2 - q)
def rG (v : IE) (p q q1 q2 : Int) : Prop :=
  ((q1 = clamp p ∧ (q ≤ q2 ∨ q2 = 8) ∧ q2 ≤ v.u9 - 1) ∨ (q2 = clamp q ∧ (p ≤ q1 ∨ q1 = 8) ∧ q1 ≤ v.r9 - 1) ∨
    (q1 = clamp (p+1) ∧ q2 = clamp (q+2)) ∨ (q1 = clamp (p+2) ∧ q2 = clamp (q+1)) ∨ (q1 = clamp (p-1) ∧ q2 = clamp (q+1)) ∨
    (q1 = clamp (p+1) ∧ q2 = clamp (q-1)) ∨ (q1 = clamp (p+2) ∧ q2 = clamp (q+2))) ∧
  ((v.big = true ∧ v.dx ≤ 0 ∧ v.dy ≤ 0 ∧ -1 ≤ v.A ∧ -1 ≤ v.A + v.Z) ∨
    (¬c4 v ∧ v.dy ≤ 0 ∧ -1 ≤ v.A ∧ ((-1 ≤ v.dx ∧ v.dx ≤ 1) ∨ (-2 ≤ v.dx ∧ v.dx ≤ 2 ∧ q2 ≤ v.w2))))
def rO (v : IE) (_p q _q1 q2 : Int) : Prop := q ≤ -2 ∧ q2 = clamp (q+1) ∧
  ((v.dx ≤ 0 ∧ v.dy ≤ 0 ∧ -1 ≤ v.A ∧ -1 ≤ v.A + v.Z) ∨ (¬c4 v ∧ v.dy ≤ 0 ∧ -1 ≤ v.A ∧ -2 ≤ v.dx ∧ v.dx ≤ 2) ∨
    (¬c4 v ∧ v.dx ≤ 0 ∧ -1 ≤ v.A + v.Z ∧ -2 ≤ v.dy ∧ v.dy ≤ 2))
def rQ (v : IE) (p q q1 q2 : Int) : Prop := v.big = true ∧ v.dx ≤ 0 ∧ v.dy ≤ 0 ∧ 0 ≤ v.A ∧ v.Z = 0 ∧ v.l9 + v.w1 = 1 ∧
  (q1 = 8 ∨ q2 = 8 ∨ ((q2 - q) - (q1 - p) = 2 ∧ ¬(p = 0 ∧ q = -1)) ∨ ((q2 - q) - (q1 - p) = 1 ∧ ¬(p = -1 ∧ q = -1)))
def rH (v : IE) (p q q1 q2 : Int) : Prop :=
  ((q1 - q2 = p - q ∨ (q1 = 8 ∧ min 8 (q-p+8) ≤ q2) ∨ (q2 = 8 ∧ min 8 (p-q+8) ≤ q1) ∨ (q1 = -8 ∧ q2 ≤ max (-8) (q-p-8)) ∨ (q2 = -8 ∧ q1 ≤ max (-8) (p-q-8))) ∧ clamp p ≤ q1 ∧ clamp q ≤ q2) ∧
  ((v.dx ≤ 0 ∧ v.dy ≤ 0 ∧ v.Z = 1 ∧ v.H ≤ 1 ∧ -2 ≤ v.A ∧ q1 ≤ v.w1 ∧ q1 < 0 ∧ q2 < 0) ∨
   (¬c4 v ∧ v.dy ≤ 0 ∧ -2 ≤ v.dx ∧ v.dx ≤ 2 ∧ (q2 ≤ v.w2 ∨ (q2 = v.w2+1 ∧ q1 ≤ v.w1 ∧ -1 ≤ v.dx ∧ v.dx ≤ 1 ∧ q1 < 0)) ∧ q2 < 0 ∧ v.H ≤ 1 ∧ v.Z ≤ 1 ∧ -2 ≤ v.A) ∨
   (¬c4 v ∧ v.dx ≤ 0 ∧ -2 ≤ v.dy ∧ v.dy ≤ 2 ∧ q1 ≤ v.w1 ∧ q1 < 0 ∧ v.H - v.Z ≤ 1 ∧ 1 ≤ v.Z ∧ -1 ≤ v.A + v.Z))
def rC (v : IE) (q1 q2 : Int) : Prop := ¬c4 v ∧ v.dy ≤ 0 ∧ 0 ≤ v.A ∧ q2 ≤ v.w2 ∧
  ((v.dx = 2 ∧ v.xp = true ∧ (q1 + q2 = v.w1 + v.w2 - 1 ∨ (q2 = -8 ∧ min 8 (v.w1 + v.w2 + 7) ≤ q1) ∨ (q1 = 8 ∧ q2 ≤ max (-8) (v.w1 + v.w2 - 9)))) ∨
   (v.dx = -2 ∧ v.xm = true ∧ (q1 - q2 = v.w1 + 1 - v.w2 ∨ (q2 = -8 ∧ q1 ≤ max (-8) (v.w1 - v.w2 - 7)) ∨ (q1 = -8 ∧ q2 ≤ max (-8) (v.w2 - v.w1 - 9)))))

/-- the queen offset can occur in one of the other types -/
def needE (v : IE) (q1 q2 : Int) : Prop :=
  let p := v.w1 + v.H - v.Z
  let q := v.w2 + v.H
  onE v q1 q2 ∧ (rA v p q q1 q2 ∨ rG v p q q1 q2 ∨ rO v p q q1 q2 ∨ rQ v p q q1 q2 ∨ rH v p q q1 q2 ∨ rC v q1 q2)

instance (v : IE) : Decidable (allE v) := by unfold allE; infer_instance
instance (v : IE) : Decidable (c4 v) := by unfold c4; infer_instance
instance (v : IE) (q1 q2 : Int) : Decidable (onE v q1 q2) := by unfold onE; infer_instance
instance (v : IE) (p q q1 q2 : Int) : Decidable (rA v p q q1 q2) := by unfold rA; infer_instance
instance (v : IE) (p q q1 q2 : Int) : Decidable (rG v p q q1 q2) := by unfold rG; infer_instance
instance (v : IE) (p q q1 q2 : Int) : Decidable (rO v p q q1 q2) := by unfold rO; infer_instance
instance (v : IE) (p q q1 q2 : Int) : Decidable (rQ v p q q1 q2) := by unfold rQ; infer_instance
instance (v : IE) (p q q1 q2 : Int) : Decidable (rH v p q q1 q2) := by unfold rH; infer_instance
instance (v : IE) (q1 q2 : Int) : Decidable (rC v q1 q2) := by unfold rC; infer_instance
instance (v : IE) (q1 q2 : Int) : Decidable (needE v q1 q2) := by unfold needE; infer_instance

def nearE (P : Nat) (v : IE) : Bool :=
  P == full289 || (!decide (allE v) && (List.range 17).all fun i => (List.range 17).all fun j =>
    P.testBit (i + 17 * j) || !decide (needE v ((i : Int) - 8) ((j : Int) - 8)))

/-- the numbers belong to the position -/
structure InvE (v : IE) (m s k X Y x y : Int) : Prop where
  w1 : v.w1 = X - x
  w2 : v.w2 = Y - y
  A : v.A = k - (3*s-3) + Y
  Z : v.Z = X - Y
  dx : v.dx = X - T m x
  dy : v.dy = Y - T m y
  H : v.H = s - Y
  l9 : v.l9 = min x 9
  r9 : v.r9 = min (m-1-x) 9
  d9 : v.d9 = min y 9
  u9 : v.u9 = min (m-1-y) 9
  xp : v.xp = true ↔ T m (x+1) = T m x + 1
  xm : v.xm = true ↔ T m (x-1) = T m x - 1
  big : 10 ≤ m → v.big = true

section
variable {m s k X Y a b x y : Int} {v : IE} {P : Nat}

theorem nearE_get (h : nearE P v = true) {q1 q2 : Int} (h1 : allE v ∨ needE v (clamp q1) (clamp q2)) : cel P q1 q2 = true := by
  unfold nearE at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [eq_of_beq h]; exact cel_full _ _
  · rw [Bool.and_eq_true] at h
    rcases h1 with h1 | h1
    · simp [h1] at h
    · have hb1 : -8 ≤ clamp q1 ∧ clamp q1 ≤ 8 := by unfold clamp; omega
      have hb2 : -8 ≤ clamp q2 ∧ clamp q2 ≤ 8 := by unfold clamp; omega
      unfold cel
      generalize clamp q1 = c1 at *
      generalize clamp q2 = c2 at *
      have h2 := range_all (range_all h.2 (c1 + 8).toNat (by omega)) (c2 + 8).toNat (by omega)
      have e1 : (((c1 + 8).toNat : Nat) : Int) - 8 = c1 := by omega
      have e2 : (((c2 + 8).toNat : Nat) : Int) - 8 = c2 := by omega
      rw [e1, e2] at h2
      have e3 : (c1 + 8).toNat + 17 * (c2 + 8).toNat = (c1 + 8 + 17 * (c2 + 8)).toNat := by omega
      rw [e3] at h2
      simpa [h1] using h2


/-- the three cases of a cut-off number -/
theorem clamp_cases (z : Int) : (z ≤ -8 ∧ clamp z = -8) ∨ (-8 < z ∧ z < 8 ∧ clamp z = z) ∨ (8 ≤ z ∧ clamp z = 8) := by unfold clamp; omega

theorem on_of (V : InvE v m s k X Y x y) (hw : -6 ≤ X - x ∧ X - x ≤ 6 ∧ -6 ≤ Y - y ∧ Y - y ≤ 6) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < m)
    (ha : 0 ≤ a ∧ a < m) (hb : 0 ≤ b ∧ b < m) (hQ : ¬(X = a ∧ Y = b)) : onE v (clamp (a-x)) (clamp (b-y)) := by
  have e1 := V.w1; have e2 := V.w2; have e8 := V.l9; have e9 := V.r9; have e10 := V.d9; have e11 := V.u9
  unfold onE
  rw [e1, e2, e8, e9, e10, e11]
  clear e1 e2 e8 e9 e10 e11 V
  have c1 := clamp_cases (a-x)
  have c2 := clamp_cases (b-y)
  generalize clamp (a-x) = q1 at *
  generalize clamp (b-y) = q2 at *
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · clear c2 hy hb hQ hw; omega
  · clear c2 hy hb hQ hw; omega
  · clear c1 hx ha hQ hw; omega
  · clear c1 hx ha hQ hw; omega
  · clear hx hy ha hb; omega

theorem needE_mk {q1 q2 : Int} (p q : Int) (hp : p = v.w1 + v.H - v.Z) (hq : q = v.w2 + v.H) (h0 : onE v q1 q2)
    (h : rA v p q q1 q2 ∨ rG v p q q1 q2 ∨ rO v p q q1 q2 ∨ rQ v p q q1 q2 ∨ rH v p q q1 q2 ∨ rC v q1 q2) : needE v q1 q2 := by
  subst hp; subst hq; exact ⟨h0, h⟩

theorem rA_mk (h : v.dx ≤ 0 ∧ v.dy ≤ 0 ∧ 0 ≤ v.A ∧ v.Z = 0) (h1 : a ≠ b) (h2 : s-1 ≤ a ∨ s-1 ≤ b) :
    rA v (s-x) (s-y) (clamp (a-x)) (clamp (b-y)) := by
  have c1 := clamp_cases (a-x)
  have c2 := clamp_cases (b-y)
  unfold rA
  generalize clamp (a-x) = q1 at *
  generalize clamp (b-y) = q2 at *
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ?_, ?_⟩
  · clear h h1; omega
  · clear h h2; omega

theorem rG_mk (V : InvE v m s k X Y x y) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < m) (h : GQ m s a b)
    (h2 : (v.big = true ∧ v.dx ≤ 0 ∧ v.dy ≤ 0 ∧ -1 ≤ v.A ∧ -1 ≤ v.A + v.Z) ∨
      (¬c4 v ∧ v.dy ≤ 0 ∧ -1 ≤ v.A ∧ ((-1 ≤ v.dx ∧ v.dx ≤ 1) ∨ (-2 ≤ v.dx ∧ v.dx ≤ 2 ∧ clamp (b-y) ≤ v.w2)))) :
    rG v (s-x) (s-y) (clamp (a-x)) (clamp (b-y)) := by
  refine ⟨?_, h2⟩
  clear h2
  have e9 := V.r9; have e11 := V.u9
  rw [e9, e11]; clear e9 e11 V
  unfold GQ at h
  rcases h with h | h | h | h | h | h | h
  · left
    have c2 := clamp_cases (b-y)
    rw [h.1]; refine ⟨rfl, ?_, ?_⟩ <;> omega
  · right; left
    have c2 := clamp_cases (a-x)
    rw [h.1]; refine ⟨rfl, ?_, ?_⟩ <;> omega
  · right; right; left; rw [h.1, h.2]; constructor <;> congr 1 <;> omega
  · right; right; right; left; rw [h.1, h.2]; constructor <;> congr 1 <;> omega
  · right; right; right; right; left; rw [h.1, h.2]; constructor <;> congr 1 <;> omega
  · right; right; right; right; right; left; rw [h.1, h.2]; constructor <;> congr 1 <;> omega
  · right; right; right; right; right; right; rw [h.1, h.2]; constructor <;> congr 1 <;> omega

theorem dg_mk (h : a = b) (h1 : s ≤ a) :
    (clamp (a-x) - clamp (b-y) = (s-x) - (s-y) ∨ (clamp (a-x) = 8 ∧ min 8 ((s-y)-(s-x)+8) ≤ clamp (b-y)) ∨
      (clamp (b-y) = 8 ∧ min 8 ((s-x)-(s-y)+8) ≤ clamp (a-x)) ∨
      (clamp (a-x) = -8 ∧ clamp (b-y) ≤ max (-8) ((s-y)-(s-x)-8)) ∨
      (clamp (b-y) = -8 ∧ clamp (a-x) ≤ max (-8) ((s-x)-(s-y)-8))) ∧ clamp (s-x) ≤ clamp (a-x) ∧ clamp (s-y) ≤ clamp (b-y) := by
  refine ⟨?_, by unfold clamp; omega, by unfold clamp; omega⟩
  have c1 := clamp_cases (a-x)
  have c2 := clamp_cases (b-y)
  generalize clamp (a-x) = q1 at *
  generalize clamp (b-y) = q2 at *
  clear h1
  rcases c1 with c1 | c1 | c1 <;> rcases c2 with c2 | c2 | c2
  all_goals first | (left; omega) | (right; left; omega) | (right; right; left; omega) | (right; right; right; left; omega) | (right; right; right; right; omega)

/-- the diagonal squares behind White's king, one lemma for each of the three types -/
theorem rH_mk (h : a = b) (h1 : s ≤ a)
    (h4 : (v.dx ≤ 0 ∧ v.dy ≤ 0 ∧ v.Z = 1 ∧ v.H ≤ 1 ∧ -2 ≤ v.A ∧ clamp (a-x) ≤ v.w1 ∧ clamp (a-x) < 0 ∧ clamp (b-y) < 0) ∨
      (¬c4 v ∧ v.dy ≤ 0 ∧ -2 ≤ v.dx ∧ v.dx ≤ 2 ∧ (clamp (b-y) ≤ v.w2 ∨ (clamp (b-y) = v.w2+1 ∧ clamp (a-x) ≤ v.w1 ∧ -1 ≤ v.dx ∧ v.dx ≤ 1 ∧ clamp (a-x) < 0)) ∧
        clamp (b-y) < 0 ∧ v.H ≤ 1 ∧ v.Z ≤ 1 ∧ -2 ≤ v.A) ∨
      (¬c4 v ∧ v.dx ≤ 0 ∧ -2 ≤ v.dy ∧ v.dy ≤ 2 ∧ clamp (a-x) ≤ v.w1 ∧ clamp (a-x) < 0 ∧ v.H - v.Z ≤ 1 ∧ 1 ≤ v.Z ∧ -1 ≤ v.A + v.Z)) :
    rH v (s-x) (s-y) (clamp (a-x)) (clamp (b-y)) := ⟨dg_mk h h1, h4⟩

theorem clamp_neg {z : Int} (h : z < 0) : clamp z < 0 := by unfold clamp; omega
theorem clamp_eq {z : Int} (h : -8 ≤ z ∧ z ≤ 8) : clamp z = z := by unfold clamp; omega

theorem rC_mk1 (hd : ¬c4 v) (h : v.dy ≤ 0 ∧ 0 ≤ v.A) (hw : -6 ≤ v.w2 ∧ v.w2 ≤ 6 ∧ -6 ≤ v.w1 ∧ v.w1 ≤ 6) (e1 : v.w1 = X - x) (e2 : v.w2 = Y - y)
    (h1 : b ≤ Y) (h2 : a - X = Y - b - 1) (h3 : v.dx = 2 ∧ v.xp = true) : rC v (clamp (a-x)) (clamp (b-y)) := by
  have c1 := clamp_cases (a-x)
  have c2 := clamp_cases (b-y)
  unfold rC
  generalize clamp (a-x) = q1 at *
  generalize clamp (b-y) = q2 at *
  refine ⟨hd, h.1, h.2, by omega, Or.inl ⟨h3.1, h3.2, ?_⟩⟩
  clear hd h h3; omega
theorem rC_mk2 (hd : ¬c4 v) (h : v.dy ≤ 0 ∧ 0 ≤ v.A) (hw : -6 ≤ v.w2 ∧ v.w2 ≤ 6 ∧ -6 ≤ v.w1 ∧ v.w1 ≤ 6) (e1 : v.w1 = X - x) (e2 : v.w2 = Y - y)
    (h1 : b ≤ Y) (h2 : a - X = 1 - (Y - b)) (h3 : v.dx = -2 ∧ v.xm = true) : rC v (clamp (a-x)) (clamp (b-y)) := by
  have c1 := clamp_cases (a-x)
  have c2 := clamp_cases (b-y)
  unfold rC
  generalize clamp (a-x) = q1 at *
  generalize clamp (b-y) = q2 at *
  refine ⟨hd, h.1, h.2, by omega, Or.inr ⟨h3.1, h3.2, ?_⟩⟩
  clear hd h h3; omega

theorem clamp_le {z w : Int} (h : z ≤ w) (hw : -8 ≤ w) : clamp z ≤ w := by unfold clamp; omega

set_option maxHeartbeats 1600000 in
theorem nearE_sound (V : InvE v m s k X Y x y) (h2 : m = 2*s) (hm : 8 ≤ m) (hw : -6 ≤ X - x ∧ X - x ≤ 6 ∧ -6 ≤ Y - y ∧ Y - y ≤ 6)
    (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < m) (hX : 0 ≤ X) (ha : 0 ≤ a ∧ a < m) (hb : 0 ≤ b ∧ b < m) (hQ : ¬(X = a ∧ Y = b))
    (hc : Half m s k X Y a b x y) : allE v ∨ needE v (clamp (a-x)) (clamp (b-y)) := by
  have mk := needE_mk (v := v) (q1 := clamp (a-x)) (q2 := clamp (b-y)) (s-x) (s-y) (by have := V.w1; have := V.H; have := V.Z; omega) (by have := V.w2; have := V.H; omega)
    (on_of V hw hx hy ha hb hQ)
  have e1 := V.w1; have e2 := V.w2; have e3 := V.A; have e4 := V.Z; have e5 := V.dx; have e6 := V.dy; have e7 := V.H
  have e8 := V.l9
  have tx := T_bd hm hx.1 hx.2
  have ty := T_bd hm hy.1 hy.2
  have big := V.big
  have hc4 : Apart X Y x y → ¬c4 v := by intro d; unfold Apart at d; unfold c4; omega
  cases hc with
  | a h d =>
    obtain ⟨a1, a2, a3, a4, a5⟩ := h
    by_cases h0 : v.Z ≠ 0 ∨ 1 ≤ v.A
    · left; unfold allE; left; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    · right; apply mk; left
      have : X = Y ∧ a ≠ b ∧ (s-1 ≤ a ∨ s-1 ≤ b) := by omega
      exact rA_mk ⟨by omega, by omega, by omega, by omega⟩ this.2.1 this.2.2
  | q0 h d =>
    obtain ⟨a0, a1, a2, a3⟩ := h
    have := big a0
    left; unfold allE; left; exact ⟨by omega, by omega, by omega, by omega, Or.inr (Or.inr ⟨this, by omega⟩)⟩
  | q1 h d =>
    obtain ⟨a0, a1, a2, a3, a4⟩ := h
    have hbig := big a0
    by_cases h0 : v.Z ≠ 0
    · left; unfold allE; left; exact ⟨by omega, by omega, by omega, by omega, Or.inl h0⟩
    · right; apply mk; right; right; right; left
      unfold Stuck at a4
      refine ⟨hbig, by omega, by omega, by omega, by omega, by omega, ?_⟩
      have h5 : a - x > -8 ∧ b - y > -8 ∧ (b = a + 1 ∨ b = a + 2) := by omega
      have c1 := clamp_cases (a-x)
      have c2 := clamp_cases (b-y)
      generalize clamp (a-x) = q1 at *
      generalize clamp (b-y) = q2 at *
      clear e1 e2 e3 e4 e5 e6 e7 e8 tx ty hc4 mk hw hx hy ha hb d a1 a2 a3 h0
      omega
  | ly h d =>
    obtain ⟨a1, a2, a3⟩ := h
    have hd := hc4 d
    rcases a3 with a3 | a3 | a3
    · left; unfold allE; right; omega
    · right; apply mk; right; right; right; right; right
      exact rC_mk1 hd ⟨by omega, by omega⟩ (by omega) e1 e2 a3.2.1 a3.2.2.1 ⟨by omega, V.xp.mpr a3.2.2.2⟩
    · right; apply mk; right; right; right; right; right
      exact rC_mk2 hd ⟨by omega, by omega⟩ (by omega) e1 e2 a3.2.1 a3.2.2.1 ⟨by omega, V.xm.mpr a3.2.2.2⟩
  | g h d =>
    obtain ⟨a0, a1, a2, a3, a4, a5⟩ := h
    right; apply mk; right; left
    exact rG_mk V hx hy a5 (Or.inl ⟨big a0, by omega, by omega, by omega, by omega⟩)
  | gy h d =>
    obtain ⟨a1, a3, a5, a4⟩ := h
    right; apply mk; right; left
    refine rG_mk V hx hy a5 (Or.inr ⟨hc4 d, by omega, by omega, ?_⟩)
    rcases a4 with a4 | a4
    · left; omega
    · right; exact ⟨by omega, by omega, clamp_le (by omega) (by omega)⟩
  | o h d =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
    right; apply mk; right; right; left
    exact ⟨by omega, by rw [a5]; congr 1; omega, Or.inl ⟨by omega, by omega, by omega, by omega⟩⟩
  | oy h d =>
    obtain ⟨a1, a2, a5, a7, a8⟩ := h
    right; apply mk; right; right; left
    exact ⟨by omega, by rw [a5]; congr 1; omega, Or.inr (Or.inl ⟨hc4 d, by omega, by omega, by omega, by omega⟩)⟩
  | ox h d =>
    obtain ⟨a1, a2, a5, a7, a8, a9, a10⟩ := h
    right; apply mk; right; right; left
    exact ⟨by omega, by rw [a5]; congr 1; omega, Or.inr (Or.inr ⟨hc4 d, by omega, by omega, by omega, by omega⟩)⟩
  | hb h d =>
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h
    have w1b : -6 ≤ v.w1 ∧ -6 ≤ v.w2 := by rw [e1, e2]; exact ⟨hw.1, hw.2.2.1⟩
    clear tx ty e8 big hw hx hy ha hb hQ hm
    right; apply mk; right; right; right; right; left
    exact rH_mk a5 a6 (Or.inl ⟨by omega, by omega, by omega, by omega, by omega, clamp_le (by omega) (by omega), clamp_neg (by omega), clamp_neg (by omega)⟩)
  | yh h d =>
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h
    have w1b : -6 ≤ v.w1 ∧ -6 ≤ v.w2 := by rw [e1, e2]; exact ⟨hw.1, hw.2.2.1⟩
    clear tx ty e8 big hw hx hy ha hb hQ hm
    right; apply mk; right; right; right; right; left
    have w2b : -6 ≤ v.w2 := by omega
    refine rH_mk a4 a5 (Or.inr (Or.inl ⟨hc4 d, by clear a6; omega, by clear a6; omega, by clear a6; omega, ?_, clamp_neg (by clear a6; omega), by clear a6; omega, by clear a6; omega, by clear a6; omega⟩))
    rcases a6 with a6 | a6
    · left; exact clamp_le (by omega) (by omega)
    · right; exact ⟨by rw [clamp_eq (by omega)]; omega, clamp_le (by omega) (by omega), by omega, by omega, clamp_neg (by omega)⟩
  | xh h d =>
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h
    have w1b : -6 ≤ v.w1 ∧ -6 ≤ v.w2 := by rw [e1, e2]; exact ⟨hw.1, hw.2.2.1⟩
    clear tx ty e8 big hw hx hy ha hb hQ hm
    right; apply mk; right; right; right; right; left
    refine rH_mk a4 a5 (Or.inr (Or.inr ⟨hc4 d, by omega, by omega, by omega, clamp_le (by omega) (by omega), clamp_neg (by omega), by omega, by omega, by omega⟩))
end
end QMate
