import Rules
/-!
The walk of White's king while the kings are far apart.  `X, Y` = White's king, `a, b` = queen, `x, y` = Black's king.
White's king aims at the point `(T m x, T n y)`, at most two steps from Black's king towards the middle of the board.
-/
namespace QMate

def tt (z : Int) : Int := if 4 ≤ z then -2 else if 2 ≤ z then -1 else if -1 ≤ z then 0 else if -3 ≤ z then 1 else 2
/-- the coordinate White's king aims at, when Black's king has coordinate x on a side of length m -/
def T (m x : Int) : Int := x + tt (2 * x - m + 1)

theorem T_bd {m x : Int} (hm : 8 ≤ m) (h0 : 0 ≤ x) (h1 : x < m) :
    2 ≤ T m x ∧ T m x ≤ m - 3 ∧ x - 2 ≤ T m x ∧ T m x ≤ x + 2 ∧ (m + 1 ≤ 2 * T m x → x = T m x + 2) ∧ (2 * T m x ≤ m - 3 → x = T m x - 2) := by
  unfold T tt; repeat' split
  all_goals omega
theorem T_up (m x : Int) : T m (x + 1) = T m x ∨ T m (x + 1) = T m x + 1 := by
  unfold T tt; repeat' split
  all_goals omega
theorem T_dn (m x : Int) : T m (x - 1) = T m x ∨ T m (x - 1) = T m x - 1 := by
  have := T_up m (x - 1); rw [show x - 1 + 1 = x by omega] at this; omega
theorem T_mirror (m x : Int) : T m (m - 1 - x) = m - 1 - T m x ∨ (T m x = x ∧ T m (m - 1 - x) = m - 1 - x) := by
  unfold T tt; repeat' split
  all_goals omega

/-- board shape and the claimed bound F; `SP` marks the shapes for which the queen on the corner diagonal needs care -/
structure Shape (m n s h F : Int) (SP : Prop) : Prop where
  m8 : 8 ≤ m
  mn : m ≤ n
  hs : m = 2 * s ∨ m = 2 * s + 1
  hh : h = n - s
  hF : F = n + s - 3 + (if m = 2 * s + 1 ∧ n ≤ m + 1 then 1 else 0)
  sp : SP ↔ ((m = 2 * s ∧ n ≤ m + 1) ∨ (m = 2 * s + 1 ∧ (n = m ∨ n = m + 2)))
  ne : ¬(m = 2 * s ∧ n = m)

/-! ### the classes of positions, White to move, k moves left -/
section
variable (m n s h F : Int) (SP : Prop) (k X Y a b x y : Int)

/-- White's king is behind on both axes -/
def CA : Prop := X ≤ T m x ∧ Y ≤ T n y ∧ F - X ≤ k ∧ F - Y ≤ k
/-- one step off the corner diagonal, queen on that diagonal behind -/
def CL : Prop := ¬SP ∧ X ≤ T m x ∧ Y ≤ T n y ∧ Y = X + 1 ∧ F - Y ≤ k ∧ a = b ∧ a ≤ X + 1
/-- walking up a lane: the first coordinate is right -/
def LY : Prop := Y ≤ T n y ∧ F - Y ≤ k ∧
  ((T m x - 1 ≤ X ∧ X ≤ T m x + 1) ∨
   (X = T m x + 2 ∧ b ≤ Y ∧ a - X = Y - b - 1 ∧ T m (x+1) = T m x + 1) ∨
   (X = T m x - 2 ∧ b ≤ Y ∧ a - X = 1 - (Y - b) ∧ T m (x-1) = T m x - 1))
/-- walking along a lane with the queen in the cone behind -/
def CT : Prop := ¬SP ∧ X ≤ T m x ∧ T n y - 2 ≤ Y ∧ Y ≤ T n y + 2 ∧ F - X - 1 ≤ k ∧ a ≤ X ∧ b - Y ≤ X - a + 1 ∧ Y - b ≤ X - a + 1 ∧ ¬(a = X ∧ b = Y)
def YS : Prop := SP ∧ Y ≤ T n y ∧ F - Y - 1 ≤ k ∧ ((a = b ∧ (a = h ∨ a = h + 1)) ∨ (b = h ∧ 1 ≤ a ∧ a ≤ Y + 1)) ∧
  ((T m x - 1 ≤ X ∧ X ≤ T m x + 1) ∨ (T m x - 2 ≤ X ∧ X ≤ T m x + 2 ∧ b ≤ Y ∧ b < y))
def XS : Prop := SP ∧ X ≤ T m x ∧ F - X - 1 ≤ k ∧
  ((a = b ∧ (a = h ∨ a = h + 1) ∧ ((T n y - 1 ≤ Y ∧ Y ≤ T n y + 1) ∨ (T n y - 2 ≤ Y ∧ Y ≤ T n y + 2 ∧ a ≤ X ∧ a < x))) ∨
   (b = h ∧ 1 ≤ a ∧ a ≤ X + 1 ∧ (a ≤ X ∨ Y ≤ h - 2) ∧ T n y - 1 ≤ Y ∧ Y ≤ T n y + 1))
def SB : Prop := SP ∧ X ≤ T m x ∧ Y ≤ T n y ∧ X = Y ∧ F - X - 1 ≤ k ∧
  ((a = b ∧ (a = h ∨ a = h + 1) ∧ X ≤ a - 1) ∨ (b = h ∧ 1 ≤ a ∧ a ≤ X + 1 ∧ a ≤ h - 1))
def HB : Prop := SP ∧ X ≤ T m x ∧ Y ≤ T n y ∧ X = Y + 1 ∧ h - 1 ≤ Y ∧ a = b ∧ h ≤ a ∧ a ≤ X ∧ a < x ∧ a < y ∧ F - Y - 2 ≤ k
def YH : Prop := SP ∧ Y ≤ T n y ∧ T m x - 2 ≤ X ∧ X ≤ T m x + 2 ∧ a = b ∧ h ≤ a ∧
  (a ≤ Y ∨ (a = Y + 1 ∧ a ≤ X ∧ T m x - 1 ≤ X ∧ X ≤ T m x + 1 ∧ a < x)) ∧ a < y ∧ h - 1 ≤ Y ∧ X - 1 ≤ Y ∧ F - Y - 2 ≤ k
def XH : Prop := SP ∧ X ≤ T m x ∧ T n y - 2 ≤ Y ∧ Y ≤ T n y + 2 ∧ a = b ∧ h ≤ a ∧ a ≤ X ∧ a < x ∧ h - 1 ≤ X ∧ Y + 1 ≤ X ∧ F - X - 1 ≤ k
end

/-- the kings are at least five apart -/
def Apart (X Y x y : Int) : Prop := X - x ≤ -5 ∨ 5 ≤ X - x ∨ Y - y ≤ -5 ∨ 5 ≤ Y - y
def Corner4 (X Y x y : Int) : Prop := X - x = -4 ∧ Y - y = -4
/-- at least seven apart, or exactly (-6, -6) -/
def Far (X Y x y : Int) : Prop := X - x ≤ -7 ∨ 7 ≤ X - x ∨ Y - y ≤ -7 ∨ 7 ≤ Y - y ∨ (X - x = -6 ∧ Y - y = -6)

inductive Cls (m n s h F : Int) (SP : Prop) (k X Y a b x y : Int) : Prop
  | a (h1 : CA m n F k X Y x y) (d : Apart X Y x y ∨ Corner4 X Y x y)
  | l (h1 : CL m n F SP k X Y a b x y) (d : Apart X Y x y ∨ Corner4 X Y x y)
  | sb (h1 : SB m n h F SP k X Y a b x y) (d : Apart X Y x y ∨ Corner4 X Y x y)
  | hb (h1 : HB m n h F SP k X Y a b x y) (d : Apart X Y x y ∨ Corner4 X Y x y)
  | ly (h1 : LY m n F k X Y a b x y) (d : Apart X Y x y)
  | lx (h1 : LY n m F k Y X b a y x) (d : Apart X Y x y)
  | ct (h1 : CT m n F SP k X Y a b x y) (d : Apart X Y x y)
  | ys (h1 : YS m n h F SP k X Y a b x y) (d : Apart X Y x y)
  | xs (h1 : XS m n h F SP k X Y a b x y) (d : Apart X Y x y)
  | yh (h1 : YH m n h F SP k X Y a b x y) (d : Apart X Y x y)
  | xh (h1 : XH m n h F SP k X Y a b x y) (d : Apart X Y x y)

/-- what a king move by (u, v) has to satisfy -/
def KStep (m n X Y a b u v : Int) : Prop :=
  -1 ≤ u ∧ u ≤ 1 ∧ -1 ≤ v ∧ v ≤ 1 ∧ ¬(u = 0 ∧ v = 0) ∧ ¬(X + u = a ∧ Y + v = b) ∧ 0 ≤ X + u ∧ X + u < m ∧ 0 ≤ Y + v ∧ Y + v < n

/-- facts about T for a coordinate and its neighbour -/
theorem T_near {m x i : Int} (hi : -1 ≤ i ∧ i ≤ 1) :
    (i = 0 ∧ T m (x+i) = T m x) ∨ (i = 1 ∧ T m (x+i) = T m (x+1) ∧ (T m (x+1) = T m x ∨ T m (x+1) = T m x + 1)) ∨
    (i = -1 ∧ T m (x+i) = T m (x-1) ∧ (T m (x-1) = T m x ∨ T m (x-1) = T m x - 1)) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = -1) with h | h | h <;> subst h
  · left; simp
  · right; left; exact ⟨rfl, rfl, T_up m x⟩
  · right; right; exact ⟨rfl, rfl, T_dn m x⟩

/-- the lane step, for any threshold F -/
theorem ly_step {m n F k X Y a b x y : Int} (hm : 8 ≤ m) (hn : 8 ≤ n) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < n) (hX : 0 ≤ X ∧ X < m) (hY : 0 ≤ Y ∧ Y < n)
    (hc : LY m n F k X Y a b x y) (hf : Far X Y x y) :
    ∃ u, KStep m n X Y a b u 1 ∧ ∀ i j, -1 ≤ i ∧ i ≤ 1 → -1 ≤ j ∧ j ≤ 1 → 0 ≤ x + i ∧ x + i < m → 0 ≤ y + j ∧ y + j < n →
      LY m n F (k-1) (X+u) (Y+1) a b (x+i) (y+j) ∧ Apart (X+u) (Y+1) (x+i) (y+j) := by
  obtain ⟨c1, c2, c3⟩ := hc
  have tx := T_bd hm hx.1 hx.2
  have ty := T_bd hn hy.1 hy.2
  unfold Far at hf
  have hfar : Y - y ≤ -7 := by omega
  refine ⟨if X < T m x then (if X + 1 = a ∧ Y + 1 = b then 0 else 1) else if T m x < X then (if X - 1 = a ∧ Y + 1 = b then 0 else -1)
    else (if X = a ∧ Y + 1 = b then 1 else 0), ?_, ?_⟩
  · unfold KStep; repeat' split
    all_goals omega
  · intro i j hi hj hxi hyj
    have ny := T_near (m := n) (x := y) hj
    have ty' := T_bd hn hyj.1 hyj.2
    have tx' := T_bd hm hxi.1 hxi.2
    refine ⟨⟨by omega, by omega, ?_⟩, by unfold Apart; omega⟩
    have nx := T_near (m := m) (x := x) hi
    clear ny ty ty' tx' hyj hY hX hf hfar hj hn hy tx hxi hx hm
    rcases nx with ⟨h, e⟩ | ⟨h, e, f⟩ | ⟨h, e, f⟩
    · rw [e]; clear c1 c2
      subst h
      generalize T m x = t at *
      left
      repeat' split
      all_goals omega
    · have e2 : T m (x + i - 1) = T m x := by subst h; congr 1; omega
      rw [e, e2]; clear e e2 c1 c2
      generalize T m (x + 1) = t1 at *
      generalize T m x = t at *
      rcases f with f | f
      all_goals subst f
      all_goals rcases c3 with c3 | c3 | c3
      all_goals repeat' split
      all_goals first | (left; omega) | (right; right; omega)
    · have e2 : T m (x + i + 1) = T m x := by subst h; congr 1; omega
      rw [e, e2]; clear e e2 c1 c2
      generalize T m (x - 1) = t1 at *
      generalize T m x = t at *
      rcases f with f | f
      all_goals subst f
      all_goals rcases c3 with c3 | c3 | c3
      all_goals repeat' split
      all_goals first | (left; omega) | (right; left; omega)

end QMate
