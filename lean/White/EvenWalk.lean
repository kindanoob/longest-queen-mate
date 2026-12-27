import White.Walk3
/-!
Boards with m = n = 2s.  The bound is 3s - 3, and one more on 8×8.  From 10×10 on, White's king may have no move to spare when he starts
in the corner or next to it.  If the queen stands badly there, she moves first: to a central square, or to rank s+1 when Black's king stands above it.
-/
namespace QMate

section
variable (m s k X Y a b x y : Int)

/-- White's king is behind on both axes, no move lost; the three cases say why a queen in the way does no harm -/
def EA : Prop := X ≤ T m x ∧ Y ≤ T m y ∧ 3*s-3-X ≤ k ∧ 3*s-3-Y ≤ k ∧
  ((3*s-3-X < k ∧ 3*s-3-Y < k) ∨
   (X ≠ Y ∧ ¬(Y = X+1 ∧ b = a+1 ∧ X < a ∧ b ≤ s-2) ∧ ¬(X = Y+1 ∧ a = b+1 ∧ Y < b ∧ a ≤ s-2)) ∨
   (X = Y ∧ a ≠ b ∧ (s-1 ≤ a ∨ s-1 ≤ b)))
/-- good central squares for the queen -/
def GQ : Prop := (a = s ∧ s ≤ b ∧ b ≤ m-2) ∨ (b = s ∧ s ≤ a ∧ a ≤ m-2) ∨ (a = s+1 ∧ b = s+2) ∨ (a = s+2 ∧ b = s+1) ∨
  (a = s-1 ∧ b = s+1) ∨ (a = s+1 ∧ b = s-1) ∨ (a = s+2 ∧ b = s+2)
/-- one move lost, queen on a good square -/
def EG : Prop := 10 ≤ m ∧ X ≤ T m x ∧ Y ≤ T m y ∧ 3*s-4-X ≤ k ∧ 3*s-4-Y ≤ k ∧ GQ m s a b
def EGY : Prop := Y ≤ T m y ∧ 3*s-4-Y ≤ k ∧ GQ m s a b ∧
  ((T m x - 1 ≤ X ∧ X ≤ T m x + 1) ∨ (T m x - 2 ≤ X ∧ X ≤ T m x + 2 ∧ b ≤ Y))
/-- one move lost, queen on rank s+1, Black's king above that rank -/
def EO : Prop := X ≤ T m x ∧ Y ≤ T m y ∧ 3*s-4-X ≤ k ∧ 3*s-4-Y ≤ k ∧ b = s+1 ∧ a ≤ s-3 ∧ s+2 ≤ y ∧ Y-1 ≤ X
def EOY : Prop := Y ≤ T m y ∧ 3*s-4-Y ≤ k ∧ b = s+1 ∧ s+2 ≤ y ∧
  ((T m x - 1 ≤ X ∧ X ≤ T m x + 1) ∨ (T m x - 2 ≤ X ∧ X ≤ T m x + 2 ∧ b ≤ Y))
def EOX : Prop := X ≤ T m x ∧ 3*s-4-X ≤ k ∧ b = s+1 ∧ s+2 ≤ y ∧ a < X ∧ T m y - 2 ≤ Y ∧ Y ≤ T m y + 2
/-- the start: White's king in the corner, or next to it with the queen on his diagonal -/
def EQ0 : Prop := 10 ≤ m ∧ 3*s-3-X ≤ k ∧ X = 0 ∧ ((Y = 0 ∧ (a = b ∨ (a < b ∧ b ≤ s-2))) ∨ (Y = 1 ∧ b = a+1 ∧ 1 ≤ a ∧ b ≤ s-2))
/-- Black's king guards the good squares the queen would go to, so White's king moves first -/
def Stuck : Prop := (b = a+2 ∧ x = s ∧ y = s+1) ∨ (b = a+1 ∧ x = s+1 ∧ y = s+1)
/-- after one king move out of the stuck position -/
def EQ1 : Prop := 10 ≤ m ∧ 3*s-3-X ≤ k ∧ X = 1 ∧ ((Y = 1 ∧ a < b ∧ b ≤ a+2 ∧ b ≤ s-2) ∨ (Y = 2 ∧ b = a+1 ∧ 2 ≤ a ∧ b ≤ s-2)) ∧ ¬Stuck s a b x y
end

inductive Half (m s k X Y a b x y : Int) : Prop
  | a (h : EA m s k X Y a b x y) (d : Apart X Y x y ∨ Corner4 X Y x y)
  | g (h : EG m s k X Y a b x y) (d : Apart X Y x y ∨ Corner4 X Y x y)
  | o (h : EO m s k X Y a b x y) (d : Apart X Y x y ∨ Corner4 X Y x y)
  | hb (h : HB m m s (3*s-3) True k X Y a b x y) (d : Apart X Y x y ∨ Corner4 X Y x y)
  | q0 (h : EQ0 m s k X Y a b) (d : Apart X Y x y ∨ Corner4 X Y x y)
  | q1 (h : EQ1 m s k X Y a b x y) (d : Apart X Y x y ∨ Corner4 X Y x y)
  | ly (h : LY m m (3*s-3) k X Y a b x y) (d : Apart X Y x y)
  | gy (h : EGY m s k X Y a b x y) (d : Apart X Y x y)
  | oy (h : EOY m s k X Y b x y) (d : Apart X Y x y)
  | ox (h : EOX m s k X Y a b x y) (d : Apart X Y x y)
  | yh (h : YH m m s (3*s-3) True k X Y a b x y) (d : Apart X Y x y)
  | xh (h : XH m m s (3*s-3) True k X Y a b x y) (d : Apart X Y x y)

/-- one of the types, or its mirror image in the long diagonal -/
def ClsE (m s k X Y a b x y : Int) : Prop := Half m s k X Y a b x y ∨ Half m s k Y X b a y x

/-- all legal replies stay in the types -/
def ClosedE (m s k X Y a b x y : Int) : Prop :=
  ∀ i j, -1 ≤ i ∧ i ≤ 1 → -1 ≤ j ∧ j ≤ 1 → ¬(i = 0 ∧ j = 0) → 0 ≤ x + i ∧ x + i < m → 0 ≤ y + j ∧ y + j < m →
    (x + i = a → X = a) → (y + j = b → Y = b) → ClsE m s k X Y a b (x+i) (y+j)

/-- a king move after which every legal reply stays in the types -/
def KingE (m s k X Y a b x y : Int) : Prop :=
  ∃ u v, KStep m m X Y a b u v ∧ ClosedE m s (k-1) (X+u) (Y+v) a b x y

theorem ClsE.swap {m s k X Y a b x y : Int} (h : ClsE m s k Y X b a y x) : ClsE m s k X Y a b x y := h.symm
theorem KingE.swap {m s k X Y a b x y : Int} (h : KingE m s k Y X b a y x) : KingE m s k X Y a b x y := by
  obtain ⟨u, v, h1, h2⟩ := h
  exact ⟨v, u, by unfold KStep at *; omega, fun i j a b c d e f g => (h2 j i b a (by omega) e d g f).swap⟩

section
variable {m s k X Y a b x y : Int}

theorem kingE_mk (u v : Int) (h : KStep m m X Y a b u v)
    (H : ∀ i j, -1 ≤ i ∧ i ≤ 1 → -1 ≤ j ∧ j ≤ 1 → 0 ≤ x + i ∧ x + i < m → 0 ≤ y + j ∧ y + j < m → (y + j = b → Y + v = b) →
      Half m s (k-1) (X+u) (Y+v) a b (x+i) (y+j)) : KingE m s k X Y a b x y :=
  ⟨u, v, h, fun i j a b _ c d _ f => Or.inl (H i j a b c d f)⟩

theorem stepE_ly (hm : 8 ≤ m) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < m) (hX : 0 ≤ X ∧ X < m) (hY : 0 ≤ Y ∧ Y < m)
    (hf : Far X Y x y) (hc : LY m m (3*s-3) k X Y a b x y) : KingE m s k X Y a b x y := by
  obtain ⟨u, hu, H⟩ := ly_step hm hm hx hy hX hY hc hf
  exact kingE_mk u 1 hu fun i j a b c d _ => .ly (H i j a b c d).1 (H i j a b c d).2

theorem Far.swap {X Y x y : Int} (h : Far X Y x y) : Far Y X y x := by unfold Far at *; omega

theorem stepE_a (hm : 8 ≤ m) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < m) (hX : 0 ≤ X ∧ X < m) (hY : 0 ≤ Y ∧ Y < m)
    (hf : Far X Y x y) (hc : EA m s k X Y a b x y) : KingE m s k X Y a b x y := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  by_cases d1 : T m x - 1 ≤ X
  · exact stepE_ly hm hx hy hX hY hf ⟨c2, c4, Or.inl (by omega)⟩
  by_cases d2 : T m y - 1 ≤ Y
  · exact (stepE_ly hm hy hx hY hX hf.swap ⟨c1, c3, Or.inl (by omega)⟩).swap
  have b2 := fun u v i j hu hv huv hi hj => back2 (X := X) (Y := Y) (u := u) (v := v) (i := i) (j := j) hm hm hx hy (by omega) (by omega) hf hu hv huv hi hj
  have km := fun u v hu hv huv hb => kstep_mk (X := X) (Y := Y) (a := a) (b := b) (u := u) (v := v) hm hm hx hy hX.1 hY.1 (by omega) (by omega) hu hv huv hb
  by_cases hb : a = X + 1 ∧ b = Y + 1
  · by_cases e : X ≤ Y
    · refine kingE_mk 1 0 (km 1 0 (by omega) (by omega) (by omega) (by omega)) fun i j hi hj hxi hyj _ => ?_
      have := b2 1 0 i j (by omega) (by omega) (by omega) hi hj
      exact .a ⟨this.1, this.2.1, by omega, by omega, by clear b2 km this hx hy hxi hyj hi hj; omega⟩ this.2.2
    · refine kingE_mk 0 1 (km 0 1 (by omega) (by omega) (by omega) (by omega)) fun i j hi hj hxi hyj _ => ?_
      have := b2 0 1 i j (by omega) (by omega) (by omega) hi hj
      exact .a ⟨this.1, this.2.1, by omega, by omega, by clear b2 km this hx hy hxi hyj hi hj; omega⟩ this.2.2
  · refine kingE_mk 1 1 (km 1 1 (by omega) (by omega) (by omega) (by omega)) fun i j hi hj hxi hyj _ => ?_
    have := b2 1 1 i j (by omega) (by omega) (by omega) hi hj
    exact .a ⟨this.1, this.2.1, by omega, by omega, by clear b2 km this hx hy hxi hyj hi hj; omega⟩ this.2.2

theorem stepE_gy (h2 : m = 2*s) (hm : 8 ≤ m) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < m) (hX : 0 ≤ X ∧ X < m) (hY : 0 ≤ Y ∧ Y < m)
    (hf : Far X Y x y) (hc : EGY m s k X Y a b x y) : KingE m s k X Y a b x y := by
  obtain ⟨c1, c2, c3, c4⟩ := hc
  have tx := T_bd hm hx.1 hx.2
  have ty := T_bd hm hy.1 hy.2
  unfold Far at hf
  have hfar : Y - y ≤ -7 := by omega
  clear hf
  refine kingE_mk (if X < T m x then (if X + 1 = a ∧ Y + 1 = b then 0 else 1) else if T m x < X then (if X - 1 = a ∧ Y + 1 = b then 0 else -1)
    else (if X = a ∧ Y + 1 = b then 1 else 0)) 1 ?_ ?_
  · unfold KStep; clear c3 c4; repeat' split
    all_goals omega
  · intro i j hi hj hxi hyj _
    have ny := T_near (m := m) (x := y) hj
    have ty' := T_bd hm hyj.1 hyj.2
    have nx := T_near (m := m) (x := x) hi
    have nx' : T m x - 1 ≤ T m (x+i) ∧ T m (x+i) ≤ T m x + 1 := by omega
    refine .gy ⟨by omega, by omega, c3, ?_⟩ (by unfold Apart; omega)
    clear nx ny ty ty' hyj hY hX c1 c2 hfar hj hi c3 hy
    generalize T m (x + i) = t1 at *
    generalize T m x = t at *
    clear hxi hx tx
    repeat' split
    all_goals omega

theorem stepE_oy (h2 : m = 2*s) (hm : 8 ≤ m) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < m) (hX : 0 ≤ X ∧ X < m) (hY : 0 ≤ Y ∧ Y < m)
    (hf : Far X Y x y) (hc : EOY m s k X Y b x y) : KingE m s k X Y a b x y := by
  obtain ⟨c1, c2, c3, c5, c4⟩ := hc
  have tx := T_bd hm hx.1 hx.2
  have ty := T_bd hm hy.1 hy.2
  unfold Far at hf
  have hfar : Y - y ≤ -7 := by omega
  clear hf
  refine kingE_mk (if X < T m x then (if X + 1 = a ∧ Y + 1 = b then 0 else 1) else if T m x < X then (if X - 1 = a ∧ Y + 1 = b then 0 else -1)
    else (if X = a ∧ Y + 1 = b then 1 else 0)) 1 ?_ ?_
  · unfold KStep; clear c3 c4; repeat' split
    all_goals omega
  · intro i j hi hj hxi hyj hr
    have ny := T_near (m := m) (x := y) hj
    have ty' := T_bd hm hyj.1 hyj.2
    have nx := T_near (m := m) (x := x) hi
    have nx' : T m x - 1 ≤ T m (x+i) ∧ T m (x+i) ≤ T m x + 1 := by omega
    refine .oy ⟨by omega, by omega, c3, by clear nx ny tx ty ty' c4 nx'; omega, ?_⟩ (by unfold Apart; omega)
    clear nx ny ty ty' hyj hY hX c1 c2 hfar hj hi c3 hy hr c5
    generalize T m (x + i) = t1 at *
    generalize T m x = t at *
    clear hxi hx tx
    repeat' split
    all_goals omega

theorem stepE_ox (h2 : m = 2*s) (hm : 8 ≤ m) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < m) (hX : 0 ≤ X ∧ X < m) (hY : 0 ≤ Y ∧ Y < m)
    (hf : Far X Y x y) (hc : EOX m s k X Y a b x y) : KingE m s k X Y a b x y := by
  obtain ⟨c1, c2, c3, c5, c4, c6, c7⟩ := hc
  have tx := T_bd hm hx.1 hx.2
  have ty := T_bd hm hy.1 hy.2
  have ey : T m y = y - 2 := by unfold T tt; rw [ite_eq_left (by omega)]; omega
  rw [ey] at c6 c7
  unfold Far at hf
  have hfar : X - x ≤ -7 := by omega
  clear hf
  refine kingE_mk 1 (if Y < y - 2 then 1 else if y - 2 < Y then (if Y = s+2 ∧ y = s+2 then 0 else -1) else 0) ?_ ?_
  · unfold KStep; repeat' split
    all_goals omega
  · intro i j hi hj hxi hyj hr
    have nx := T_near (m := m) (x := x) hi
    have tx' := T_bd hm hxi.1 hxi.2
    have hy2 : s + 2 ≤ y + j := by
      clear nx tx ty tx'
      revert hr; repeat' split
      all_goals intro hr; omega
    have ey' : T m (y+j) = y + j - 2 := by unfold T tt; rw [ite_eq_left (by omega)]; omega
    refine .ox ⟨by omega, by omega, c3, hy2, by omega, ?_, ?_⟩ (by unfold Apart; omega)
    all_goals rw [ey']; clear nx tx ty tx' hr ey' ey
    all_goals repeat' split
    all_goals omega
end
end QMate
