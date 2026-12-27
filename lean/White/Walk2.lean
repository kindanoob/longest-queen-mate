import White.Walk
namespace QMate

/-- a move by at most one square on each axis when White's king is at least two behind on both -/
theorem back2 {m n X Y x y : Int} (hm : 8 ≤ m) (hn : 8 ≤ n) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < n)
    (h1 : X ≤ T m x - 2) (h2 : Y ≤ T n y - 2) (hf : Far X Y x y) {u v i j : Int} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) (huv : 1 ≤ u + v)
    (hi : -1 ≤ i ∧ i ≤ 1) (hj : -1 ≤ j ∧ j ≤ 1) :
    X + u ≤ T m (x+i) ∧ Y + v ≤ T n (y+j) ∧ (Apart (X+u) (Y+v) (x+i) (y+j) ∨ Corner4 (X+u) (Y+v) (x+i) (y+j)) := by
  have tx := T_bd hm hx.1 hx.2
  have ty := T_bd hn hy.1 hy.2
  have nx := T_near (m := m) (x := x) hi
  have ny := T_near (m := n) (x := y) hj
  refine ⟨by omega, by omega, ?_⟩
  unfold Far at hf; unfold Apart Corner4
  clear nx ny
  generalize T m x = t at *
  generalize T n y = t' at *
  omega

theorem kstep_mk {m n X Y a b u v x y : Int} (hm : 8 ≤ m) (hn : 8 ≤ n) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < n) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h1 : X ≤ T m x - 2) (h2 : Y ≤ T n y - 2) (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) (huv : 1 ≤ u + v) (hb : ¬(X + u = a ∧ Y + v = b)) :
    KStep m n X Y a b u v := by
  have tx := T_bd hm hx.1 hx.2
  have ty := T_bd hn hy.1 hy.2
  unfold KStep; omega

/-- all replies stay in the classes -/
def Closed (m n s h F : Int) (SP : Prop) (k X Y a b x y : Int) : Prop :=
  ∀ i j, -1 ≤ i ∧ i ≤ 1 → -1 ≤ j ∧ j ≤ 1 → 0 ≤ x + i ∧ x + i < m → 0 ≤ y + j ∧ y + j < n → Cls m n s h F SP k X Y a b (x+i) (y+j)

/-- White has a king move after which every reply stays in the classes -/
def KingMove (m n s h F : Int) (SP : Prop) (k X Y a b x y : Int) : Prop :=
  ∃ u v, KStep m n X Y a b u v ∧ Closed m n s h F SP (k-1) (X+u) (Y+v) a b x y

section
variable {m n s h F : Int} {SP : Prop} {k X Y a b x y : Int}

theorem step_ly (S : Shape m n s h F SP) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < n) (hX : 0 ≤ X ∧ X < m) (hY : 0 ≤ Y ∧ Y < n)
    (hf : Far X Y x y) (hc : LY m n F k X Y a b x y) : KingMove m n s h F SP k X Y a b x y := by
  have := S.m8; have := S.mn
  obtain ⟨u, hu, H⟩ := ly_step (by omega) (by omega) hx hy hX hY hc hf
  exact ⟨u, 1, hu, fun i j a b c d => .ly (H i j a b c d).1 (H i j a b c d).2⟩

theorem step_lx (S : Shape m n s h F SP) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < n) (hX : 0 ≤ X ∧ X < m) (hY : 0 ≤ Y ∧ Y < n)
    (hf : Far X Y x y) (hc : LY n m F k Y X b a y x) : KingMove m n s h F SP k X Y a b x y := by
  have := S.m8; have := S.mn
  obtain ⟨u, hu, H⟩ := ly_step (by omega) (by omega) hy hx hY hX hc (by unfold Far at *; omega)
  refine ⟨1, u, by unfold KStep at *; omega, fun i j a b c d => .lx (H j i b a d c).1 ?_⟩
  have := (H j i b a d c).2
  unfold Apart at *; omega

theorem step_ct (S : Shape m n s h F SP) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < n) (hX : 0 ≤ X ∧ X < m) (hY : 0 ≤ Y ∧ Y < n)
    (hf : Far X Y x y) (hc : CT m n F SP k X Y a b x y) : KingMove m n s h F SP k X Y a b x y := by
  have m8 := S.m8; have mn := S.mn
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := hc
  have tx := T_bd m8 hx.1 hx.2
  have ty := T_bd (by omega) hy.1 hy.2
  unfold Far at hf
  have hfar : X - x ≤ -7 := by omega
  clear hf
  refine ⟨1, if Y < T n y then 1 else if T n y < Y then -1 else 0, ?_, ?_⟩
  · unfold KStep; repeat' split
    all_goals omega
  · intro i j hi hj hxi hyj
    have ny := T_near (m := n) (x := y) hj
    have tx' := T_bd m8 hxi.1 hxi.2
    refine .ct ⟨c0, by omega, ?_, ?_, by omega, by omega, ?_, ?_, by omega⟩ (by unfold Apart; omega)
    all_goals clear tx tx' hx hy hxi hyj
    all_goals repeat' split
    all_goals omega

theorem step_ca (S : Shape m n s h F SP) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < n) (hX : 0 ≤ X ∧ X < m) (hY : 0 ≤ Y ∧ Y < n)
    (hf : Far X Y x y) (hc : CA m n F k X Y x y) (hd : ¬(SP ∧ X = Y ∧ k = F - X ∧ a = X + 1 ∧ b = Y + 1)) : KingMove m n s h F SP k X Y a b x y := by
  have m8 := S.m8; have mn := S.mn
  obtain ⟨c1, c2, c3, c4⟩ := hc
  by_cases d1 : T m x - 1 ≤ X
  · exact step_ly S hx hy hX hY hf ⟨c2, c4, Or.inl (by omega)⟩
  by_cases d2 : T n y - 1 ≤ Y
  · exact step_lx S hx hy hX hY hf ⟨c1, c3, Or.inl (by omega)⟩
  have b2 := fun u v i j hu hv huv hi hj => back2 (X := X) (Y := Y) (u := u) (v := v) (i := i) (j := j) m8 (by omega) hx hy (by omega) (by omega) hf hu hv huv hi hj
  have km := fun u v hu hv huv hb => kstep_mk (X := X) (Y := Y) (a := a) (b := b) (u := u) (v := v) m8 (by omega) hx hy hX.1 hY.1 (by omega) (by omega) hu hv huv hb
  by_cases hb : a = X + 1 ∧ b = Y + 1
  · by_cases e : X = Y
    · by_cases ek : k = F - X
      · by_cases sp : SP
        · exact absurd ⟨sp, e, ek, hb.1, hb.2⟩ hd
        · refine ⟨0, 1, km 0 1 (by omega) (by omega) (by omega) (by omega), fun i j hi hj hxi hyj => ?_⟩
          have := b2 0 1 i j (by omega) (by omega) (by omega) hi hj
          exact .l ⟨sp, this.1, this.2.1, by omega, by omega, by omega, by omega⟩ this.2.2
      · refine ⟨1, 0, km 1 0 (by omega) (by omega) (by omega) (by omega), fun i j hi hj hxi hyj => ?_⟩
        have := b2 1 0 i j (by omega) (by omega) (by omega) hi hj
        exact .a ⟨this.1, this.2.1, by omega, by omega⟩ this.2.2
    · by_cases e2 : X < Y
      · refine ⟨1, 0, km 1 0 (by omega) (by omega) (by omega) (by omega), fun i j hi hj hxi hyj => ?_⟩
        have := b2 1 0 i j (by omega) (by omega) (by omega) hi hj
        exact .a ⟨this.1, this.2.1, by omega, by omega⟩ this.2.2
      · refine ⟨0, 1, km 0 1 (by omega) (by omega) (by omega) (by omega), fun i j hi hj hxi hyj => ?_⟩
        have := b2 0 1 i j (by omega) (by omega) (by omega) hi hj
        exact .a ⟨this.1, this.2.1, by omega, by omega⟩ this.2.2
  · refine ⟨1, 1, km 1 1 (by omega) (by omega) (by omega) (by omega), fun i j hi hj hxi hyj => ?_⟩
    have := b2 1 1 i j (by omega) (by omega) (by omega) hi hj
    exact .a ⟨this.1, this.2.1, by omega, by omega⟩ this.2.2

theorem step_cl (S : Shape m n s h F SP) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < n) (hX : 0 ≤ X ∧ X < m) (hY : 0 ≤ Y ∧ Y < n)
    (hf : Far X Y x y) (hc : CL m n F SP k X Y a b x y) : KingMove m n s h F SP k X Y a b x y := by
  have m8 := S.m8; have mn := S.mn
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := hc
  by_cases d1 : T m x - 1 ≤ X
  · exact step_ly S hx hy hX hY hf ⟨c2, c4, Or.inl (by omega)⟩
  by_cases d2 : T n y - 1 ≤ Y
  · by_cases ea : a = X + 1
    · -- the queen is directly to the right: step past her
      have tx := T_bd m8 hx.1 hx.2
      have ty := T_bd (by omega) hy.1 hy.2
      unfold Far at hf
      have hfar : X - x ≤ -7 := by omega
      refine ⟨1, 1, by unfold KStep; omega, fun i j hi hj hxi hyj => ?_⟩
      have ny := T_near (m := n) (x := y) hj
      have tx' := T_bd m8 hxi.1 hxi.2
      exact .ct ⟨c0, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩ (by unfold Apart; omega)
    · exact step_ct S hx hy hX hY hf ⟨c0, c1, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨1, 1, kstep_mk m8 (by omega) hx hy hX.1 hY.1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), fun i j hi hj hxi hyj => ?_⟩
  have := back2 (X := X) (Y := Y) (u := 1) (v := 1) (i := i) (j := j) m8 (by omega) hx hy (by omega) (by omega) hf (by omega) (by omega) (by omega) hi hj
  exact .l ⟨c0, this.1, this.2.1, by omega, by omega, c5, by omega⟩ this.2.2

end
end QMate
