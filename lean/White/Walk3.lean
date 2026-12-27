import White.Walk2
namespace QMate
section
variable {m n s h F : Int} {SP : Prop} {k X Y a b x y : Int}

/-- in the special shapes the rank h is not far above the middle of either axis -/
theorem sp_facts (S : Shape m n s h F SP) (sp : SP) : m + 1 ≤ 2 * h + 1 ∧ n + 1 ≤ 2 * h + 2 ∧ h + 1 ≤ m - 1 ∧ m ≤ n ∧ n ≤ m + 2 ∧ s ≤ h ∧ 4 ≤ s := by
  have h1 := S.sp.mp sp
  have := S.m8; have := S.mn; have := S.hs; have := S.hh; have := S.ne
  omega

theorem step_ys (S : Shape m n s h F SP) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < n) (hX : 0 ≤ X ∧ X < m) (hY : 0 ≤ Y ∧ Y < n)
    (hf : Far X Y x y) (hc : YS m n h F SP k X Y a b x y) : KingMove m n s h F SP k X Y a b x y := by
  have m8 := S.m8; have mn := S.mn
  obtain ⟨sp, c1, c2, c3, c4⟩ := hc
  have tx := T_bd m8 hx.1 hx.2
  have ty := T_bd (by omega) hy.1 hy.2
  unfold Far at hf
  have hfar : Y - y ≤ -7 := by omega
  clear hf
  refine ⟨if X < T m x then (if X + 1 = a ∧ Y + 1 = b then 0 else 1) else if T m x < X then (if X - 1 = a ∧ Y + 1 = b then 0 else -1)
    else (if X = a ∧ Y + 1 = b then 1 else 0), 1, ?_, ?_⟩
  · unfold KStep; clear c3 c4; repeat' split
    all_goals omega
  · intro i j hi hj hxi hyj
    have ny := T_near (m := n) (x := y) hj
    have ty' := T_bd (by omega) hyj.1 hyj.2
    have tx' := T_bd m8 hxi.1 hxi.2
    have nx := T_near (m := m) (x := x) hi
    have nx' : T m x - 1 ≤ T m (x+i) ∧ T m (x+i) ≤ T m x + 1 := by omega
    have hby : b ≤ Y + 1 → b < y + j := by omega
    refine .ys ⟨sp, by omega, by omega, by clear c4 tx ty nx ny ty' tx' nx' hxi hyj hx hy; omega, ?_⟩ (by unfold Apart; omega)
    clear nx ny ty ty' tx' hyj hY hX c1 c2 hfar hj hi
    generalize T m (x + i) = t1 at *
    generalize T m x = t at *
    clear c3 hxi hx tx
    by_cases hb : b ≤ Y + 1
    · have hby := hby hb
      clear hy
      rcases c4 with c4 | c4
      all_goals repeat' split
      all_goals first | (left; omega) | (right; omega)
    · have c4' : t - 1 ≤ X ∧ X ≤ t + 1 := by omega
      clear c4 hby hy
      left
      repeat' split
      all_goals omega

theorem step_yh (S : Shape m n s h F SP) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < n) (hX : 0 ≤ X ∧ X < m) (hY : 0 ≤ Y ∧ Y < n)
    (hf : Far X Y x y) (hc : YH m n h F SP k X Y a b x y) : KingMove m n s h F SP k X Y a b x y := by
  have m8 := S.m8; have mn := S.mn
  obtain ⟨sp, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := hc
  have tx := T_bd m8 hx.1 hx.2
  have ty := T_bd (by omega) hy.1 hy.2
  unfold Far at hf
  have hfar : Y - y ≤ -7 := by omega
  clear hf
  refine ⟨if X < T m x then (if X + 1 = a ∧ Y + 1 = b then 0 else 1) else if T m x < X then (if X - 1 = a ∧ Y + 1 = b then 0 else -1)
    else (if X = a ∧ Y + 1 = b then 1 else 0), 1, ?_, ?_⟩
  · unfold KStep; repeat' split
    all_goals omega
  · intro i j hi hj hxi hyj
    have ny := T_near (m := n) (x := y) hj
    have ty' := T_bd (by omega) hyj.1 hyj.2
    have tx' := T_bd m8 hxi.1 hxi.2
    have nx := T_near (m := m) (x := x) hi
    have nx' : T m x - 1 ≤ T m (x+i) ∧ T m (x+i) ≤ T m x + 1 := by omega
    refine .yh ⟨sp, by omega, ?_, ?_, c4, c5, Or.inl (by omega), by omega, by omega, ?_, by omega⟩ (by unfold Apart; omega)
    all_goals clear nx ny ty ty' tx' hyj hY hX c1
    all_goals generalize T m (x + i) = t1 at *
    all_goals generalize T m x = t at *
    all_goals clear hxi hx tx
    all_goals repeat' split
    all_goals omega

theorem step_xs (S : Shape m n s h F SP) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < n) (hX : 0 ≤ X ∧ X < m) (hY : 0 ≤ Y ∧ Y < n)
    (hf : Far X Y x y) (hc : XS m n h F SP k X Y a b x y) : KingMove m n s h F SP k X Y a b x y := by
  have m8 := S.m8; have mn := S.mn
  obtain ⟨sp, c1, c2, c3⟩ := hc
  have tx := T_bd m8 hx.1 hx.2
  have ty := T_bd (by omega) hy.1 hy.2
  unfold Far at hf
  have hfar : X - x ≤ -7 := by omega
  clear hf
  refine ⟨1, if Y < T n y then (if X + 1 = a ∧ Y + 1 = b then 0 else 1) else if T n y < Y then (if X + 1 = a ∧ Y - 1 = b then 0 else -1)
    else (if X + 1 = a ∧ Y = b then 1 else 0), ?_, ?_⟩
  · unfold KStep; clear c3; repeat' split
    all_goals omega
  · intro i j hi hj hxi hyj
    have ny := T_near (m := n) (x := y) hj
    have ty' := T_bd (by omega) hyj.1 hyj.2
    have tx' := T_bd m8 hxi.1 hxi.2
    have nx := T_near (m := m) (x := x) hi
    have ny' : T n y - 1 ≤ T n (y+j) ∧ T n (y+j) ≤ T n y + 1 := by omega
    refine .xs ⟨sp, by omega, by omega, ?_⟩ (by unfold Apart; omega)
    clear nx ny ty ty' tx' hyj hY hX c1 c2
    generalize T n (y + j) = t1 at *
    generalize T n y = t at *
    clear hxi hx tx
    rcases c3 with c3 | c3
    · left; refine ⟨c3.1, c3.2.1, ?_⟩
      repeat' split
      all_goals omega
    · right; refine ⟨c3.1, c3.2.1, by omega, Or.inl (by omega), ?_⟩
      repeat' split
      all_goals omega

theorem step_xh (S : Shape m n s h F SP) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < n) (hX : 0 ≤ X ∧ X < m) (hY : 0 ≤ Y ∧ Y < n)
    (hf : Far X Y x y) (hc : XH m n h F SP k X Y a b x y) : KingMove m n s h F SP k X Y a b x y := by
  have m8 := S.m8; have mn := S.mn
  obtain ⟨sp, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := hc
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
    have ty' := T_bd (by omega) hyj.1 hyj.2
    have tx' := T_bd m8 hxi.1 hxi.2
    have nx := T_near (m := m) (x := x) hi
    have ny' : T n y - 1 ≤ T n (y+j) ∧ T n (y+j) ≤ T n y + 1 := by omega
    refine .xh ⟨sp, by omega, ?_, ?_, c4, c5, by omega, by omega, by omega, ?_, by omega⟩ (by unfold Apart; omega)
    all_goals clear nx ny ty ty' tx' hyj hY hX c1
    all_goals generalize T n (y + j) = t1 at *
    all_goals generalize T n y = t at *
    all_goals clear hxi hx tx
    all_goals repeat' split
    all_goals omega

theorem step_hb (S : Shape m n s h F SP) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < n) (hX : 0 ≤ X ∧ X < m) (hY : 0 ≤ Y ∧ Y < n)
    (hf : Far X Y x y) (hc : HB m n h F SP k X Y a b x y) : KingMove m n s h F SP k X Y a b x y := by
  have m8 := S.m8; have mn := S.mn
  obtain ⟨sp, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := hc
  by_cases d1 : T m x - 1 ≤ X
  · exact step_yh S hx hy hX hY hf ⟨sp, c2, by omega, by omega, c5, c6, by omega, c9, c4, by omega, c10⟩
  by_cases d2 : T n y - 1 ≤ Y
  · exact step_xh S hx hy hX hY hf ⟨sp, c1, by omega, by omega, c5, c6, c7, c8, by omega, by omega, by omega⟩
  have sf := sp_facts S sp
  have tx := T_bd m8 hx.1 hx.2
  have ty := T_bd (by omega) hy.1 hy.2
  refine ⟨1, 1, kstep_mk m8 (by omega) hx hy hX.1 hY.1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), fun i j hi hj hxi hyj => ?_⟩
  have := back2 (X := X) (Y := Y) (u := 1) (v := 1) (i := i) (j := j) m8 (by omega) hx hy (by omega) (by omega) hf (by omega) (by omega) (by omega) hi hj
  exact .hb ⟨sp, this.1, this.2.1, by omega, by omega, c5, c6, by omega, by omega, by omega, by omega⟩ this.2.2

theorem step_sb (S : Shape m n s h F SP) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < n) (hX : 0 ≤ X ∧ X < m) (hY : 0 ≤ Y ∧ Y < n)
    (hf : Far X Y x y) (hc : SB m n h F SP k X Y a b x y) : KingMove m n s h F SP k X Y a b x y := by
  have m8 := S.m8; have mn := S.mn
  obtain ⟨sp, c1, c2, c3, c4, c5⟩ := hc
  by_cases d1 : T m x - 1 ≤ X
  · exact step_ys S hx hy hX hY hf ⟨sp, c2, by omega, by omega, Or.inl (by omega)⟩
  by_cases d2 : T n y - 1 ≤ Y
  · exact step_xs S hx hy hX hY hf ⟨sp, c1, by omega, by omega⟩
  have sf := sp_facts S sp
  have tx := T_bd m8 hx.1 hx.2
  have ty := T_bd (by omega) hy.1 hy.2
  by_cases hb : a = X + 1 ∧ b = Y + 1
  · refine ⟨1, 0, kstep_mk m8 (by omega) hx hy hX.1 hY.1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), fun i j hi hj hxi hyj => ?_⟩
    have := back2 (X := X) (Y := Y) (u := 1) (v := 0) (i := i) (j := j) m8 (by omega) hx hy (by omega) (by omega) hf (by omega) (by omega) (by omega) hi hj
    exact .hb ⟨sp, this.1, this.2.1, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩ this.2.2
  · refine ⟨1, 1, kstep_mk m8 (by omega) hx hy hX.1 hY.1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), fun i j hi hj hxi hyj => ?_⟩
    have := back2 (X := X) (Y := Y) (u := 1) (v := 1) (i := i) (j := j) m8 (by omega) hx hy (by omega) (by omega) hf (by omega) (by omega) (by omega) hi hj
    exact .sb ⟨sp, this.1, this.2.1, by omega, by omega, by omega⟩ this.2.2

/-- the one position type in which the queen may have to move first: she stands on the corner diagonal, directly in front of White's king -/
theorem step_diag (S : Shape m n s h F SP) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < n) (hX : 0 ≤ X ∧ X < m) (hY : 0 ≤ Y ∧ Y < n)
    (hf : Far X Y x y) (hc : CA m n F k X Y x y) (sp : SP) (e1 : X = Y) (e2 : a = X + 1 ∧ b = Y + 1) (hxy : x ≠ y) :
    KingMove m n s h F SP k X Y a b x y ∨
    ∃ a' b', (a < a' ∧ a' = b' ∧ (a' = h ∨ (a' = h + 1 ∧ y ≤ h + 1)) ∨ (a' = a ∧ b' = h ∧ a < h ∧ h ≤ x)) ∧ a' < m ∧ b' < n ∧
      ¬(x - a' ≤ 1 ∧ a' - x ≤ 1 ∧ y - b' ≤ 1 ∧ b' - y ≤ 1) ∧ Closed m n s h F SP (k-1) X Y a' b' x y := by
  have m8 := S.m8; have mn := S.mn
  have hc' := hc
  obtain ⟨c1, c2, c3, c4⟩ := hc
  by_cases d1 : T m x - 1 ≤ X
  · exact Or.inl (step_ly S hx hy hX hY hf ⟨c2, c4, Or.inl (by omega)⟩)
  by_cases d2 : T n y - 1 ≤ Y
  · exact Or.inl (step_lx S hx hy hX hY hf ⟨c1, c3, Or.inl (by omega)⟩)
  have sf := sp_facts S sp
  have tx := T_bd m8 hx.1 hx.2
  have ty := T_bd (by omega) hy.1 hy.2
  by_cases ha : h ≤ a
  · left
    refine ⟨1, 0, kstep_mk m8 (by omega) hx hy hX.1 hY.1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), fun i j hi hj hxi hyj => ?_⟩
    have := back2 (X := X) (Y := Y) (u := 1) (v := 0) (i := i) (j := j) m8 (by omega) hx hy (by omega) (by omega) hf (by omega) (by omega) (by omega) hi hj
    exact .hb ⟨sp, this.1, this.2.1, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩ this.2.2
  · right
    have stay : ∀ i j, -1 ≤ i ∧ i ≤ 1 → -1 ≤ j ∧ j ≤ 1 → X ≤ T m (x+i) ∧ Y ≤ T n (y+j) ∧ (Apart X Y (x+i) (y+j) ∨ Corner4 X Y (x+i) (y+j)) := by
      intro i j hi hj
      have nx := T_near (m := m) (x := x) hi
      have ny := T_near (m := n) (x := y) hj
      refine ⟨by omega, by omega, Or.inl ?_⟩
      clear nx ny tx ty
      unfold Far at hf; unfold Apart; omega
    by_cases h1 : x - h ≤ 1 ∧ h - x ≤ 1 ∧ y - h ≤ 1 ∧ h - y ≤ 1
    · by_cases h2 : x - (h+1) ≤ 1 ∧ (h+1) - x ≤ 1 ∧ y - (h+1) ≤ 1 ∧ (h+1) - y ≤ 1
      · refine ⟨a, h, Or.inr ⟨rfl, rfl, by omega, by omega⟩, by omega, by omega, ?_, fun i j hi hj hxi hyj => ?_⟩
        · unfold Far at hf; clear tx ty stay; omega
        · have := stay i j hi hj
          exact .sb ⟨sp, this.1, this.2.1, e1, by omega, Or.inr (by omega)⟩ this.2.2
      · refine ⟨h+1, h+1, Or.inl ⟨by omega, rfl, Or.inr ⟨rfl, by omega⟩⟩, by omega, by omega, h2, fun i j hi hj hxi hyj => ?_⟩
        have := stay i j hi hj
        exact .sb ⟨sp, this.1, this.2.1, e1, by omega, Or.inl ⟨rfl, Or.inr rfl, by omega⟩⟩ this.2.2
    · refine ⟨h, h, Or.inl ⟨by omega, rfl, Or.inl rfl⟩, by omega, by omega, h1, fun i j hi hj hxi hyj => ?_⟩
      have := stay i j hi hj
      exact .sb ⟨sp, this.1, this.2.1, e1, by omega, Or.inl ⟨rfl, Or.inl rfl, by omega⟩⟩ this.2.2
end
end QMate
