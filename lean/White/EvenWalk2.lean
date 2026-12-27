import White.EvenWalk
import White.Geom
/-! Even squares: the remaining king moves, and the queen's first move. -/
namespace QMate
section
variable {m s k X Y a b x y : Int}

theorem GQ.swap (h : GQ m s a b) : GQ m s b a := by unfold GQ at *; omega

theorem stepE_yh (h2 : m = 2*s) (hm : 8 ≤ m) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < m) (hX : 0 ≤ X ∧ X < m) (hY : 0 ≤ Y ∧ Y < m)
    (hf : Far X Y x y) (hc : YH m m s (3*s-3) True k X Y a b x y) : KingE m s k X Y a b x y := by
  obtain ⟨sp, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := hc
  have tx := T_bd hm hx.1 hx.2
  have ty := T_bd hm hy.1 hy.2
  unfold Far at hf
  have hfar : Y - y ≤ -7 := by omega
  clear hf
  refine kingE_mk (if X < T m x then (if X + 1 = a ∧ Y + 1 = b then 0 else 1) else if T m x < X then (if X - 1 = a ∧ Y + 1 = b then 0 else -1)
    else (if X = a ∧ Y + 1 = b then 1 else 0)) 1 ?_ ?_
  · unfold KStep; repeat' split
    all_goals omega
  · intro i j hi hj hxi hyj _
    have ny := T_near (m := m) (x := y) hj
    have ty' := T_bd hm hyj.1 hyj.2
    have nx := T_near (m := m) (x := x) hi
    have nx' : T m x - 1 ≤ T m (x+i) ∧ T m (x+i) ≤ T m x + 1 := by omega
    refine .yh ⟨sp, by omega, ?_, ?_, c4, c5, Or.inl (by omega), by omega, by omega, ?_, by omega⟩ (by unfold Apart; omega)
    all_goals clear nx ny ty ty' hyj hY hX c1
    all_goals generalize T m (x + i) = t1 at *
    all_goals generalize T m x = t at *
    all_goals clear hxi hx tx
    all_goals repeat' split
    all_goals omega

theorem stepE_xh (h2 : m = 2*s) (hm : 8 ≤ m) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < m) (hX : 0 ≤ X ∧ X < m) (hY : 0 ≤ Y ∧ Y < m)
    (hf : Far X Y x y) (hc : XH m m s (3*s-3) True k X Y a b x y) : KingE m s k X Y a b x y := by
  obtain ⟨sp, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := hc
  have tx := T_bd hm hx.1 hx.2
  have ty := T_bd hm hy.1 hy.2
  unfold Far at hf
  have hfar : X - x ≤ -7 := by omega
  clear hf
  refine kingE_mk 1 (if Y < T m y then 1 else if T m y < Y then -1 else 0) ?_ ?_
  · unfold KStep; repeat' split
    all_goals omega
  · intro i j hi hj hxi hyj _
    have ny := T_near (m := m) (x := y) hj
    have tx' := T_bd hm hxi.1 hxi.2
    have nx := T_near (m := m) (x := x) hi
    have ny' : T m y - 1 ≤ T m (y+j) ∧ T m (y+j) ≤ T m y + 1 := by omega
    refine .xh ⟨sp, by omega, ?_, ?_, c4, c5, by omega, by omega, by omega, ?_, by omega⟩ (by unfold Apart; omega)
    all_goals clear nx ny ty tx' hyj hY hX c1
    all_goals generalize T m (y + j) = t1 at *
    all_goals generalize T m y = t at *
    all_goals clear hxi hx tx
    all_goals repeat' split
    all_goals omega

theorem stepE_hb (h2 : m = 2*s) (hm : 8 ≤ m) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < m) (hX : 0 ≤ X ∧ X < m) (hY : 0 ≤ Y ∧ Y < m)
    (hf : Far X Y x y) (hc : HB m m s (3*s-3) True k X Y a b x y) : KingE m s k X Y a b x y := by
  obtain ⟨sp, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := hc
  by_cases d1 : T m x - 1 ≤ X
  · exact stepE_yh h2 hm hx hy hX hY hf ⟨sp, c2, by omega, by omega, c5, c6, by omega, c9, c4, by omega, c10⟩
  by_cases d2 : T m y - 1 ≤ Y
  · exact stepE_xh h2 hm hx hy hX hY hf ⟨sp, c1, by omega, by omega, c5, c6, c7, c8, by omega, by omega, by omega⟩
  have tx := T_bd hm hx.1 hx.2
  have ty := T_bd hm hy.1 hy.2
  refine kingE_mk 1 1 (kstep_mk hm hm hx hy hX.1 hY.1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) fun i j hi hj hxi hyj _ => ?_
  have := back2 (X := X) (Y := Y) (u := 1) (v := 1) (i := i) (j := j) hm hm hx hy (by omega) (by omega) hf (by omega) (by omega) (by omega) hi hj
  exact .hb ⟨sp, this.1, this.2.1, by omega, by omega, c5, c6, by omega, by omega, by omega, by omega⟩ this.2.2

theorem stepE_g (h2 : m = 2*s) (hm : 8 ≤ m) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < m) (hX : 0 ≤ X ∧ X < m) (hY : 0 ≤ Y ∧ Y < m)
    (hf : Far X Y x y) (hc : EG m s k X Y a b x y) : KingE m s k X Y a b x y := by
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := hc
  by_cases d1 : T m x - 1 ≤ X
  · exact stepE_gy h2 hm hx hy hX hY hf ⟨c2, c4, c5, Or.inl (by omega)⟩
  by_cases d2 : T m y - 1 ≤ Y
  · exact (stepE_gy h2 hm hy hx hY hX hf.swap ⟨c1, c3, c5.swap, Or.inl (by omega)⟩).swap
  have tx := T_bd hm hx.1 hx.2
  have ty := T_bd hm hy.1 hy.2
  have b2 := fun u v i j hu hv huv hi hj => back2 (X := X) (Y := Y) (u := u) (v := v) (i := i) (j := j) hm hm hx hy (by omega) (by omega) hf hu hv huv hi hj
  have km := fun u v hu hv huv hb => kstep_mk (X := X) (Y := Y) (a := a) (b := b) (u := u) (v := v) hm hm hx hy hX.1 hY.1 (by omega) (by omega) hu hv huv hb
  by_cases hb : a = X + 1 ∧ b = Y + 1
  · by_cases e0 : X = Y
    · refine kingE_mk 1 0 (km 1 0 (by omega) (by omega) (by omega) (by omega)) fun i j hi hj hxi hyj _ => ?_
      have := b2 1 0 i j (by omega) (by omega) (by omega) hi hj
      have hs : s ≤ a := by unfold GQ at c5; omega
      exact .hb ⟨trivial, this.1, this.2.1, by omega, by omega, by omega, hs, by omega, by omega, by omega, by omega⟩ this.2.2
    · by_cases e : X ≤ Y
      · refine kingE_mk 1 0 (km 1 0 (by omega) (by omega) (by omega) (by omega)) fun i j hi hj hxi hyj _ => ?_
        have := b2 1 0 i j (by omega) (by omega) (by omega) hi hj
        exact .g ⟨c0, this.1, this.2.1, by omega, by omega, c5⟩ this.2.2
      · refine kingE_mk 0 1 (km 0 1 (by omega) (by omega) (by omega) (by omega)) fun i j hi hj hxi hyj _ => ?_
        have := b2 0 1 i j (by omega) (by omega) (by omega) hi hj
        exact .g ⟨c0, this.1, this.2.1, by omega, by omega, c5⟩ this.2.2
  · refine kingE_mk 1 1 (km 1 1 (by omega) (by omega) (by omega) (by omega)) fun i j hi hj hxi hyj _ => ?_
    have := b2 1 1 i j (by omega) (by omega) (by omega) hi hj
    exact .g ⟨c0, this.1, this.2.1, by omega, by omega, c5⟩ this.2.2

theorem stepE_o (h2 : m = 2*s) (hm : 8 ≤ m) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < m) (hX : 0 ≤ X ∧ X < m) (hY : 0 ≤ Y ∧ Y < m)
    (hf : Far X Y x y) (hc : EO m s k X Y a b x y) : KingE m s k X Y a b x y := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hc
  have ey : T m y = y - 2 := by unfold T tt; rw [ite_eq_left (by omega)]; omega
  by_cases d1 : T m x - 1 ≤ X
  · exact stepE_oy h2 hm hx hy hX hY hf ⟨c2, c4, c5, c7, Or.inl (by omega)⟩
  by_cases d2 : T m y - 1 ≤ Y
  · exact stepE_ox h2 hm hx hy hX hY hf ⟨c1, c3, c5, c7, by omega, by omega, by omega⟩
  have b2 := fun u v i j hu hv huv hi hj => back2 (X := X) (Y := Y) (u := u) (v := v) (i := i) (j := j) hm hm hx hy (by omega) (by omega) hf hu hv huv hi hj
  have km := fun u v hu hv huv hb => kstep_mk (X := X) (Y := Y) (a := a) (b := b) (u := u) (v := v) hm hm hx hy hX.1 hY.1 (by omega) (by omega) hu hv huv hb
  refine kingE_mk 1 1 (km 1 1 (by omega) (by omega) (by omega) (by omega)) fun i j hi hj hxi hyj hr => ?_
  have := b2 1 1 i j (by omega) (by omega) (by omega) hi hj
  exact .o ⟨this.1, this.2.1, by omega, by omega, c5, c6, by omega, by omega⟩ this.2.2

/-- a queen move after which every legal reply stays in the types -/
def QueenE (m s k X Y a b x y : Int) : Prop :=
  ∃ a' b', Sees (X, Y) (a, b) (a', b') ∧ (0 ≤ a' ∧ a' < m ∧ 0 ≤ b' ∧ b' < m) ∧ ¬(a' = X ∧ b' = Y) ∧
    ¬(a' - x ≤ 1 ∧ x - a' ≤ 1 ∧ b' - y ≤ 1 ∧ y - b' ≤ 1) ∧ (b' = s+1 ∨ GQ m s a' b') ∧ ClosedE m s (k-1) X Y a' b' x y

theorem kingE_mk' (u v : Int) (h : KStep m m X Y a b u v)
    (H : ∀ i j, -1 ≤ i ∧ i ≤ 1 → -1 ≤ j ∧ j ≤ 1 → ¬(i = 0 ∧ j = 0) → 0 ≤ x + i ∧ x + i < m → 0 ≤ y + j ∧ y + j < m →
      Half m s (k-1) (X+u) (Y+v) a b (x+i) (y+j)) : KingE m s k X Y a b x y :=
  ⟨u, v, h, fun i j a b e c d _ _ => Or.inl (H i j a b e c d)⟩

theorem far_reply {i j : Int} (hf : Far X Y x y) (hi : -1 ≤ i ∧ i ≤ 1) (hj : -1 ≤ j ∧ j ≤ 1) : Apart X Y (x+i) (y+j) := by
  unfold Far at hf; unfold Apart; omega

/-- the queen goes to a good square -/
theorem queen_g (hm : 10 ≤ m) (hX : 0 ≤ X ∧ X ≤ 1) (hY : 0 ≤ Y ∧ Y ≤ 2) (hXY : X ≤ Y) (hk : 3*s-3-X ≤ k) (hf : Far X Y x y) {a' b' : Int}
    (hq : GQ m s a' b') (h2 : m = 2*s)
    (hs : Sees (X, Y) (a, b) (a', b')) (hn : ¬(a' - x ≤ 1 ∧ x - a' ≤ 1 ∧ b' - y ≤ 1 ∧ y - b' ≤ 1)) : QueenE m s k X Y a b x y := by
  refine ⟨a', b', hs, by unfold GQ at hq; omega, by unfold GQ at hq; omega, hn, Or.inr hq, fun i j hi hj _ hxi hyj _ _ => Or.inl (.g ⟨hm, ?_, ?_, by omega, by omega, hq⟩ (Or.inl (far_reply hf hi hj)))⟩
  · have := T_bd (by omega) hxi.1 hxi.2; omega
  · have := T_bd (by omega) hyj.1 hyj.2; omega

theorem queen_first (h2 : m = 2*s) (hm : 10 ≤ m) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < m) (hX : 0 ≤ X ∧ X ≤ 1) (hXY : X ≤ Y ∧ Y ≤ X+1) (hk : 3*s-3-X ≤ k)
    (ha : 0 ≤ a) (hab : a < b ∧ b ≤ s-2) (hd : X = Y ∨ (b = a+1 ∧ Y ≤ a)) (hst : ¬Stuck s a b x y) (hf : Far X Y x y)
    (hq : ¬(X = a ∧ Y = b)) (hns : ¬Sees (X, Y) (a, b) (x, y)) (hQB : ¬(a = x ∧ b = y)) : QueenE m s k X Y a b x y := by
  have hdiag : ¬(a < x ∧ x - y = a - b) := by
    rintro ⟨h1, h3⟩
    apply hns
    apply sees_of_lined
    · unfold Lined; simp only; omega
    · simp only [ne_eq, Prod.mk.injEq]; omega
    · simp only [Prod.mk.injEq]; omega
  have dg : ∀ t : Int, a < t → Sees (X, Y) (a, b) (t, t + b - a) := by
    intro t ht
    apply sees_of_lined
    · unfold Lined; simp only; omega
    · simp only [ne_eq, Prod.mk.injEq]; omega
    · simp only [Prod.mk.injEq]; omega
  have qg := fun a' b' h hs hn => queen_g (a := a) (b := b) (a' := a') (b' := b') hm hX (by omega) hXY.1 hk hf h h2 hs hn
  by_cases hu : s + 2 ≤ y ∧ ¬(y = s+2 ∧ x - a ≤ 1 ∧ a - x ≤ 1)
  · refine ⟨a, s+1, ?_, by omega, by omega, by omega, Or.inl rfl, fun i j hi hj hne hxi hyj e1 e2 => Or.inl (.o ⟨?_, ?_, by omega, by omega, rfl, by omega, by omega, by omega⟩ (Or.inl (far_reply hf hi hj)))⟩
    · apply sees_of_lined
      · left; rfl
      · simp only [ne_eq, Prod.mk.injEq]; omega
      · simp only [Prod.mk.injEq]; omega
    · have := T_bd (by omega) hxi.1 hxi.2; omega
    · have := T_bd (by omega) hyj.1 hyj.2; omega
  by_cases h1 : s - x ≤ 1 ∧ x - s ≤ 1 ∧ (s + b - a) - y ≤ 1 ∧ y - (s + b - a) ≤ 1
  · have hb : b = a + 1 ∨ b = a + 2 := by omega
    rcases hb with hb | hb
    · refine qg (s+1) (s+2) (by unfold GQ; omega) ?_ ?_
      · have := dg (s+1) (by omega); rwa [show s + 1 + b - a = s + 2 by omega] at this
      · unfold Stuck at hst; omega
    · refine qg (s-1) (s+1) (by unfold GQ; omega) ?_ ?_
      · have := dg (s-1) (by omega); rwa [show s - 1 + b - a = s + 1 by omega] at this
      · unfold Stuck at hst; omega
  · exact qg s (s+b-a) (by unfold GQ; omega) (dg s (by omega)) h1

theorem stepE_q1 (h2 : m = 2*s) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < m) (ha : 0 ≤ a)
    (hf : Far X Y x y) (hc : EQ1 m s k X Y a b x y) (hns : ¬Sees (X, Y) (a, b) (x, y)) (hQB : ¬(a = x ∧ b = y)) : QueenE m s k X Y a b x y := by
  obtain ⟨c0, c1, c2, c3, c4⟩ := hc
  exact queen_first h2 c0 hx hy (by omega) (by omega) c1 ha (by omega) (by omega) c4 hf (by omega) hns hQB

theorem stepE_q0 (h2 : m = 2*s) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < m) (ha : 0 ≤ a)
    (hf : Far X Y x y) (hc : EQ0 m s k X Y a b) (hq : ¬(X = a ∧ Y = b)) (hns : ¬Sees (X, Y) (a, b) (x, y)) (hQB : ¬(a = x ∧ b = y)) :
    KingE m s k X Y a b x y ∨ QueenE m s k X Y a b x y := by
  obtain ⟨c0, c1, c2, c3⟩ := hc
  have tx := T_bd (by omega) hx.1 hx.2
  have ty := T_bd (by omega) hy.1 hy.2
  by_cases e : a = b
  · subst e
    have hY : Y = 0 := by omega
    by_cases hg : a = s ∨ a = s + 2
    · left
      exact stepE_g h2 (by omega) hx hy (by omega) (by omega) hf ⟨c0, by omega, by omega, by omega, by omega, by unfold GQ; omega⟩
    · right
      have dg : ∀ t : Int, 0 < t → t ≠ a → Sees (X, Y) (a, a) (t, t) := by
        intro t ht hta
        apply sees_of_lined
        · unfold Lined; simp only; omega
        · simp only [ne_eq, Prod.mk.injEq]; omega
        · simp only [Prod.mk.injEq]; omega
      by_cases h1 : s - x ≤ 1 ∧ x - s ≤ 1 ∧ s - y ≤ 1 ∧ y - s ≤ 1
      · refine queen_g c0 (by omega) (by omega) (by omega) c1 hf (a' := s+2) (b' := s+2) (by unfold GQ; omega) h2 (dg _ (by omega) (by omega)) ?_
        intro hn
        have ex : x = s+1 := by omega
        have ey : y = s+1 := by omega
        subst ex; subst ey
        exact hns (dg _ (by omega) (by omega))
      · exact queen_g c0 (by omega) (by omega) (by omega) c1 hf (a' := s) (b' := s) (by unfold GQ; omega) h2 (dg _ (by omega) (by omega)) h1
  · by_cases hst : Stuck s a b x y
    · left
      by_cases e1 : Y = 1 ∧ a = 1
      · refine kingE_mk' 1 0 (by unfold KStep; omega) fun i j hi hj hne hxi hyj => ?_
        exact .q1 ⟨c0, by omega, by omega, Or.inl (by omega), by unfold Stuck at *; omega⟩ (by unfold Far at hf; unfold Apart Corner4; unfold Stuck at hst; omega)
      · refine kingE_mk' 1 1 (by unfold KStep; omega) fun i j hi hj hne hxi hyj => ?_
        exact .q1 ⟨c0, by omega, by omega, by unfold Stuck at hst; omega, by unfold Stuck at *; omega⟩ (by unfold Far at hf; unfold Apart Corner4; unfold Stuck at hst; omega)
    · right
      exact queen_first h2 c0 hx hy (by omega) (by omega) c1 ha (by omega) (by omega) hst hf hq hns hQB
end
end QMate
