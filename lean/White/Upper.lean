import White.Hit
/-! White's side: from every legal position White mates within the claimed number of moves. -/
namespace QMate
set_option exponentiation.threshold 300

/-- offsets at which the one-edge sets are full -/
def edgeW (w1 w2 : Int) : Bool :=
  decide ((-6 ≤ w1 ∧ w1 ≤ 6 ∧ -6 ≤ w2 ∧ w2 ≤ 6) ∧ (w1 ≤ -2 ∨ 2 ≤ w1 ∨ w2 ≤ -2 ∨ 2 ≤ w2) ∧ ¬((w1 = 6 ∨ w1 = -6) ∧ (w2 = 6 ∨ w2 = -6)))
def edgeM : Nat := mk fun w1 w2 _ _ => edgeW w1 w2
def edgeFull (E : Edge) : Bool := subs edgeM E.r && subs edgeM E.u && subs edgeM E.l && subs edgeM E.d

/-- everything that is evaluated -/
structure Checked (E : Edge) : Prop where
  edge : ∀ j, j ≤ 41 → edgeChk E j (tb E j) = true
  near : ∀ j, j ≤ 41 → chkN E j (tb E j) = true
  corner : ∀ j, j ≤ 41 → chkC E j (tb E j) = true
  fin : finChk E 41 (tb E 40) (tb E 41) = true
  full : edgeFull E = true

section
variable {E : Edge}

theorem edgeS_full (h : edgeFull E = true) {x r u l d : Nat} (hx : r = x ∨ u = x ∨ l = x ∨ d = x) {w1 w2 q1 q2 : Int} (hw : edgeW w1 w2 = true) :
    mem (edgeS E x r u l d) w1 w2 (clamp q1) (clamp q2) = true := by
  have hw' := hw
  unfold edgeW at hw'; rw [decide_eq_true_eq] at hw'
  have hb : Box w1 w2 (clamp q1) (clamp q2) := by unfold Box clamp; omega
  have hm : mem edgeM w1 w2 (clamp q1) (clamp q2) = true := by unfold edgeM; rw [mem_mk _ hb]; exact hw
  unfold edgeFull at h
  simp only [Bool.and_eq_true] at h
  have m1 := subs_mem h.1.1.1 hm
  have m2 := subs_mem h.1.1.2 hm
  have m3 := subs_mem h.1.2 hm
  have m4 := subs_mem h.2 hm
  unfold edgeS
  simp only [mem_or, Bool.or_eq_true]
  rcases hx with hx | hx | hx | hx
  · left; left; left; rw [ite_eq_left hx]; exact m1
  · left; left; right; rw [ite_eq_left hx]; exact m2
  · left; right; rw [ite_eq_left hx]; exact m3
  · right; rw [ite_eq_left hx]; exact m4

/-- a wall nearer than `lo k` is enough -/
theorem look_edge (h : edgeFull E = true) {L : Tab} {k r u l d : Nat} (hx : min (min r u) (min l d) < lo k) {w1 w2 q1 q2 : Int} (hw : edgeW w1 w2 = true) :
    mem (look E L k r u l d) w1 w2 (clamp q1) (clamp q2) = true := by
  have hc := (wid_pos k).1
  have e : min (min (code k r) (code k u)) (min (code k l) (code k d)) = min (min r u) (min l d) := by unfold code; omega
  unfold look lookC
  simp only [e, hx, ite_true]
  exact edgeS_full h (by unfold code; omega) hw

/-- all walls at least `lo k` away: the set is one of the 42 computed layers, at distances reduced by δ -/
theorem look_reduce {k r u l d : Nat} (h : lo k ≤ r ∧ lo k ≤ u ∧ lo k ≤ l ∧ lo k ≤ d) :
    ∃ k0 δ r' u' l' d', k0 ≤ 41 ∧ (δ = 0 ∨ 40 ≤ k0) ∧ k = k0 + 2 * δ ∧ r = r' + δ ∧ u = u' + δ ∧ l = l' + δ ∧ d = d' + δ ∧
      lo k0 ≤ r' ∧ lo k0 ≤ u' ∧ lo k0 ≤ l' ∧ lo k0 ≤ d' ∧ look E (tbl E k) k r u l d = look E (tb E k0) k0 r' u' l' d' := by
  by_cases hk : k ≤ 41
  · exact ⟨k, 0, r, u, l, d, hk, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2, by unfold tbl; rw [ite_eq_left hk]⟩
  · obtain ⟨k0, δ, h0, h1⟩ : ∃ k0 δ, (k0 = 40 ∨ k0 = 41) ∧ k = k0 + 2 * δ := by
      rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hp | hp
      · exact ⟨40, (k - 40) / 2, Or.inl rfl, by omega⟩
      · exact ⟨41, (k - 41) / 2, Or.inr rfl, by omega⟩
    have hlo : lo k = lo k0 + δ := by rw [h1]; exact lo_shift (by omega)
    refine ⟨k0, δ, r - δ, u - δ, l - δ, d - δ, by omega, Or.inr (by omega), h1, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
    have ht : tbl E k = tb E k0 := by
      unfold tbl; rw [ite_eq_right hk]
      rcases h0 with h0 | h0
      · subst h0; rw [ite_eq_right (by omega)]
      · subst h0; rw [ite_eq_left (by omega)]
    rw [ht, h1]
    have := look_shift E (tb E k0) (k := k0) (δ := δ) (by omega) (r - δ) (u - δ) (l - δ) (d - δ)
    rw [← this]
    congr 1 <;> omega

/-- walls of a square -/
theorem walls {m n : Nat} {x y : Int} (h : OnBoard m n (x, y)) :
    ∃ r u l d : Nat, x = l ∧ y = d ∧ m = l + r + 1 ∧ n = d + u + 1 := by
  unfold OnBoard at h; simp only at h
  exact ⟨m - 1 - x.toNat, n - 1 - y.toNat, x.toNat, y.toNat, by omega, by omega, by omega, by omega⟩

/-- membership in the table means a win -/
theorem win_of_mem (hC : Checked E) {r u l d k : Nat} (hm : 8 ≤ l + r + 1) (hn : 8 ≤ d + u + 1) {X Y a b : Int}
    (hw : -7 ≤ X - l ∧ X - l ≤ 7 ∧ -7 ≤ Y - d ∧ Y - d ≤ 7)
    (hmem : mem (look E (tbl E k) k r u l d) (X - l) (Y - d) (clamp (a - l)) (clamp (b - d)) = true)
    (hL : Legal (l + r + 1) (d + u + 1) (X, Y) (a, b) ((l : Int), (d : Int))) : Win (l + r + 1) (d + u + 1) k (X, Y) (a, b) ((l : Int), (d : Int)) := by
  have := good_all hC.edge hC.fin k r u l d hm hn (X - l) (Y - d) (a - l) (b - d) hw hmem
  simp only at this
  rw [show (l : Int) + (X - l) = X by omega, show (d : Int) + (Y - d) = Y by omega, show (l : Int) + (a - l) = a by omega,
    show (d : Int) + (b - d) = b by omega] at this
  exact this hL

theorem handover (hC : Checked E) {m n : Nat} (hm : 8 ≤ m) (hmn : m ≤ n) (hne : ¬(m % 2 = 0 ∧ m = n)) :
    Handover m n ((m / 2 : Nat) : Int) ((n : Int) - ((m / 2 : Nat) : Int)) (F m n) (SPs m n) := by
  intro k X Y a b x y hL hf hc
  obtain ⟨r, u, l, d, rfl, rfl, rfl, rfl⟩ := walls hL.2.2.1
  have hw := apart_of hf
  refine win_of_mem hC (by omega) (by omega) (by omega) ?_ hL
  by_cases hx : min (min r u) (min l d) < lo k
  · apply look_edge hC.full hx
    have hs := shape_mk hm hmn hne
    have := cls_w hs (by omega) (by omega) hc hf
    have h2 := this.1
    unfold handW at h2
    unfold edgeW
    rw [decide_eq_true_eq] at h2 ⊢
    omega
  · obtain ⟨k0, δ, r', u', l', d', h1, h2, rfl, rfl, rfl, rfl, rfl, h3, h4, h5, h6, h7⟩ := look_reduce (E := E) (k := k) (r := r) (u := u) (l := l) (d := d) (by omega)
    rw [h7]
    have hlo : 40 ≤ k0 → 14 ≤ lo k0 := by unfold lo; omega
    have e1 : (((l' + δ : Nat) : Int) + (X - ((l' + δ : Nat) : Int))) = X := by omega
    have e2 : (((d' + δ : Nat) : Int) + (Y - ((d' + δ : Nat) : Int))) = Y := by omega
    exact hit (hC.near k0 h1) h2 ⟨h3, h4, h5, h6⟩ (by omega) (by omega) (by omega) (by rw [e1, e2]; exact hc) (by rw [e1, e2]; exact hf)

/-- kings that start at most four squares apart -/
theorem start_close (hC : Checked E) {m n : Nat} (hm : 8 ≤ m) (hmn : m ≤ n) (hne : ¬(m % 2 = 0 ∧ m = n)) {k : Nat} (hk : (k : Int) = F m n)
    {X Y a b x y : Int} (hL : Legal m n (X, Y) (a, b) (x, y)) (hcl : closeW (X - x) (Y - y) = true) : Win m n k (X, Y) (a, b) (x, y) := by
  obtain ⟨r, u, l, d, rfl, rfl, rfl, rfl⟩ := walls hL.2.2.1
  have hw := hcl
  unfold closeW at hw; rw [decide_eq_true_eq] at hw
  refine win_of_mem hC (by omega) (by omega) (by omega) ?_ hL
  by_cases hx : min (min r u) (min l d) < lo k
  · apply look_edge hC.full hx
    unfold edgeW; rw [decide_eq_true_eq]; omega
  · unfold F at hk
    have hk41 : k ≤ 41 := by
      unfold lo at hx
      split at hk <;> omega
    have hb : bound r u l d ≤ k := by
      unfold bound; split at hk <;> split <;> omega
    have hpre : pre k r u l d = true := by
      unfold pre; rw [decide_eq_true_eq]
      split at hk <;> omega
    have ht : tbl E k = tb E k := by unfold tbl; rw [ite_eq_left hk41]
    have hcell := chkN_get (hC.near k hk41) (r := r) (u := u) (l := l) (d := d) (by split at hk <;> omega) (by split at hk <;> omega) (by split at hk <;> omega)
      (by split at hk <;> omega) hpre
    have := (cellOK_get hcell (w1 := X - l) (w2 := Y - d) (by omega)).2 hcl hb
    rw [ht, ← slice_cel _ (by omega), this]
    exact cel_full _ _

theorem corner_base (hC : Checked E) {m n : Nat} (hm : 8 ≤ m) (hn : 8 ≤ n) : CornerBase m n := by
  intro X Y b hW hb
  unfold OnBoard at hW; simp only at hW
  obtain ⟨b', rfl, hb'⟩ : ∃ b' : Nat, b = b' ∧ b' < 2 := ⟨b.toNat, by omega, by omega⟩
  obtain ⟨r, u, l, d, h1, h2, rfl, rfl⟩ := walls (m := m) (n := n) (x := 0) (y := b') (by unfold OnBoard; simp only; omega)
  have hl : l = 0 := by omega
  have hd : d = b' := by omega
  subst hl; subst hd
  have key : ∀ k : Nat, k = 4 ∨ k = 5 → max X Y = (k : Int) + 1 → Win (0 + r + 1) (d + u + 1) k (X, Y) (1, 3) (((0 : Nat) : Int), (d : Int)) := by
    intro k hk hmax
    have hc := hC.corner k (by omega)
    unfold chkC at hc
    rw [ite_eq_left hk] at hc
    have h1 := range_all hc d hb'
    have h1 := range_all h1 (min r 9 - 7) (by omega)
    have h1 := range_all h1 (min u 9 - 6) (by omega)
    have h1 := range_all h1 X.toNat (by omega)
    have h1 := range_all h1 Y.toNat (by omega)
    have eX : ((X.toNat : Nat) : Int) = X := by omega
    have eY : ((Y.toNat : Nat) : Int) = Y := by omega
    have er : min r 9 - 7 + 7 = min r 9 := by omega
    have eu : min u 9 - 6 + 6 = min u 9 := by omega
    rw [eX, eY, er, eu] at h1
    have h1 := imp_or h1 (by rw [decide_eq_true_eq]; omega)
    have hcode : ∀ v, code k (min v 9) = code k v := by intro v; unfold code cap; rcases hk with rfl | rfl <;> omega
    rw [look_code E (tb E k) (hcode r) (hcode u) rfl rfl] at h1
    refine win_of_mem hC (by omega) (by omega) (by omega) ?_ ?_
    · have ht : tbl E k = tb E k := by unfold tbl; rw [ite_eq_left (by omega)]
      rw [ht]
      have c1 : clamp (1 - ((0 : Nat) : Int)) = 1 := by unfold clamp; omega
      have c2 : clamp (3 - (d : Int)) = 3 - (d : Int) := by unfold clamp; omega
      rw [c1, c2]
      rwa [show X - ((0 : Nat) : Int) = X by omega]
    · refine ⟨by unfold OnBoard; simp only; omega, by unfold OnBoard; simp only; omega, by unfold OnBoard; simp only; omega, ?_, ?_, ?_, not_seen13 (by omega)⟩
      · simp only [ne_eq, Prod.mk.injEq]; omega
      · simp only [ne_eq, Prod.mk.injEq]; omega
      · unfold Near; simp only; omega
  exact ⟨fun h => key 4 (Or.inl rfl) (by omega), fun h => key 5 (Or.inr rfl) (by omega)⟩

/-- White's side of the theorem, given the finite check -/
theorem upper_of_checked (hC : Checked E) {m n : Nat} (hm : 8 ≤ m) (hmn : m ≤ n) (hne : ¬(m % 2 = 0 ∧ m = n)) {k : Nat} (hk : (k : Int) = F m n)
    (W Q B : Sq) (hL : Legal m n W Q B) : Win m n k W Q B := by
  have hS := shape_mk hm hmn hne
  have hH := handover hC hm hmn hne
  have hc1 := corner_base hC hm (n := n) (by omega)
  have hc2 := corner_base hC (m := n) (n := m) (by omega) hm
  -- White's king below and to the left of the target point
  have base : ∀ W Q B : Sq, Legal m n W Q B → W.1 ≤ T m B.1 → W.2 ≤ T n B.2 → Win m n k W Q B := by
    rintro ⟨X, Y⟩ ⟨a, b⟩ ⟨x, y⟩ hL h1 h2
    simp only at h1 h2
    by_cases hcl : closeW (X - x) (Y - y) = true
    · exact start_close hC hm hmn hne hk hL hcl
    · have hWB := hL.2.2.2.2.2.1
      have hW := hL.1
      unfold Near at hWB; simp only at hWB
      unfold OnBoard at hW; simp only at hW
      unfold closeW at hcl; rw [decide_eq_true_eq] at hcl
      exact walk hS hH hc1 hc2 k X Y a b x y hL (.a ⟨h1, h2, by omega, by omega⟩ (Or.inl (by unfold Apart; omega)))
  have baseX : ∀ W Q B : Sq, Legal m n W Q B → W.2 ≤ T n B.2 → Win m n k W Q B := by
    intro W Q B hL h2
    by_cases h1 : W.1 ≤ T m B.1
    · exact base W Q B hL h1 h2
    · have := (symX m n).win (base (mirX m W) (mirX m Q) (mirX m B) ((symX m n).legal.mp hL) (by
        have := T_mirror m B.1
        unfold mirX; simp only; omega) h2)
      simpa only [mir_mir] using this
  by_cases h2 : W.2 ≤ T n B.2
  · exact baseX W Q B hL h2
  · have := (symY m n).win (baseX (mirY n W) (mirY n Q) (mirY n B) ((symY m n).legal.mp hL) (by
      have := T_mirror n B.2
      unfold mirY; simp only; omega))
    simpa only [mirY, Int.sub_sub_self] using this

end
end QMate
