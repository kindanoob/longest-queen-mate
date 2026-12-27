import White.EvenNear
import White.Upper
/-! Even squares: the check of one layer, and White's side of the theorem for m = n = 2s. -/
namespace QMate

def invE (k r u l d : Nat) (w1 w2 : Int) : IE :=
  let s : Int := ((l + r + 1) / 2 : Nat)
  let zx : Int := (l : Int) - r
  let zy : Int := (d : Int) - u
  { w1 := w1, w2 := w2
    A := (k : Int) - 3 * s + 3 + d + w2
    Z := l + w1 - d - w2
    dx := w1 - tt zx
    dy := w2 - tt zy
    H := s - d - w2
    l9 := min (l : Int) 9
    r9 := min (r : Int) 9
    d9 := min (d : Int) 9
    u9 := min (u : Int) 9
    xp := decide (tt (zx + 2) = tt zx)
    xm := decide (tt (zx - 2) = tt zx)
    big := decide (10 ≤ l + r + 1) }

def okE (S : Nat) (k r u l d : Nat) : Bool :=
  (S &&& handM == handM) ||
  (List.range 13).all fun i => (List.range 13).all fun j =>
    let w1 : Int := (i : Int) - 6
    let w2 : Int := (j : Int) - 6
    (!handW w1 w2 || nearE (slice S w1 w2) (invE k r u l d w1 w2)) &&
    (!closeW w1 w2 || !decide (3 * ((l + r + 1) / 2) ≤ k + 3) || slice S w1 w2 == full289)

def preE (k s l d : Nat) : Prop := 4 ≤ s ∧ lo k ≤ l ∧ lo k ≤ d ∧ lo k + l + 1 ≤ 2*s ∧ lo k + d + 1 ≤ 2*s ∧ (3*s ≤ k + l + 7 ∨ 3*s ≤ k + d + 7)
instance (k s l d : Nat) : Decidable (preE k s l d) := by unfold preE; infer_instance

/-- squares of side 2s, Black's king on (l, d) -/
def chkE (E : Edge) (k : Nat) (L : Tab) : Bool :=
  ((List.range (k+7)).map fun s => Task.spawn fun _ => (List.range (2*s)).all fun l => (List.range (2*s)).all fun d =>
    !decide (preE k s l d) || okE (look E L k (2*s-1-l) (2*s-1-d) l d) k (2*s-1-l) (2*s-1-d) l d).all Task.get

theorem chkE_get {E : Edge} {k : Nat} {L : Tab} (h : chkE E k L = true) {r u l d s : Nat} (h1 : l + r + 1 = 2*s) (h2 : d + u + 1 = 2*s)
    (hp : preE k s l d) : okE (look E L k r u l d) k r u l d = true := by
  have hp' := hp
  unfold preE at hp'
  unfold chkE at h
  have h3 := range_all (range_all (tasks_all h s (by omega)) l (by omega)) d (by omega)
  have h3 := imp_or h3 (by simpa using hp)
  rwa [show 2*s-1-l = r by omega, show 2*s-1-d = u by omega] at h3

theorem okE_get {S k r u l d : Nat} (h : okE S k r u l d = true) {w1 w2 : Int} (hb : -6 ≤ w1 ∧ w1 ≤ 6 ∧ -6 ≤ w2 ∧ w2 ≤ 6) :
    (handW w1 w2 = true → nearE (slice S w1 w2) (invE k r u l d w1 w2) = true) ∧
    (closeW w1 w2 = true → 3 * ((l + r + 1) / 2) ≤ k + 3 → slice S w1 w2 = full289) := by
  unfold okE at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · have h := eq_of_beq h
    constructor
    · intro hw; rw [slice_full h hb (Or.inl hw)]; unfold nearE; simp
    · intro hw _; exact slice_full h hb (Or.inr hw)
  · have h1 := range_all (range_all h (w1 + 6).toNat (by omega)) (w2 + 6).toNat (by omega)
    have e1 : (((w1 + 6).toNat : Nat) : Int) - 6 = w1 := by omega
    have e2 : (((w2 + 6).toNat : Nat) : Int) - 6 = w2 := by omega
    simp only [e1, e2] at h1
    rw [Bool.and_eq_true] at h1
    constructor
    · intro hw; exact imp_or h1.1 hw
    · intro hw hk
      have := h1.2
      rw [hw] at this
      simpa [hk] using this

theorem invE_of {k δ r u l d s : Nat} {w1 w2 : Int} (h1 : l + r + 1 = 2*s) (h2 : d + u + 1 = 2*s) (hl : δ = 0 ∨ (9 ≤ l ∧ 9 ≤ r ∧ 9 ≤ d ∧ 9 ≤ u)) :
    InvE (invE k r u l d w1 w2) ((2*(s+δ) : Nat) : Int) ((s+δ : Nat) : Int) ((k + 2 * δ : Nat) : Int) (((l + δ : Nat) : Int) + w1) (((d + δ : Nat) : Int) + w2)
      ((l + δ : Nat) : Int) ((d + δ : Nat) : Int) where
  w1 := by unfold invE; simp only; omega
  w2 := by unfold invE; simp only; omega
  A := by unfold invE; simp only; omega
  Z := by unfold invE; simp only; omega
  dx := by
    unfold invE T; simp only
    rw [show 2 * ((l + δ : Nat) : Int) - ((2*(s+δ) : Nat) : Int) + 1 = (l : Int) - r by omega]; omega
  dy := by
    unfold invE T; simp only
    rw [show 2 * ((d + δ : Nat) : Int) - ((2*(s+δ) : Nat) : Int) + 1 = (d : Int) - u by omega]; omega
  H := by unfold invE; simp only; omega
  l9 := by unfold invE; simp only; omega
  r9 := by unfold invE; simp only; omega
  d9 := by unfold invE; simp only; omega
  u9 := by unfold invE; simp only; omega
  xp := by
    unfold invE T; simp only [decide_eq_true_eq]
    rw [show 2 * ((l + δ : Nat) : Int) - ((2*(s+δ) : Nat) : Int) + 1 = (l : Int) - r by omega,
      show 2 * (((l + δ : Nat) : Int) + 1) - ((2*(s+δ) : Nat) : Int) + 1 = (l : Int) - r + 2 by omega]; omega
  xm := by
    unfold invE T; simp only [decide_eq_true_eq]
    rw [show 2 * ((l + δ : Nat) : Int) - ((2*(s+δ) : Nat) : Int) + 1 = (l : Int) - r by omega,
      show 2 * (((l + δ : Nat) : Int) - 1) - ((2*(s+δ) : Nat) : Int) + 1 = (l : Int) - r - 2 by omega]; omega
  big := by unfold invE; simp only [decide_eq_true_eq]; omega

/-- where White's king can be at the hand-over -/
theorem half_w {m s k X Y a b x y : Int} (hm : 8 ≤ m) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < m)
    (hc : Half m s k X Y a b x y) (hf : ¬Far X Y x y) :
    handW (X - x) (Y - y) = true ∧ ¬((X - x = 6 ∨ X - x = -6) ∧ (Y - y = 6 ∨ Y - y = -6)) := by
  have tx := T_bd hm hx.1 hx.2
  have ty := T_bd hm hy.1 hy.2
  have hw := apart_of hf
  unfold handW; rw [decide_eq_true_eq]
  cases hc with
  | a h d => obtain ⟨a1, a2, _⟩ := h; unfold Apart Corner4 at d; omega
  | g h d => obtain ⟨_, a1, a2, _⟩ := h; unfold Apart Corner4 at d; omega
  | o h d => obtain ⟨a1, a2, _⟩ := h; unfold Apart Corner4 at d; omega
  | hb h d => obtain ⟨_, a1, a2, _⟩ := h; unfold Apart Corner4 at d; omega
  | q0 h d => obtain ⟨_, _, a1, a2⟩ := h; unfold Apart Corner4 at d; omega
  | q1 h d => obtain ⟨_, _, a1, a2, _⟩ := h; unfold Apart Corner4 at d; omega
  | ly h d => obtain ⟨a0, a1, a2⟩ := h; unfold Apart at d; omega
  | gy h d => obtain ⟨a0, a1, _, a2⟩ := h; unfold Apart at d; omega
  | oy h d => obtain ⟨a0, a1, _, _, a2⟩ := h; unfold Apart at d; omega
  | ox h d => obtain ⟨a0, a1, _, _, _, a2⟩ := h; unfold Apart at d; omega
  | yh h d => obtain ⟨a0, a1, a2, a3, _⟩ := h; unfold Apart at d; omega
  | xh h d => obtain ⟨a0, a1, a2, a3, _⟩ := h; unfold Apart at d; omega

/-- every type bounds the board -/
theorem half_rng {m s k X Y a b x y : Int} (h2 : m = 2*s) (hm : 8 ≤ m) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < m)
    (hc : Half m s k X Y a b x y) (hf : ¬Far X Y x y) : 3*s ≤ k + x + 7 ∨ 3*s ≤ k + y + 7 := by
  have tx := T_bd hm hx.1 hx.2
  have ty := T_bd hm hy.1 hy.2
  have hw := apart_of hf
  cases hc with
  | a h d => obtain ⟨a1, a2, a3, a4, _⟩ := h; omega
  | g h d => obtain ⟨_, a1, a2, a3, a4, _⟩ := h; omega
  | o h d => obtain ⟨a1, a2, a3, a4, _⟩ := h; omega
  | hb h d => obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h; omega
  | q0 h d => obtain ⟨a0, a1, a2, a3⟩ := h; omega
  | q1 h d => obtain ⟨a0, a1, a2, a3, _⟩ := h; omega
  | ly h d => obtain ⟨a0, a1, a2⟩ := h; omega
  | gy h d => obtain ⟨a0, a1, _, a2⟩ := h; omega
  | oy h d => obtain ⟨a0, a1, _, _, a2⟩ := h; omega
  | ox h d => obtain ⟨a0, a1, _, _, _, a2⟩ := h; omega
  | yh h d => obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h; omega
  | xh h d => obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h; omega

/-- a hand-over position with all walls at least `lo k` away -/
theorem hitE {E : Edge} {L : Tab} {k δ r u l d s : Nat} (hN : chkE E k L = true) (hδ : δ = 0 ∨ 40 ≤ k)
    (hlo : lo k ≤ r ∧ lo k ≤ u ∧ lo k ≤ l ∧ lo k ≤ d) (h1 : l + r + 1 = 2*s) (h2 : d + u + 1 = 2*s) (hs : 4 ≤ s) {w1 w2 a b : Int}
    (hX : 0 ≤ ((l + δ : Nat) : Int) + w1) (ha : 0 ≤ a ∧ a < ((2*(s+δ) : Nat) : Int)) (hb : 0 ≤ b ∧ b < ((2*(s+δ) : Nat) : Int))
    (hQ : ¬(((l + δ : Nat) : Int) + w1 = a ∧ ((d + δ : Nat) : Int) + w2 = b))
    (hc : Half ((2*(s+δ) : Nat) : Int) ((s+δ : Nat) : Int) ((k + 2 * δ : Nat) : Int) (((l + δ : Nat) : Int) + w1) (((d + δ : Nat) : Int) + w2) a b
      ((l + δ : Nat) : Int) ((d + δ : Nat) : Int))
    (hf : ¬Far (((l + δ : Nat) : Int) + w1) (((d + δ : Nat) : Int) + w2) ((l + δ : Nat) : Int) ((d + δ : Nat) : Int)) :
    mem (look E L k r u l d) w1 w2 (clamp (a - ((l + δ : Nat) : Int))) (clamp (b - ((d + δ : Nat) : Int))) = true := by
  have hw := apart_of hf
  have hW := half_w (by omega) (by omega) (by omega) hc hf
  have hR := half_rng (by omega) (by omega) (by omega) (by omega) hc hf
  have ew1 : ((l + δ : Nat) : Int) + w1 - ((l + δ : Nat) : Int) = w1 := by omega
  have ew2 : ((d + δ : Nat) : Int) + w2 - ((d + δ : Nat) : Int) = w2 := by omega
  rw [ew1, ew2] at hw hW
  have hp : preE k s l d := by unfold preE; omega
  have h3 := (okE_get (chkE_get hN h1 h2 hp) (w1 := w1) (w2 := w2) (by omega)).1 hW.1
  have hI := invE_of (k := k) (δ := δ) (r := r) (u := u) (l := l) (d := d) (s := s) (w1 := w1) (w2 := w2) h1 h2 (by unfold lo at hlo; omega)
  have := nearE_get h3 (nearE_sound hI (by omega) (by omega) (by rw [ew1, ew2]; omega) (by omega) (by omega) hX ha hb hQ hc)
  rwa [slice_cel _ (by omega)] at this

section
variable {E : Edge}

theorem handoverE (hC : Checked E) (hE : ∀ j, j ≤ 41 → chkE E j (tb E j) = true) {m s : Nat} (hm : 8 ≤ m) (h2 : m = 2*s) : HandoverE m (s : Int) := by
  intro k X Y a b x y hL hf hc
  have hL' := hL
  obtain ⟨hW, hQ, hB, hWQ, _⟩ := hL'
  obtain ⟨r, u, l, d, rfl, rfl, hm1, hm2⟩ := walls hB
  have hw := apart_of hf
  have hsW := half_w (by omega) (by unfold OnBoard at hB; exact ⟨hB.1, hB.2.1⟩) (by unfold OnBoard at hB; exact hB.2.2) hc hf
  unfold OnBoard at hW hQ; simp only at hW hQ
  simp only [ne_eq, Prod.mk.injEq] at hWQ
  have goal : mem (look E (tbl E k) k r u l d) (X - l) (Y - d) (clamp (a - l)) (clamp (b - d)) = true := by
    by_cases hx : min (min r u) (min l d) < lo k
    · apply look_edge hC.full hx
      have h3 := hsW.1
      unfold handW at h3
      unfold edgeW
      rw [decide_eq_true_eq] at h3 ⊢
      omega
    · obtain ⟨k0, δ, r', u', l', d', g1, g2, rfl, rfl, rfl, rfl, rfl, g3, g4, g5, g6, g7⟩ := look_reduce (E := E) (k := k) (r := r) (u := u) (l := l) (d := d) (by omega)
      rw [g7]
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + δ := ⟨s - δ, by omega⟩
      have hlo : 40 ≤ k0 → 14 ≤ lo k0 := by unfold lo; omega
      have e1 : (((l' + δ : Nat) : Int) + (X - ((l' + δ : Nat) : Int))) = X := by omega
      have e2 : (((d' + δ : Nat) : Int) + (Y - ((d' + δ : Nat) : Int))) = Y := by omega
      subst h2
      exact hitE (s := s') (hE k0 g1) g2 ⟨g3, g4, g5, g6⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [e1, e2]; exact hWQ) (by rw [e1, e2]; exact hc) (by rw [e1, e2]; exact hf)
  subst hm1
  have hm3 : d + u + 1 = l + r + 1 := by omega
  rw [← hm3] at hL ⊢
  have := win_of_mem hC (r := r) (u := u) (l := l) (d := d) (k := k) (X := X) (Y := Y) (a := a) (b := b) (by omega) (by omega) (by omega) goal (by rwa [← hm3])
  rwa [← hm3] at this

/-- kings that start at most four squares apart -/
theorem start_closeE (hC : Checked E) (hE : ∀ j, j ≤ 41 → chkE E j (tb E j) = true) {m s : Nat} (hm : 8 ≤ m) (h2 : m = 2*s) {k : Nat} (hk : 3*s ≤ k + 3)
    {X Y a b x y : Int} (hL : Legal m m (X, Y) (a, b) (x, y)) (hcl : closeW (X - x) (Y - y) = true) (hk2 : k ≤ 3*s - 2) : Win m m k (X, Y) (a, b) (x, y) := by
  obtain ⟨r, u, l, d, rfl, rfl, hm1, hm2⟩ := walls hL.2.2.1
  have hw := hcl
  unfold closeW at hw; rw [decide_eq_true_eq] at hw
  have goal : mem (look E (tbl E k) k r u l d) (X - l) (Y - d) (clamp (a - l)) (clamp (b - d)) = true := by
    by_cases hx : min (min r u) (min l d) < lo k
    · apply look_edge hC.full hx
      unfold edgeW; rw [decide_eq_true_eq]; omega
    · have hk41 : k ≤ 41 := by unfold lo at hx; omega
      have ht : tbl E k = tb E k := by unfold tbl; rw [ite_eq_left hk41]
      have hp : preE k s l d := by unfold preE; omega
      have := (okE_get (chkE_get (hE k hk41) (r := r) (u := u) (l := l) (d := d) (by omega) (by omega) hp) (w1 := X - l) (w2 := Y - d) (by omega)).2 hcl (by omega)
      rw [ht, ← slice_cel _ (by omega), this]
      exact cel_full _ _
  subst hm1
  have hm3 : d + u + 1 = l + r + 1 := by omega
  rw [← hm3] at hL ⊢
  have := win_of_mem hC (r := r) (u := u) (l := l) (d := d) (k := k) (X := X) (Y := Y) (a := a) (b := b) (by omega) (by omega) (by omega) goal (by rwa [← hm3])
  rwa [← hm3] at this

/-- White's side for squares with an even side -/
theorem upper_even (hC : Checked E) (hE : ∀ j, j ≤ 41 → chkE E j (tb E j) = true) {m s : Nat} (hm : 8 ≤ m) (h2 : m = 2*s) {k : Nat}
    (hk : k = 3*s - 3 + (if m = 8 then 1 else 0)) (W Q B : Sq) (hL : Legal m m W Q B) : Win m m k W Q B := by
  have hH := handoverE hC hE hm h2
  have hc := corner_base hC hm hm
  have base : ∀ W Q B : Sq, Legal m m W Q B → W.1 ≤ T m B.1 → W.2 ≤ T m B.2 → Win m m k W Q B := by
    rintro ⟨X, Y⟩ ⟨a, b⟩ ⟨x, y⟩ hL h1 h3
    simp only at h1 h3
    by_cases hcl : closeW (X - x) (Y - y) = true
    · exact start_closeE hC hE hm h2 (by split at hk <;> omega) hL hcl (by split at hk <;> omega)
    · have hWB := hL.2.2.2.2.2.1
      have hW := hL.1
      have hQ := hL.2.1
      unfold Near at hWB; simp only at hWB
      unfold OnBoard at hW hQ; simp only at hW hQ
      unfold closeW at hcl; rw [decide_eq_true_eq] at hcl
      have hap : Apart X Y x y := by unfold Apart; omega
      have hap' : Apart Y X y x := by unfold Apart at *; omega
      refine walkE (s := s) (by omega) hm hH hc k X Y a b x y hL ?_
      by_cases h8 : m = 8
      · rw [ite_eq_left h8] at hk
        exact Or.inl (.a ⟨h1, h3, by omega, by omega, Or.inl (by omega)⟩ (Or.inl hap))
      · rw [ite_eq_right h8] at hk
        by_cases hp : 1 ≤ X ∧ 1 ≤ Y
        · exact Or.inl (.a ⟨h1, h3, by omega, by omega, Or.inl (by omega)⟩ (Or.inl hap))
        by_cases h0 : X = 0 ∧ Y = 0
        · by_cases hab : a ≠ b ∧ ((s : Int) - 1 ≤ a ∨ (s : Int) - 1 ≤ b)
          · exact Or.inl (.a ⟨h1, h3, by omega, by omega, Or.inr (Or.inr ⟨by omega, hab.1, hab.2⟩)⟩ (Or.inl hap))
          · by_cases hle : a ≤ b
            · exact Or.inl (.q0 ⟨by omega, by omega, h0.1, by omega⟩ (Or.inl hap))
            · exact Or.inr (.q0 ⟨by omega, by omega, h0.2, by omega⟩ (Or.inl hap'))
        by_cases hx0 : X = 0
        · by_cases hq : Y = 1 ∧ b = a + 1 ∧ 1 ≤ a ∧ b ≤ (s : Int) - 2
          · exact Or.inl (.q0 ⟨by omega, by omega, hx0, by omega⟩ (Or.inl hap))
          · exact Or.inl (.a ⟨h1, h3, by omega, by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩ (Or.inl hap))
        · by_cases hq : X = 1 ∧ a = b + 1 ∧ 1 ≤ b ∧ a ≤ (s : Int) - 2
          · exact Or.inr (.q0 ⟨by omega, by omega, by omega, by omega⟩ (Or.inl hap'))
          · exact Or.inl (.a ⟨h1, h3, by omega, by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩ (Or.inl hap))
  have baseX : ∀ W Q B : Sq, Legal m m W Q B → W.2 ≤ T m B.2 → Win m m k W Q B := by
    intro W Q B hL h3
    by_cases h1 : W.1 ≤ T m B.1
    · exact base W Q B hL h1 h3
    · have := (symX m m).win (base (mirX m W) (mirX m Q) (mirX m B) ((symX m m).legal.mp hL) (by
        have := T_mirror m B.1
        unfold mirX; simp only; omega) h3)
      simpa only [mir_mir] using this
  by_cases h3 : W.2 ≤ T m B.2
  · exact baseX W Q B hL h3
  · have := (symY m m).win (baseX (mirY m W) (mirY m Q) (mirY m B) ((symY m m).legal.mp hL) (by
      have := T_mirror m B.2
      unfold mirY; simp only; omega))
    simpa only [mirY, Int.sub_sub_self] using this

end
end QMate
