import White.EvenWalk2
import White.WalkWin
/-! Even squares: every position of the types is won in time, once the hand-over is known. -/
namespace QMate

theorem half_ge {m s k X Y a b x y : Int} (h2 : m = 2*s) (hm : 8 ≤ m) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < m)
    (hX : 0 ≤ X ∧ X < m) (hY : 0 ≤ Y ∧ Y < m) (hc : Half m s k X Y a b x y) :
    X - x ≤ k ∧ x - X ≤ k ∧ Y - y ≤ k ∧ y - Y ≤ k := by
  have tx := T_bd hm hx.1 hx.2
  have ty := T_bd hm hy.1 hy.2
  cases hc with
  | a h d => obtain ⟨a1, a2, a3, a4, _⟩ := h; omega
  | g h d => obtain ⟨a0, a1, a2, a3, a4, _⟩ := h; omega
  | o h d => obtain ⟨a1, a2, a3, a4, _⟩ := h; omega
  | hb h d => obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h; omega
  | q0 h d => obtain ⟨a0, a1, a2, a3⟩ := h; omega
  | q1 h d => obtain ⟨a0, a1, a2, a3, _⟩ := h; omega
  | ly h d => obtain ⟨a0, a1, a2⟩ := h; unfold Apart at d; omega
  | gy h d => obtain ⟨a0, a1, _, a2⟩ := h; unfold Apart at d; omega
  | oy h d => obtain ⟨a0, a1, _, _, a2⟩ := h; unfold Apart at d; omega
  | ox h d => obtain ⟨a0, a1, _, _, _, a2⟩ := h; unfold Apart at d; omega
  | yh h d => obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h; clear a6; unfold Apart at d; omega
  | xh h d => obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h; unfold Apart at d; omega

/-- what the table has to give when the kings have come close -/
def HandoverE (m : Nat) (s : Int) : Prop :=
  ∀ (k : Nat) (X Y a b x y : Int), Legal m m (X, Y) (a, b) (x, y) → ¬Far X Y x y → Half m s k X Y a b x y → Win m m k (X, Y) (a, b) (x, y)

theorem stepE_all {m s k X Y a b x y : Int} (h2 : m = 2*s) (hm : 8 ≤ m) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < m) (hX : 0 ≤ X ∧ X < m) (hY : 0 ≤ Y ∧ Y < m)
    (ha : 0 ≤ a) (hf : Far X Y x y) (hc : Half m s k X Y a b x y) (hq : ¬(X = a ∧ Y = b)) (hns : ¬Sees (X, Y) (a, b) (x, y)) (hQB : ¬(a = x ∧ b = y)) :
    KingE m s k X Y a b x y ∨ (10 ≤ m ∧ QueenE m s k X Y a b x y) := by
  cases hc with
  | a h d => exact Or.inl (stepE_a hm hx hy hX hY hf h)
  | g h d => exact Or.inl (stepE_g h2 hm hx hy hX hY hf h)
  | o h d => exact Or.inl (stepE_o h2 hm hx hy hX hY hf h)
  | hb h d => exact Or.inl (stepE_hb h2 hm hx hy hX hY hf h)
  | q0 h d => exact (stepE_q0 h2 hx hy ha hf h hq hns hQB).imp_right fun r => ⟨h.1, r⟩
  | q1 h d => exact Or.inr ⟨h.1, stepE_q1 h2 hx hy ha hf h hns hQB⟩
  | ly h d => exact Or.inl (stepE_ly hm hx hy hX hY hf h)
  | gy h d => exact Or.inl (stepE_gy h2 hm hx hy hX hY hf h)
  | oy h d => exact Or.inl (stepE_oy h2 hm hx hy hX hY hf h)
  | ox h d => exact Or.inl (stepE_ox h2 hm hx hy hX hY hf h)
  | yh h d => exact Or.inl (stepE_yh h2 hm hx hy hX hY hf h)
  | xh h d => exact Or.inl (stepE_xh h2 hm hx hy hX hY hf h)

/-- a square on the queen's rank or file that she does not attack is shielded by White's king -/
theorem shielded {X Y a b x y : Int} (h : ¬Sees (X, Y) (a, b) (x, y)) (hne : ¬(a = x ∧ b = y)) : (x = a → X = a) ∧ (y = b → Y = b) := by
  constructor
  · intro e
    by_cases hc : X = a
    · exact hc
    · exfalso; apply h; apply sees_of_lined
      · left; exact e.symm
      · simp only [ne_eq, Prod.mk.injEq]; exact hne
      · simp only [Prod.mk.injEq]; omega
  · intro e
    by_cases hc : Y = b
    · exact hc
    · exfalso; apply h; apply sees_of_lined
      · right; left; exact e.symm
      · simp only [ne_eq, Prod.mk.injEq]; exact hne
      · simp only [Prod.mk.injEq]; omega

theorem finishE {m : Nat} {s : Int} (hm : 3 ≤ m) {k : Nat} {X Y a b x y : Int}
    (hW : OnBoard m m (X, Y)) (hQ : OnBoard m m (a, b)) (hB : OnBoard m m (x, y)) (hWQ : ((X, Y) : Sq) ≠ (a, b)) (hnn : ¬Near (a, b) (x, y))
    (hfar : X - x ≤ -5 ∨ 5 ≤ X - x ∨ Y - y ≤ -5 ∨ 5 ≤ Y - y) (hk : ¬KnightCorner m m (a, b) (x, y))
    (hcl : ClosedE m s k X Y a b x y)
    (ih : ∀ (X Y a b x y : Int), Legal m m (X, Y) (a, b) (x, y) → ClsE m s k X Y a b x y → Win m m k (X, Y) (a, b) (x, y)) :
    (Sees (X, Y) (a, b) (x, y) ∨ ∃ B', BMove m m (X, Y) (a, b) (x, y) B') ∧
      ∀ B', BMove m m (X, Y) (a, b) (x, y) B' → B' ≠ (a, b) ∧ Win m m k (X, Y) (a, b) B' := by
  constructor
  · have hQB : ((a, b) : Sq) ≠ (x, y) := by
      intro e; apply hnn; rw [e]; unfold Near; omega
    rcases live (W := (X, Y)) hm hm hB hQB (by simp only; omega) with r | r | r
    · exact Or.inl r
    · exact Or.inr r
    · exact absurd r hk
  · rintro ⟨x', y'⟩ hmv
    obtain ⟨h1, h2, h3, h4, h5⟩ := hmv
    have hne : ((x', y') : Sq) ≠ (a, b) := by
      intro e; rw [e] at h2; exact hnn h2
    refine ⟨hne, ih X Y a b x' y' ⟨hW, hQ, h1, hWQ, fun e => hne e.symm, h4, h5⟩ ?_⟩
    have sh := shielded h5 (by simp only [ne_eq, Prod.mk.injEq] at hne; omega)
    unfold Near at h2; unfold OnBoard at h1; simp only [ne_eq, Prod.mk.injEq] at h1 h2 h3
    have ex : x + (x' - x) = x' := by omega
    have ey : y + (y' - y) = y' := by omega
    have := hcl (x' - x) (y' - y) (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [ex]; exact sh.1) (by rw [ey]; exact sh.2)
    rwa [ex, ey] at this

/-- the walk on even squares -/
theorem walkE {m : Nat} {s : Int} (h2 : (m : Int) = 2*s) (hm : 8 ≤ m) (hH : HandoverE m s) (hC : CornerBase m m) :
    ∀ (k : Nat) (X Y a b x y : Int), Legal m m (X, Y) (a, b) (x, y) → ClsE m s k X Y a b x y → Win m m k (X, Y) (a, b) (x, y) := by
  intro k
  -- the mirror image in the long diagonal is the same statement
  suffices h : ∀ (X Y a b x y : Int), Legal m m (X, Y) (a, b) (x, y) → Half m s k X Y a b x y → Win m m k (X, Y) (a, b) (x, y) by
    intro X Y a b x y hL hc
    rcases hc with hc | hc
    · exact h X Y a b x y hL hc
    · exact (symS m m).win (h Y X b a y x ((symS m m).legal.mp hL) hc)
  induction k with
  | zero =>
    intro X Y a b x y hL hc
    by_cases hf : Far X Y x y
    · obtain ⟨hW, hQ, hB, _⟩ := hL
      unfold OnBoard at hW hB; simp only at hW hB
      have := half_ge h2 (by omega) ⟨hB.1, hB.2.1⟩ hB.2.2 ⟨hW.1, hW.2.1⟩ hW.2.2 hc
      unfold Far at hf; omega
    · exact hH 0 X Y a b x y hL hf hc
  | succ k ih' =>
    have ih : ∀ (X Y a b x y : Int), Legal m m (X, Y) (a, b) (x, y) → ClsE m s k X Y a b x y → Win m m k (X, Y) (a, b) (x, y) := by
      intro X Y a b x y hL hc
      rcases hc with hc | hc
      · exact ih' X Y a b x y hL hc
      · exact (symS m m).win (ih' Y X b a y x ((symS m m).legal.mp hL) hc)
    intro X Y a b x y hL hc
    by_cases hf : Far X Y x y
    · obtain ⟨hW, hQ, hB, hWQ, hQB, hWB, hns⟩ := hL
      have hW' := hW; have hB' := hB; have hQ' := hQ
      unfold OnBoard at hW' hB' hQ'; simp only at hW' hB' hQ'
      have ge := half_ge h2 (by omega) ⟨hB'.1, hB'.2.1⟩ hB'.2.2 ⟨hW'.1, hW'.2.1⟩ hW'.2.2 hc
      have hf' := hf
      unfold Far at hf'
      by_cases hk : KnightCorner m m (a, b) (x, y)
      · exact knight_corner hm hm hC hC hW hk (by simp only; omega) (by simp only; omega)
      have hnn := not_near_of_quiet hQB hns
      have ek : ((k + 1 : Nat) : Int) - 1 = k := by omega
      have hWQ2 : ¬(X = a ∧ Y = b) := by simpa only [ne_eq, Prod.mk.injEq] using hWQ
      have hQB2 : ¬(a = x ∧ b = y) := by simpa only [ne_eq, Prod.mk.injEq] using hQB
      rcases stepE_all h2 (by omega) ⟨hB'.1, hB'.2.1⟩ hB'.2.2 ⟨hW'.1, hW'.2.1⟩ hW'.2.2 hQ'.1 hf hc hWQ2 hns hQB2 with ⟨u, v, hu, hcl⟩ | ⟨h10, a', b', hs, h4, h5, h6, h7, hcl⟩
      · -- a king move
        rw [ek] at hcl
        obtain ⟨u1, u2, v1, v2, h0, hq, x1, x2, y1, y2⟩ := hu
        have hon : OnBoard m m (X + u, Y + v) := ⟨x1, x2, y1, y2⟩
        have hd5 : X + u - x ≤ -5 ∨ 5 ≤ X + u - x ∨ Y + v - y ≤ -5 ∨ 5 ≤ Y + v - y := by omega
        have r := finishE (by omega) hon hQ hB (by simp only [ne_eq, Prod.mk.injEq]; exact hq) hnn hd5 hk hcl ih
        refine ⟨(X + u, Y + v), (a, b), Or.inl ⟨rfl, hon, ?_, ?_, ?_, ?_⟩, r.1, r.2⟩
        · unfold Near; simp only; omega
        · simp only [ne_eq, Prod.mk.injEq]; omega
        · simp only [ne_eq, Prod.mk.injEq]; exact hq
        · unfold Near; simp only; omega
      · -- the queen moves
        rw [ek] at hcl
        have hon : OnBoard m m (a', b') := h4
        have hd5 : X - x ≤ -5 ∨ 5 ≤ X - x ∨ Y - y ≤ -5 ∨ 5 ≤ Y - y := by omega
        have hWQ' : ((X, Y) : Sq) ≠ (a', b') := by simp only [ne_eq, Prod.mk.injEq]; omega
        have hk' : ¬KnightCorner m m (a', b') (x, y) := by
          rintro ⟨σ, τ, hs1, ht1, k1, k2, k3, k4, k5⟩
          simp only at k1 k2 k3 k4 k5
          clear hns hcl ih hc hf hf' hd5 hs ge
          unfold GQ at h7
          rcases hs1 with rfl | rfl
          · have := k1 rfl
            rcases ht1 with rfl | rfl
            · have := k3 rfl; omega
            · have := k4 rfl; omega
          · have := k2 rfl
            rcases ht1 with rfl | rfl
            · have := k3 rfl; omega
            · have := k4 rfl; omega
        have r := finishE (by omega) hW hon hB hWQ' (by unfold Near; simp only; omega) hd5 hk' hcl ih
        refine ⟨(X, Y), (a', b'), Or.inr ⟨rfl, hon, fun e => hWQ' e.symm, ?_, hs, ?_⟩, r.1, r.2⟩
        · simp only [ne_eq, Prod.mk.injEq]; omega
        · -- Black's king is not in the way, else he would be in check
          obtain ⟨d, hd, t, t0, e1, e2, free⟩ := hs
          refine ⟨d, hd, t, t0, e1, e2, fun j j0 jt c => hns ⟨d, hd, j, j0, c.1, c.2, fun i i0 ij => free i i0 (by omega)⟩⟩
    · exact hH (k+1) X Y a b x y hL hf hc

end QMate
