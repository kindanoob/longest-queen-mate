import White.Walk3
import White.Corner
namespace QMate

/-- the bound k of every class is at least the distance between the kings -/
theorem cls_ge {m n s h F : Int} {SP : Prop} {k X Y a b x y : Int} (S : Shape m n s h F SP) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < n)
    (hX : 0 ≤ X ∧ X < m) (hY : 0 ≤ Y ∧ Y < n) (hc : Cls m n s h F SP k X Y a b x y) :
    X - x ≤ k ∧ x - X ≤ k ∧ Y - y ≤ k ∧ y - Y ≤ k := by
  have m8 := S.m8; have mn := S.mn
  have tx := T_bd m8 hx.1 hx.2
  have ty := T_bd (by omega) hy.1 hy.2
  have hF : n + s - 3 ≤ F := by have := S.hF; split at this <;> omega
  have hs := S.hs
  have s4 : 4 ≤ s := by omega
  cases hc with
  | a h1 d => obtain ⟨a1, a2, a3, a4⟩ := h1; omega
  | l h1 d => obtain ⟨a0, a1, a2, a3, a4, a5⟩ := h1; omega
  | sb h1 d => obtain ⟨a0, a1, a2, a3, a4, a5⟩ := h1; clear a5; omega
  | hb h1 d => obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h1; omega
  | ly h1 d => obtain ⟨a0, a1, a2⟩ := h1; unfold Apart at d; omega
  | lx h1 d => obtain ⟨a0, a1, a2⟩ := h1; unfold Apart at d; omega
  | ct h1 d => obtain ⟨a0, a1, a2, a3, a4, a5⟩ := h1; unfold Apart at d; omega
  | ys h1 d => obtain ⟨a0, a1, a2, a3, a4⟩ := h1; clear a3; unfold Apart at d; omega
  | xs h1 d =>
    obtain ⟨a0, a1, a2, a3⟩ := h1
    have a4 : T n y - 2 ≤ Y ∧ Y ≤ T n y + 2 := by omega
    clear a3; unfold Apart at d; omega
  | yh h1 d => obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h1; clear a6; unfold Apart at d; omega
  | xh h1 d => obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h1; unfold Apart at d; omega

/-- the hand-over: what the table has to give when the kings have come close -/
def Handover (m n : Nat) (s h F : Int) (SP : Prop) : Prop :=
  ∀ (k : Nat) (X Y a b x y : Int), Legal m n (X, Y) (a, b) (x, y) → ¬Far X Y x y → Cls m n s h F SP k X Y a b x y → Win m n k (X, Y) (a, b) (x, y)

/-- all moves of the walk together -/
theorem step_all {m n s h F : Int} {SP : Prop} {k X Y a b x y : Int} (S : Shape m n s h F SP) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < n)
    (hX : 0 ≤ X ∧ X < m) (hY : 0 ≤ Y ∧ Y < n) (hf : Far X Y x y) (hc : Cls m n s h F SP k X Y a b x y)
    (hq : X = Y → X < x → a = X + 1 → b = Y + 1 → x ≠ y) :
    KingMove m n s h F SP k X Y a b x y ∨
    ∃ a' b', a = X + 1 ∧ b = Y + 1 ∧ X = Y ∧ (a < a' ∧ a' = b' ∧ (a' = h ∨ (a' = h + 1 ∧ y ≤ h + 1)) ∨ (a' = a ∧ b' = h ∧ a < h ∧ h ≤ x)) ∧ a' < m ∧ b' < n ∧
      ¬(x - a' ≤ 1 ∧ a' - x ≤ 1 ∧ y - b' ≤ 1 ∧ b' - y ≤ 1) ∧ Closed m n s h F SP (k-1) X Y a' b' x y := by
  cases hc with
  | a h1 d =>
    by_cases hd : SP ∧ X = Y ∧ k = F - X ∧ a = X + 1 ∧ b = Y + 1
    · have hxy : x ≠ y := by
        intro e
        have tx := T_bd S.m8 hx.1 hx.2
        obtain ⟨a1, _⟩ := h1
        have : X < x := by unfold Far at hf; omega
        exact hq hd.2.1 this hd.2.2.2.1 hd.2.2.2.2 e
      rcases step_diag S hx hy hX hY hf h1 hd.1 hd.2.1 hd.2.2.2 hxy with r | ⟨a', b', r⟩
      · exact Or.inl r
      · exact Or.inr ⟨a', b', hd.2.2.2.1, hd.2.2.2.2, hd.2.1, r⟩
    · exact Or.inl (step_ca S hx hy hX hY hf h1 hd)
  | l h1 d => exact Or.inl (step_cl S hx hy hX hY hf h1)
  | sb h1 d => exact Or.inl (step_sb S hx hy hX hY hf h1)
  | hb h1 d => exact Or.inl (step_hb S hx hy hX hY hf h1)
  | ly h1 d => exact Or.inl (step_ly S hx hy hX hY hf h1)
  | lx h1 d => exact Or.inl (step_lx S hx hy hX hY hf h1)
  | ct h1 d => exact Or.inl (step_ct S hx hy hX hY hf h1)
  | ys h1 d => exact Or.inl (step_ys S hx hy hX hY hf h1)
  | xs h1 d => exact Or.inl (step_xs S hx hy hX hY hf h1)
  | yh h1 d => exact Or.inl (step_yh S hx hy hX hY hf h1)
  | xh h1 d => exact Or.inl (step_xh S hx hy hX hY hf h1)

/-- after White's move every reply is again a legal position of the classes, and Black is not stalemated -/
theorem finish {m n : Nat} {s h F : Int} {SP : Prop} (hm : 3 ≤ m) (hn : 3 ≤ n) {k : Nat} {X Y a b x y : Int}
    (hW : OnBoard m n (X, Y)) (hQ : OnBoard m n (a, b)) (hB : OnBoard m n (x, y)) (hWQ : ((X, Y) : Sq) ≠ (a, b)) (hnn : ¬Near (a, b) (x, y))
    (hfar : X - x ≤ -5 ∨ 5 ≤ X - x ∨ Y - y ≤ -5 ∨ 5 ≤ Y - y) (hk : ¬KnightCorner m n (a, b) (x, y))
    (hcl : Closed m n s h F SP k X Y a b x y)
    (ih : ∀ (X Y a b x y : Int), Legal m n (X, Y) (a, b) (x, y) → Cls m n s h F SP k X Y a b x y → Win m n k (X, Y) (a, b) (x, y)) :
    (Sees (X, Y) (a, b) (x, y) ∨ ∃ B', BMove m n (X, Y) (a, b) (x, y) B') ∧
      ∀ B', BMove m n (X, Y) (a, b) (x, y) B' → B' ≠ (a, b) ∧ Win m n k (X, Y) (a, b) B' := by
  constructor
  · have hQB : ((a, b) : Sq) ≠ (x, y) := by
      intro e; apply hnn; rw [e]; unfold Near; omega
    rcases live (W := (X, Y)) hm hn hB hQB (by simp only; omega) with r | r | r
    · exact Or.inl r
    · exact Or.inr r
    · exact absurd r hk
  · rintro ⟨x', y'⟩ hmv
    have hmv' := hmv
    obtain ⟨h1, h2, h3, h4, h5⟩ := hmv
    have hne : ((x', y') : Sq) ≠ (a, b) := by
      intro e; rw [e] at h2; exact hnn h2
    refine ⟨hne, ih X Y a b x' y' ⟨hW, hQ, h1, hWQ, fun e => hne e.symm, h4, h5⟩ ?_⟩
    unfold Near at h2; unfold OnBoard at h1; simp only at h1 h2
    have := hcl (x' - x) (y' - y) (by omega) (by omega) (by omega) (by omega)
    rwa [show x + (x' - x) = x' by omega, show y + (y' - y) = y' by omega] at this

/-- the walk: every position of the classes is won in time -/
theorem walk {m n : Nat} {s h F : Int} {SP : Prop} (S : Shape m n s h F SP) (hH : Handover m n s h F SP) (hC : CornerBase m n) (hC' : CornerBase n m) :
    ∀ (k : Nat) (X Y a b x y : Int), Legal m n (X, Y) (a, b) (x, y) → Cls m n s h F SP k X Y a b x y → Win m n k (X, Y) (a, b) (x, y) := by
  have m8 := S.m8; have mn := S.mn
  intro k
  induction k with
  | zero =>
    intro X Y a b x y hL hc
    by_cases hf : Far X Y x y
    · obtain ⟨hW, hQ, hB, _⟩ := hL
      unfold OnBoard at hW hB; simp only at hW hB
      have := cls_ge S ⟨hB.1, hB.2.1⟩ hB.2.2 ⟨hW.1, hW.2.1⟩ hW.2.2 hc
      unfold Far at hf; omega
    · exact hH 0 X Y a b x y hL hf hc
  | succ k ih =>
    intro X Y a b x y hL hc
    by_cases hf : Far X Y x y
    · have hL' := hL
      obtain ⟨hW, hQ, hB, hWQ, hQB, hWB, hns⟩ := hL
      have hW' := hW; have hB' := hB; have hQ' := hQ
      unfold OnBoard at hW' hB' hQ'; simp only at hW' hB' hQ'
      have ge := cls_ge S ⟨hB'.1, hB'.2.1⟩ hB'.2.2 ⟨hW'.1, hW'.2.1⟩ hW'.2.2 hc
      have hf' := hf
      unfold Far at hf'
      by_cases hk : KnightCorner m n (a, b) (x, y)
      · exact knight_corner (by omega) (by omega) hC hC' hW hk (by simp only; omega) (by simp only; omega)
      have hnn := not_near_of_quiet hQB hns
      have hdiag : X = Y → X < x → a = X + 1 → b = Y + 1 → x ≠ y := by
        intro e1 e0 e2 e3 e4
        apply hns
        apply sees_of_lined
        · unfold Lined; simp only; omega
        · exact hQB
        · left; simp only; omega
      have ek : ((k + 1 : Nat) : Int) - 1 = k := by omega
      rcases step_all S ⟨hB'.1, hB'.2.1⟩ hB'.2.2 ⟨hW'.1, hW'.2.1⟩ hW'.2.2 hf hc hdiag with ⟨u, v, hu, hcl⟩ | ⟨a', b', e1, e2, e3, h4, h5, h6, h7, hcl⟩
      · -- a king move
        rw [ek] at hcl
        obtain ⟨u1, u2, v1, v2, h0, hq, x1, x2, y1, y2⟩ := hu
        have hon : OnBoard m n (X + u, Y + v) := ⟨x1, x2, y1, y2⟩
        have hd5 : X + u - x ≤ -5 ∨ 5 ≤ X + u - x ∨ Y + v - y ≤ -5 ∨ 5 ≤ Y + v - y := by omega
        have r := finish (by omega) (by omega) hon hQ hB (by simp only [ne_eq, Prod.mk.injEq]; exact hq) hnn hd5 hk hcl ih
        refine ⟨(X + u, Y + v), (a, b), Or.inl ⟨rfl, hon, ?_, ?_, ?_, ?_⟩, r.1, r.2⟩
        · unfold Near; simp only; omega
        · simp only [ne_eq, Prod.mk.injEq]; omega
        · simp only [ne_eq, Prod.mk.injEq]; exact hq
        · unfold Near; simp only; omega
      · -- the queen moves
        rw [ek] at hcl
        have hs := S.hs; have hh := S.hh
        have hon : OnBoard m n (a', b') := by unfold OnBoard; simp only; omega
        have hd5 : X - x ≤ -5 ∨ 5 ≤ X - x ∨ Y - y ≤ -5 ∨ 5 ≤ Y - y := by omega
        have hxy : X < x → x ≠ y := fun h => hdiag e3 h e1 e2
        have hWQ' : ((X, Y) : Sq) ≠ (a', b') := by simp only [ne_eq, Prod.mk.injEq]; omega
        have hk' : ¬KnightCorner m n (a', b') (x, y) := by
          rintro ⟨σ, τ, hs1, ht1, k1, k2, k3, k4, k5⟩
          simp only at k1 k2 k3 k4 k5
          clear hxy hns hcl hL' ih hc hdiag
          rcases ht1 with rfl | rfl
          · have := k3 rfl; omega
          · have := k4 rfl; omega
        have r := finish (by omega) (by omega) hW hon hB hWQ' (by unfold Near; simp only; omega) hd5 hk' hcl ih
        refine ⟨(X, Y), (a', b'), Or.inr ⟨rfl, hon, fun e => hWQ' e.symm, ?_, ?_, ?_⟩, r.1, r.2⟩
        · simp only [ne_eq, Prod.mk.injEq]; omega
        · apply sees_of_lined
          · unfold Lined; simp only; omega
          · simp only [ne_eq, Prod.mk.injEq]; omega
          · left; simp only; omega
        · apply sees_of_lined
          · unfold Lined; simp only; omega
          · simp only [ne_eq, Prod.mk.injEq]; omega
          · by_cases hXx : X < x
            · have := hxy hXx
              right; left; simp only; omega
            · left; simp only; omega
    · exact hH (k+1) X Y a b x y hL hf hc

end QMate
