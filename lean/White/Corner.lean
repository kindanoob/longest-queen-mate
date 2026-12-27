import White.Geom
namespace QMate

/-- White's queen a knight's move from Black's king, who is in a corner -/
def KnightCorner (m n : Nat) (Q B : Sq) : Prop :=
  ∃ σ τ : Int, (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧ (σ = 1 → B.1 = 0) ∧ (σ = -1 → B.1 = m - 1) ∧ (τ = 1 → B.2 = 0) ∧ (τ = -1 → B.2 = n - 1) ∧
    ((Q.1 = B.1 + σ ∧ Q.2 = B.2 + 2 * τ) ∨ (Q.1 = B.1 + 2 * σ ∧ Q.2 = B.2 + τ))

/-- of the three squares in one quadrant next to Black's king one is free, unless the queen checks or is a knight's move away -/
theorem quad {q1 q2 σ τ : Int} (hs : σ = 1 ∨ σ = -1) (ht : τ = 1 ∨ τ = -1)
    (h1 : Lined (q1, q2) (σ, 0)) (h2 : Lined (q1, q2) (0, τ)) (h3 : Lined (q1, q2) (σ, τ)) :
    (Lined (q1, q2) (0, 0) ∧ -3 ≤ q1 ∧ q1 ≤ 3 ∧ -3 ≤ q2 ∧ q2 ≤ 3) ∨ (q1 = σ ∧ q2 = 2 * τ) ∨ (q1 = 2 * σ ∧ q2 = τ) := by
  unfold Lined at *
  simp only at *
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> omega

theorem lined_shift {q t : Sq} {b1 b2 : Int} : Lined q t ↔ Lined (q.1 - b1, q.2 - b2) (t.1 - b1, t.2 - b2) := by
  unfold Lined; simp only; omega

/-- with White's king at least four squares away Black is in check, or can move, or stands in a corner with the queen a knight's move away -/
theorem live {m n : Nat} (hm : 3 ≤ m) (hn : 3 ≤ n) {W Q B : Sq} (hB : OnBoard m n B) (hQB : Q ≠ B)
    (hf : W.1 - B.1 ≤ -4 ∨ 4 ≤ W.1 - B.1 ∨ W.2 - B.2 ≤ -4 ∨ 4 ≤ W.2 - B.2) :
    Sees W Q B ∨ (∃ B', BMove m n W Q B B') ∨ KnightCorner m n Q B := by
  by_cases hs : Sees W Q B
  · exact Or.inl hs
  right
  by_cases hmv : ∃ B', BMove m n W Q B B'
  · exact Or.inl hmv
  right
  obtain ⟨b1, b2⟩ := B
  obtain ⟨q1, q2⟩ := Q
  obtain ⟨w1, w2⟩ := W
  unfold OnBoard at hB; simp only at hB hf
  -- every neighbouring square on the board is on a line of the queen
  have key : ∀ i j : Int, -1 ≤ i ∧ i ≤ 1 → -1 ≤ j ∧ j ≤ 1 → ¬(i = 0 ∧ j = 0) → 0 ≤ b1 + i ∧ b1 + i < m → 0 ≤ b2 + j ∧ b2 + j < n →
      Lined (q1 - b1, q2 - b2) (i, j) := by
    intro i j hi hj h0 h1 h2
    have : Sees (w1, w2) (q1, q2) (b1 + i, b2 + j) := by
      apply Classical.byContradiction
      intro hns
      refine hmv ⟨(b1 + i, b2 + j), ⟨h1.1, h1.2, h2.1, h2.2⟩, ?_, ?_, ?_, hns⟩
      · unfold Near; simp only; omega
      · simp only [ne_eq, Prod.mk.injEq]; omega
      · unfold Near; simp only; omega
    have h := (lined_shift (b1 := b1) (b2 := b2)).mp (lined_of_sees this)
    simp only at h
    have e1 : b1 + i - b1 = i := by omega
    have e2 : b2 + j - b2 = j := by omega
    rwa [e1, e2] at h
  have nl : ¬(Lined (q1 - b1, q2 - b2) (0, 0) ∧ -3 ≤ q1 - b1 ∧ q1 - b1 ≤ 3 ∧ -3 ≤ q2 - b2 ∧ q2 - b2 ≤ 3) := by
    rintro ⟨h, h1, h2, h3, h4⟩
    apply hs
    apply sees_of_lined
    · unfold Lined at *; simp only at *; omega
    · exact hQB
    · left; simp only; omega
  have q4 : ∀ σ τ : Int, (σ = 1 ∨ σ = -1) → (τ = 1 ∨ τ = -1) → 0 ≤ b1 + σ ∧ b1 + σ < m → 0 ≤ b2 + τ ∧ b2 + τ < n →
      (q1 - b1 = σ ∧ q2 - b2 = 2 * τ) ∨ (q1 - b1 = 2 * σ ∧ q2 - b2 = τ) := by
    intro σ τ hs' ht h1 h2
    have := quad hs' ht (key σ 0 (by omega) (by omega) (by omega) h1 (by omega)) (key 0 τ (by omega) (by omega) (by omega) (by omega) h2)
      (key σ τ (by omega) (by omega) (by omega) h1 h2)
    exact this.resolve_left nl
  have e1 : b1 = 0 ∨ b1 = m - 1 := by
    apply Classical.byContradiction
    intro hc
    rcases (by omega : (0 ≤ b2 + 1 ∧ b2 + 1 < (n:Int)) ∨ (0 ≤ b2 + -1 ∧ b2 + -1 < (n:Int))) with h | h
    · have := q4 1 1 (by omega) (by omega) (by omega) h
      have := q4 (-1) 1 (by omega) (by omega) (by omega) h
      omega
    · have := q4 1 (-1) (by omega) (by omega) (by omega) h
      have := q4 (-1) (-1) (by omega) (by omega) (by omega) h
      omega
  have e2 : b2 = 0 ∨ b2 = n - 1 := by
    apply Classical.byContradiction
    intro hc
    rcases (by omega : (0 ≤ b1 + 1 ∧ b1 + 1 < (m:Int)) ∨ (0 ≤ b1 + -1 ∧ b1 + -1 < (m:Int))) with h | h
    · have := q4 1 1 (by omega) (by omega) h (by omega)
      have := q4 1 (-1) (by omega) (by omega) h (by omega)
      omega
    · have := q4 (-1) 1 (by omega) (by omega) h (by omega)
      have := q4 (-1) (-1) (by omega) (by omega) h (by omega)
      omega
  refine ⟨if b1 = 0 then 1 else -1, if b2 = 0 then 1 else -1, by split <;> omega, by split <;> omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; split at h <;> simp only <;> omega
  · intro h; split at h <;> simp only <;> omega
  · intro h; split at h <;> simp only <;> omega
  · intro h; split at h <;> simp only <;> omega
  · have := q4 (if b1 = 0 then 1 else -1) (if b2 = 0 then 1 else -1) (by split <;> omega) (by split <;> omega) (by split <;> omega) (by split <;> omega)
    simp only; omega

/-! ### Black in the corner -/

/-- what the table has to give: Black on (0,0) or (0,1), queen on (1,3), White's king 5 or 6 away from the corner -/
def CornerBase (m n : Nat) : Prop :=
  ∀ X Y b : Int, OnBoard m n (X, Y) → (b = 0 ∨ b = 1) →
    (max X Y = 5 → Win m n 4 (X, Y) (1, 3) (0, b)) ∧ (max X Y = 6 → Win m n 5 (X, Y) (1, 3) (0, b))

theorem seen13 {X Y t1 t2 : Int} (h : 5 ≤ max X Y) (ht : (t1 = 1 ∧ t2 < 3 ∧ 0 ≤ t2) ∨ (t1 = 0 ∧ t2 = 2)) : Sees (X, Y) (1, 3) (t1, t2) := by
  apply sees_of_lined
  · unfold Lined; simp only; omega
  · simp only [ne_eq, Prod.mk.injEq]; omega
  · left; simp only; omega
theorem not_seen13 {X Y t2 : Int} (ht : t2 = 0 ∨ t2 = 1) : ¬Sees (X, Y) (1, 3) (0, t2) := by
  intro h; have := lined_of_sees h; unfold Lined at this; simp only at this; omega

theorem corner_replies {m n : Nat} {X Y b : Int} (h : 5 ≤ max X Y) (hb : b = 0 ∨ b = 1) {B' : Sq} (hm : BMove m n (X, Y) (1, 3) (0, b) B') :
    ∃ b', (b' = 0 ∨ b' = 1) ∧ B' = (0, b') := by
  obtain ⟨t1, t2⟩ := B'
  obtain ⟨h1, h2, h3, h4, h5⟩ := hm
  unfold OnBoard at h1; unfold Near at h2; simp only [ne_eq, Prod.mk.injEq] at h1 h2 h3
  by_cases hs : (t1 = 1 ∧ t2 < 3 ∧ 0 ≤ t2) ∨ (t1 = 0 ∧ t2 = 2)
  · exact absurd (seen13 h hs) h5
  · refine ⟨t2, by omega, ?_⟩
    simp only [Prod.mk.injEq, and_true]; omega

theorem shuffle {m n : Nat} (hm : 8 ≤ m) (hn : 8 ≤ n) (hC : CornerBase m n) : ∀ (e : Nat) (X Y b : Int), OnBoard m n (X, Y) → (b = 0 ∨ b = 1) →
    max X Y = e + 5 → Win m n (e + 4) (X, Y) (1, 3) (0, b)
  | 0, X, Y, b, h, hb, he => (hC X Y b h hb).1 (by omega)
  | 1, X, Y, b, h, hb, he => (hC X Y b h hb).2 (by omega)
  | e+2, X, Y, b, h, hb, he => by
    unfold OnBoard at h; simp only at h
    have hX : ∃ X' Y', max X' Y' = ((e + 1 : Nat) : Int) + 5 ∧ (X' = X ∨ X' = X - 1) ∧ (Y' = Y ∨ Y' = Y - 1) ∧ 0 ≤ X' ∧ 0 ≤ Y' ∧ ¬(X' = X ∧ Y' = Y) :=
      ⟨if X = max X Y then X - 1 else X, if Y = max X Y then Y - 1 else Y, by split <;> split <;> omega, by split <;> omega, by split <;> omega,
        by split <;> omega, by split <;> omega, by split <;> split <;> omega⟩
    obtain ⟨X', Y', h1, h2, h3, h4, h5, h6⟩ := hX
    have hon : OnBoard m n (X', Y') := by unfold OnBoard; simp only; omega
    refine ⟨(X', Y'), (1, 3), Or.inl ⟨rfl, hon, ?_, ?_, ?_, ?_⟩, Or.inr ⟨(0, 1 - b), ?_, ?_, ?_, ?_, not_seen13 (by omega)⟩, ?_⟩
    · unfold Near; simp only; omega
    · simp only [ne_eq, Prod.mk.injEq]; omega
    · simp only [ne_eq, Prod.mk.injEq]; omega
    · unfold Near; simp only; omega
    · unfold OnBoard; simp only; omega
    · unfold Near; simp only; omega
    · simp only [ne_eq, Prod.mk.injEq]; omega
    · unfold Near; simp only; omega
    · intro B' hB'
      obtain ⟨b', hb', rfl⟩ := corner_replies (by omega) hb hB'
      exact ⟨by simp only [ne_eq, Prod.mk.injEq]; omega, shuffle hm hn hC (e+1) X' Y' b' hon hb' h1⟩

/-- Black on (0,0), queen on (1,2): won in as many moves as the kings are apart -/
theorem corner00 {m n : Nat} (hm : 8 ≤ m) (hn : 8 ≤ n) (hC : CornerBase m n) {e : Nat} {X Y : Int} (h : OnBoard m n (X, Y)) (he : max X Y = e + 5) :
    Win m n (e + 5) (X, Y) (1, 2) (0, 0) := by
  unfold OnBoard at h; simp only at h
  refine ⟨(X, Y), (1, 3), Or.inr ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩, Or.inr ⟨(0, 1), ?_, ?_, ?_, ?_, not_seen13 (by omega)⟩, ?_⟩
  · unfold OnBoard; simp only; omega
  · simp only [ne_eq, Prod.mk.injEq]; omega
  · simp only [ne_eq, Prod.mk.injEq]; omega
  · apply sees_of_lined
    · left; rfl
    · simp only [ne_eq, Prod.mk.injEq]; omega
    · left; simp only; omega
  · apply sees_of_lined
    · left; rfl
    · simp only [ne_eq, Prod.mk.injEq]; omega
    · left; simp only; omega
  · unfold OnBoard; simp only; omega
  · unfold Near; simp only; omega
  · simp only [ne_eq, Prod.mk.injEq]; omega
  · unfold Near; simp only; omega
  · intro B' hB'
    obtain ⟨b', hb', rfl⟩ := corner_replies (by omega) (Or.inl rfl) hB'
    exact ⟨by simp only [ne_eq, Prod.mk.injEq]; omega, shuffle hm hn hC e X Y b' h hb' he⟩

/-- any corner -/
theorem knight_corner {m n : Nat} (hm : 8 ≤ m) (hn : 8 ≤ n) (hC : CornerBase m n) (hC' : CornerBase n m) {W Q B : Sq} (hW : OnBoard m n W)
    (hk : KnightCorner m n Q B) {k : Nat} (hd : W.1 - B.1 ≤ k ∧ B.1 - W.1 ≤ k ∧ W.2 - B.2 ≤ k ∧ B.2 - W.2 ≤ k)
    (h5 : W.1 - B.1 ≤ -5 ∨ 5 ≤ W.1 - B.1 ∨ W.2 - B.2 ≤ -5 ∨ 5 ≤ W.2 - B.2) : Win m n k W Q B := by
  -- first for the corner (0,0)
  have base : ∀ {m n : Nat}, 8 ≤ m → 8 ≤ n → CornerBase m n → CornerBase n m → ∀ {W Q : Sq}, OnBoard m n W → (Q = (1, 2) ∨ Q = (2, 1)) →
      W.1 ≤ k ∧ W.2 ≤ k → 5 ≤ W.1 ∨ 5 ≤ W.2 → Win m n k W Q (0, 0) := by
    intro m n hm hn hC hC' W Q hW hQ hd h5
    obtain ⟨X, Y⟩ := W
    simp only at hd h5
    have hW' := hW
    unfold OnBoard at hW'; simp only at hW'
    have he : max X Y = ((max X Y - 5).toNat : Int) + 5 := by omega
    rcases hQ with rfl | rfl
    · exact (corner00 hm hn hC hW he).mono (by omega)
    · have := (symS n m).win (corner00 (X := Y) (Y := X) hn hm hC' (by unfold OnBoard; simp only; omega) (by rw [Int.max_comm]; exact he))
      exact this.mono (by omega)
  obtain ⟨σ, τ, hs, ht, a1, a2, a3, a4, hq⟩ := hk
  obtain ⟨X, Y⟩ := W
  obtain ⟨q1, q2⟩ := Q
  obtain ⟨b1, b2⟩ := B
  unfold OnBoard at hW
  simp only at *
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · have e1 := a1 rfl; have e2 := a3 rfl; subst e1; subst e2
    exact base hm hn hC hC' hW (by simp only [Prod.mk.injEq]; omega) (by omega) (by simp only; omega)
  · have e1 := a1 rfl; have e2 := a4 rfl; subst e1; subst e2
    have := (symY m n).win (base (W := (X, n - 1 - Y)) (Q := (q1, n - 1 - q2)) hm hn hC hC' (by unfold OnBoard; simp only; omega)
      (by simp only [Prod.mk.injEq]; omega) (by simp only; omega) (by simp only; omega))
    simpa only [mirY, Int.sub_sub_self, Int.sub_zero] using this
  · have e1 := a2 rfl; have e2 := a3 rfl; subst e1; subst e2
    have := (symX m n).win (base (W := (m - 1 - X, Y)) (Q := (m - 1 - q1, q2)) hm hn hC hC' (by unfold OnBoard; simp only; omega)
      (by simp only [Prod.mk.injEq]; omega) (by simp only; omega) (by simp only; omega))
    simpa only [mirX, Int.sub_sub_self, Int.sub_zero] using this
  · have e1 := a2 rfl; have e2 := a4 rfl; subst e1; subst e2
    have := ((symX m n).comp (symY m n)).win (base (W := (m - 1 - X, n - 1 - Y)) (Q := (m - 1 - q1, n - 1 - q2)) hm hn hC hC' (by unfold OnBoard; simp only; omega)
      (by simp only [Prod.mk.injEq]; omega) (by simp only; omega) (by simp only; omega))
    simpa only [mirX, mirY, Int.sub_sub_self, Int.sub_zero] using this

end QMate
