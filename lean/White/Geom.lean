import Rules
/-! Mirror images, stalemate, and the corner in which Black could be stalemated. -/
namespace QMate

structure Sym (m n m' n' : Nat) (f : Sq → Sq) : Prop where
  on : ∀ p, OnBoard m n p ↔ OnBoard m' n' (f p)
  near : ∀ p q, Near p q ↔ Near (f p) (f q)
  sees : ∀ p q r, Sees p q r ↔ Sees (f p) (f q) (f r)
  inj : ∀ p q, f p = f q ↔ p = q
  surj : ∀ p, ∃ q, f q = p

theorem Sym.legal {m n m' n' : Nat} {f : Sq → Sq} (S : Sym m n m' n' f) {W Q B : Sq} : Legal m n W Q B ↔ Legal m' n' (f W) (f Q) (f B) := by
  unfold Legal
  rw [← S.on, ← S.on, ← S.on, ← S.near, ← S.sees]
  simp only [ne_eq, S.inj]

theorem Sym.bmove {m n m' n' : Nat} {f : Sq → Sq} (S : Sym m n m' n' f) {W Q B B' : Sq} : BMove m n W Q B B' ↔ BMove m' n' (f W) (f Q) (f B) (f B') := by
  unfold BMove
  rw [← S.on, ← S.near, ← S.near, ← S.sees]
  simp only [ne_eq, S.inj]

theorem Sym.wmove {m n m' n' : Nat} {f : Sq → Sq} (S : Sym m n m' n' f) {W Q B W' Q' : Sq} :
    WMove m n W Q B W' Q' ↔ WMove m' n' (f W) (f Q) (f B) (f W') (f Q') := by
  unfold WMove
  rw [← S.on, ← S.on, ← S.near, ← S.near, ← S.sees, ← S.sees]
  simp only [ne_eq, S.inj]

theorem Sym.win {m n m' n' : Nat} {f : Sq → Sq} (S : Sym m n m' n' f) : ∀ {k : Nat} {W Q B : Sq},
    Win m n k W Q B → Win m' n' k (f W) (f Q) (f B)
  | 0, _, _, _, h => h.elim
  | k+1, W, Q, B, ⟨W', Q', mv, live, all⟩ => by
    refine ⟨f W', f Q', S.wmove.mp mv, ?_, ?_⟩
    · rcases live with h | ⟨B', h⟩
      · exact Or.inl ((S.sees _ _ _).mp h)
      · exact Or.inr ⟨f B', S.bmove.mp h⟩
    · intro B2 hb
      obtain ⟨B', rfl⟩ := S.surj B2
      have := all B' (S.bmove.mpr hb)
      exact ⟨fun e => this.1 ((S.inj _ _).mp e), S.win this.2⟩

def mirX (m : Nat) (p : Sq) : Sq := ((m : Int) - 1 - p.1, p.2)
def swap (p : Sq) : Sq := (p.2, p.1)

theorem sees_mir {m : Nat} {p q r : Sq} (h : Sees p q r) : Sees (mirX m p) (mirX m q) (mirX m r) := by
  obtain ⟨d, hd, k, k0, e1, e2, hj⟩ := h
  refine ⟨(-d.1, d.2), by unfold Dir at *; simp only; omega, k, k0, ?_, ?_, ?_⟩
  · unfold mirX; simp only [Int.mul_neg]; omega
  · unfold mirX; simp only; omega
  · intro j a b c
    apply hj j a b
    unfold mirX at c; simp only [Int.mul_neg] at c; omega
theorem mir_mir (m : Nat) (p : Sq) : mirX m (mirX m p) = p := by unfold mirX; ext <;> simp <;> omega
theorem swap_swap (p : Sq) : swap (swap p) = p := rfl

theorem sees_swap {p q r : Sq} (h : Sees p q r) : Sees (swap p) (swap q) (swap r) := by
  obtain ⟨d, hd, k, k0, e1, e2, hj⟩ := h
  exact ⟨(d.2, d.1), by unfold Dir at *; simp only; omega, k, k0, e2, e1, fun j a b c => hj j a b ⟨c.2, c.1⟩⟩

theorem symX (m n : Nat) : Sym m n m n (mirX m) where
  on p := by unfold OnBoard mirX; simp only; omega
  near p q := by unfold Near mirX; simp only; omega
  sees p q r := ⟨sees_mir, fun h => by have := sees_mir (m := m) h; rwa [mir_mir, mir_mir, mir_mir] at this⟩
  inj p q := ⟨fun h => by have := congrArg (mirX m) h; rwa [mir_mir, mir_mir] at this, fun h => by rw [h]⟩
  surj p := ⟨mirX m p, mir_mir m p⟩

theorem symS (m n : Nat) : Sym m n n m swap where
  on p := by unfold OnBoard swap; simp only; omega
  near p q := by unfold Near swap; simp only; omega
  sees p q r := ⟨sees_swap, sees_swap⟩
  inj p q := ⟨fun h => by have := congrArg swap h; rwa [swap_swap, swap_swap] at this, fun h => by rw [h]⟩
  surj p := ⟨swap p, rfl⟩

theorem Sym.comp {m n m' n' m2 n2 : Nat} {f g : Sq → Sq} (S : Sym m n m' n' f) (R : Sym m' n' m2 n2 g) : Sym m n m2 n2 (fun p => g (f p)) where
  on p := (S.on p).trans (R.on _)
  near p q := (S.near p q).trans (R.near _ _)
  sees p q r := (S.sees p q r).trans (R.sees _ _ _)
  inj p q := (R.inj _ _).trans (S.inj _ _)
  surj p := by obtain ⟨q, hq⟩ := R.surj p; obtain ⟨r, hr⟩ := S.surj q; exact ⟨r, by rw [hr, hq]⟩

def mirY (n : Nat) (p : Sq) : Sq := (p.1, (n : Int) - 1 - p.2)
theorem symY (m n : Nat) : Sym m n m n (mirY n) := ((symS m n).comp (symX n m)).comp (symS n m)

/-! ### lines -/

/-- t is on a line of the queen q, whatever stands in between -/
def Lined (q t : Sq) : Prop := q.1 = t.1 ∨ q.2 = t.2 ∨ q.1 - q.2 = t.1 - t.2 ∨ q.1 + q.2 = t.1 + t.2

theorem lined_of_sees {x q t : Sq} (h : Sees x q t) : Lined q t := by
  obtain ⟨⟨d1, d2⟩, hd, k, k0, e1, e2, _⟩ := h
  unfold Dir at hd; simp only at hd e1 e2
  have : (d1 = 1 ∧ d2 = 0) ∨ (d1 = -1 ∧ d2 = 0) ∨ (d1 = 0 ∧ d2 = 1) ∨ (d1 = 0 ∧ d2 = -1) ∨
    (d1 = 1 ∧ d2 = 1) ∨ (d1 = 1 ∧ d2 = -1) ∨ (d1 = -1 ∧ d2 = 1) ∨ (d1 = -1 ∧ d2 = -1) := by omega
  unfold Lined
  rcases this with h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;> omega

/-- on a line and nothing in between -/
theorem sees_of_lined {x q t : Sq} (h : Lined q t) (hne : q ≠ t)
    (hb : ¬((q.1 ≤ x.1 ∧ x.1 ≤ t.1 ∨ t.1 ≤ x.1 ∧ x.1 ≤ q.1) ∧ (q.2 ≤ x.2 ∧ x.2 ≤ t.2 ∨ t.2 ≤ x.2 ∧ x.2 ≤ q.2)) ∨
      ¬((q.1 = x.1 ∧ q.1 = t.1) ∨ (q.2 = x.2 ∧ q.2 = t.2) ∨ (q.1 - q.2 = x.1 - x.2 ∧ q.1 - q.2 = t.1 - t.2) ∨ (q.1 + q.2 = x.1 + x.2 ∧ q.1 + q.2 = t.1 + t.2)) ∨
      x = q ∨ x = t) :
    Sees x q t := by
  obtain ⟨q1, q2⟩ := q
  obtain ⟨t1, t2⟩ := t
  obtain ⟨x1, x2⟩ := x
  unfold Lined at h
  simp only [ne_eq, Prod.mk.injEq] at *
  have hs : ∃ d1 d2 : Int, ∃ k : Nat, 0 < k ∧ ((d1 = 1 ∧ d2 = 0) ∨ (d1 = -1 ∧ d2 = 0) ∨ (d1 = 0 ∧ d2 = 1) ∨ (d1 = 0 ∧ d2 = -1) ∨
      (d1 = 1 ∧ d2 = 1) ∨ (d1 = 1 ∧ d2 = -1) ∨ (d1 = -1 ∧ d2 = 1) ∨ (d1 = -1 ∧ d2 = -1)) ∧ t1 = q1 + k * d1 ∧ t2 = q2 + k * d2 := by
    rcases h with h | h | h | h
    · rcases Int.lt_trichotomy q2 t2 with g | g | g
      · exact ⟨0, 1, (t2 - q2).toNat, by omega, by omega, by omega, by omega⟩
      · exact absurd ⟨h, g⟩ hne
      · exact ⟨0, -1, (q2 - t2).toNat, by omega, by omega, by omega, by omega⟩
    · rcases Int.lt_trichotomy q1 t1 with g | g | g
      · exact ⟨1, 0, (t1 - q1).toNat, by omega, by omega, by omega, by omega⟩
      · exact absurd ⟨g, h⟩ hne
      · exact ⟨-1, 0, (q1 - t1).toNat, by omega, by omega, by omega, by omega⟩
    · rcases Int.lt_trichotomy q1 t1 with g | g | g
      · exact ⟨1, 1, (t1 - q1).toNat, by omega, by omega, by omega, by omega⟩
      · exact absurd ⟨g, by omega⟩ hne
      · exact ⟨-1, -1, (q1 - t1).toNat, by omega, by omega, by omega, by omega⟩
    · rcases Int.lt_trichotomy q1 t1 with g | g | g
      · exact ⟨1, -1, (t1 - q1).toNat, by omega, by omega, by omega, by omega⟩
      · exact absurd ⟨g, by omega⟩ hne
      · exact ⟨-1, 1, (q1 - t1).toNat, by omega, by omega, by omega, by omega⟩
  obtain ⟨d1, d2, k, k0, hd, e1, e2⟩ := hs
  refine ⟨(d1, d2), by unfold Dir; simp only; omega, k, k0, e1, e2, ?_⟩
  intro j j0 jk c
  simp only at c
  clear h hne
  rcases hd with h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;> omega

/-- a queen that is not giving check is not next to Black's king -/
theorem not_near_of_quiet {x q t : Sq} (hne : q ≠ t) (h : ¬Sees x q t) : ¬Near q t := by
  intro hn
  apply h
  obtain ⟨q1, q2⟩ := q
  obtain ⟨t1, t2⟩ := t
  unfold Near at hn; simp only [ne_eq, Prod.mk.injEq] at *
  refine ⟨(t1 - q1, t2 - q2), by unfold Dir; simp only; omega, 1, by omega, by simp only; omega, by simp only; omega, ?_⟩
  intro j a b; omega

end QMate
