import Black.Answer
/-! The 8 x 8 board, computed directly: a position from which White needs ten moves. -/
namespace QBlack
open QMate

def sqN (s : Nat) : Sq := ((s / 8 : Nat), (s % 8 : Nat))
def numS (p : Sq) : Nat := (p.1 * 8 + p.2).toNat

/-- the queen on q sees the square t, x is not between -/
def seesB (x q t : Sq) : Bool :=
  (List.range 8).any fun i => (List.range 8).any fun k =>
    decide (0 < k ∧ t.1 = q.1 + k * DX i ∧ t.2 = q.2 + k * DY i) &&
      (List.range k).all fun j => decide (¬ (0 < j ∧ x.1 = q.1 + j * DX i ∧ x.2 = q.2 + j * DY i))

/-- the same as a table of 64 x 64 x 64 entries -/
def SEES : Array Bool := Array.ofFn (n := 262144) fun j => seesB (sqN (j.1 / 4096)) (sqN (j.1 / 64 % 64)) (sqN (j.1 % 64))
def seesT (x q t : Sq) : Bool := SEES.getD (numS x * 4096 + numS q * 64 + numS t) false

def on8 (p : Sq) : Bool := decide (0 ≤ p.1 ∧ p.1 < 8 ∧ 0 ≤ p.2 ∧ p.2 < 8)
def nearB (a b : Sq) : Bool := decide (a.1 - b.1 ≤ 1 ∧ b.1 - a.1 ≤ 1 ∧ a.2 - b.2 ≤ 1 ∧ b.2 - a.2 ≤ 1)

/-- Black's king may step to b -/
def stepB (w q b : Sq) : Bool := on8 b && !nearB w b && !seesT w q b
def nb (b : Sq) (i : Nat) : Sq := (b.1 + DX i, b.2 + DY i)

/-- Black, to move, takes the queen, steps to a position of P, or is stalemated -/
def ansB (P : Sq → Sq → Sq → Bool) (w q b : Sq) : Bool :=
  ((List.range 8).any fun i => stepB w q (nb b i) && (decide (nb b i = q) || P w q (nb b i))) ||
    (!seesT w q b && (List.range 8).all fun i => !stepB w q (nb b i))

/-- after every White move Black has such an answer -/
def allB (P : Sq → Sq → Sq → Bool) (w q b : Sq) : Bool :=
  ((List.range 8).all fun i => !(on8 (nb w i) && !decide (nb w i = q) && !nearB (nb w i) b) || ansB P (nb w i) q b) &&
  ((List.range 64).all fun t => decide (sqN t = w) || decide (sqN t = b) || !seesT w q (sqN t) || !seesT b q (sqN t) || ansB P w (sqN t) b)

/-- positions from which White cannot mate within k moves (kings apart, queen beside Black's lines) -/
def lost8 : Nat → Array Bool
  | 0 => Array.ofFn (n := 262144) fun _ => true
  | k+1 =>
    let A := lost8 k
    Array.ofFn (n := 262144) fun j => allB (fun w q b => A.getD (numS w * 4096 + numS q * 64 + numS b) false)
      (sqN (j.1 / 4096)) (sqN (j.1 / 64 % 64)) (sqN (j.1 % 64))

theorem numS_lt {p : Sq} (h : OnBoard 8 8 p) : numS p < 64 := by unfold OnBoard at h; unfold numS; omega
theorem sqN_numS {p : Sq} (h : OnBoard 8 8 p) : sqN (numS p) = p := by
  unfold OnBoard at h; unfold numS sqN; apply Prod.ext <;> simp only <;> omega

theorem look3 (f : Sq → Sq → Sq → Bool) {x q t : Sq} (hx : OnBoard 8 8 x) (hq : OnBoard 8 8 q) (ht : OnBoard 8 8 t) :
    (Array.ofFn (n := 262144) fun j => f (sqN (j.1 / 4096)) (sqN (j.1 / 64 % 64)) (sqN (j.1 % 64))).getD (numS x * 4096 + numS q * 64 + numS t) false = f x q t := by
  have h1 := numS_lt hx
  have h2 := numS_lt hq
  have h3 := numS_lt ht
  rw [ofFn_get (n := 262144) (fun j => f (sqN (j / 4096)) (sqN (j / 64 % 64)) (sqN (j % 64))) false (by omega)]
  have e1 : (numS x * 4096 + numS q * 64 + numS t) / 4096 = numS x := by omega
  have e2 : (numS x * 4096 + numS q * 64 + numS t) / 64 % 64 = numS q := by omega
  have e3 : (numS x * 4096 + numS q * 64 + numS t) % 64 = numS t := by omega
  simp only [e1, e2, e3, sqN_numS hx, sqN_numS hq, sqN_numS ht]

theorem seesB_sound {x q t : Sq} (h : seesB x q t = true) : Sees x q t := by
  unfold seesB at h
  obtain ⟨i, hi, h⟩ := List.any_eq_true.mp h
  obtain ⟨k, hk, h⟩ := List.any_eq_true.mp h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have h1 := of_decide_eq_true h1
  refine ⟨(DX i, DY i), D_bd i, k, h1.1, h1.2.1, h1.2.2, ?_⟩
  intro j j1 j2 hj
  have h3 := of_decide_eq_true (List.all_eq_true.mp h2 j (List.mem_range.mpr j2))
  exact h3 ⟨j1, hj⟩

theorem seesB_complete {x q t : Sq} (hq : OnBoard 8 8 q) (ht : OnBoard 8 8 t) (h : Sees x q t) : seesB x q t = true := by
  obtain ⟨d, hd, k, hk, h1, h2, h3⟩ := h
  unfold Dir at hd
  obtain ⟨i, hi, d1, d2⟩ := exists_dir (a := d.1) (b := d.2) (by omega) (by omega)
  unfold OnBoard at hq ht
  have hk8 : k < 8 := by
    rcases mul_dir (k := k) (d := d.1) (by omega) with g | g | g <;> rcases mul_dir (k := k) (d := d.2) (by omega) with g' | g' | g' <;> omega
  unfold seesB
  refine List.any_eq_true.mpr ⟨i, List.mem_range.mpr (by omega), List.any_eq_true.mpr ⟨k, List.mem_range.mpr hk8, ?_⟩⟩
  rw [d1, d2]
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hk, h1, h2⟩, List.all_eq_true.mpr ?_⟩
  intro j hj
  exact decide_eq_true (fun c => h3 j c.1 (List.mem_range.mp hj) c.2)

theorem seesT_iff {x q t : Sq} (hx : OnBoard 8 8 x) (hq : OnBoard 8 8 q) (ht : OnBoard 8 8 t) : seesT x q t = true ↔ Sees x q t := by
  unfold seesT SEES
  rw [look3 seesB hx hq ht]
  exact ⟨seesB_sound, seesB_complete hq ht⟩

theorem on8_iff {p : Sq} : on8 p = true ↔ OnBoard 8 8 p := by unfold on8 OnBoard; exact decide_eq_true_iff
theorem nearB_iff {a b : Sq} : nearB a b = true ↔ Near a b := by unfold nearB Near; exact decide_eq_true_iff

theorem nb_near (b : Sq) (i : Nat) : Near (nb b i) b ∧ nb b i ≠ b := by
  have := D_bd i
  refine ⟨by unfold Near nb; simp only; omega, ?_⟩
  intro e; have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e; unfold nb at e1 e2; simp only at e1 e2; omega

theorem nb_of {b b' : Sq} (h : Near b' b) (hne : b' ≠ b) : ∃ i, i < 8 ∧ b' = nb b i := by
  unfold Near at h
  obtain ⟨i, hi, d1, d2⟩ := exists_dir (a := b'.1 - b.1) (b := b'.2 - b.2) (by omega) (by rintro ⟨g1, g2⟩; apply hne; apply Prod.ext <;> omega)
  exact ⟨i, by omega, by unfold nb; apply Prod.ext <;> simp only <;> omega⟩

theorem stepB_iff {w q b : Sq} {i : Nat} (hw : OnBoard 8 8 w) (hq : OnBoard 8 8 q) : stepB w q (nb b i) = true ↔ BMove 8 8 w q b (nb b i) := by
  unfold stepB BMove
  constructor
  · intro h
    obtain ⟨h, h3⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    have h1 := on8_iff.mp h1
    refine ⟨h1, (nb_near b i).1, (nb_near b i).2, ?_, ?_⟩
    · intro c; rw [nearB_iff.mpr c] at h2; exact absurd h2 (by decide)
    · intro c; rw [(seesT_iff hw hq h1).mpr c] at h3; exact absurd h3 (by decide)
  · rintro ⟨h1, -, -, h4, h5⟩
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨on8_iff.mpr h1, ?_⟩, ?_⟩
    · cases c : nearB w (nb b i) with
      | true => exact absurd (nearB_iff.mp c) h4
      | false => rfl
    · cases c : seesT w q (nb b i) with
      | true => exact absurd ((seesT_iff hw hq h1).mp c) h5
      | false => rfl

theorem ansB_spec {P : Sq → Sq → Sq → Bool} {w q b : Sq} (hw : OnBoard 8 8 w) (hq : OnBoard 8 8 q) (hb : OnBoard 8 8 b) (h : ansB P w q b = true) :
    (∃ b', BMove 8 8 w q b b' ∧ (b' = q ∨ P w q b' = true)) ∨ (¬ Sees w q b ∧ ¬ ∃ b', BMove 8 8 w q b b') := by
  unfold ansB at h
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · obtain ⟨i, -, h⟩ := List.any_eq_true.mp h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    refine Or.inl ⟨nb b i, (stepB_iff hw hq).mp h1, ?_⟩
    rcases Bool.or_eq_true _ _ ▸ h2 with h2 | h2
    · exact Or.inl (of_decide_eq_true h2)
    · exact Or.inr h2
  · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    refine Or.inr ⟨?_, ?_⟩
    · intro c; rw [(seesT_iff hw hq hb).mpr c] at h1; exact absurd h1 (by decide)
    · rintro ⟨b', hm⟩
      obtain ⟨i, hi, rfl⟩ := nb_of hm.2.1 hm.2.2.1
      have h2 := List.all_eq_true.mp h2 i (List.mem_range.mpr hi)
      rw [(stepB_iff hw hq).mpr hm] at h2; exact absurd h2 (by decide)

theorem lost8_not_win : ∀ (k : Nat) {w q b : Sq}, OnBoard 8 8 w → OnBoard 8 8 q → OnBoard 8 8 b →
    (lost8 k).getD (numS w * 4096 + numS q * 64 + numS b) false = true → ¬ Win 8 8 k w q b
  | 0, _, _, _, _, _, _, _, h => h
  | k+1, w, q, b, hw, hq, hb, hl, ⟨W', Q', mv, live, all⟩ => by
    unfold lost8 at hl
    simp only at hl
    rw [look3 _ hw hq hb] at hl
    unfold allB at hl
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hl
    have key : OnBoard 8 8 W' ∧ OnBoard 8 8 Q' ∧ ansB (fun w q b => (lost8 k).getD (numS w * 4096 + numS q * 64 + numS b) false) W' Q' b = true := by
      rcases mv with ⟨e, m1, m2, m3, m4, m5⟩ | ⟨e, m1, m2, m3, m4, m5⟩
      · subst e
        obtain ⟨i, hi, rfl⟩ := nb_of m2 m3
        refine ⟨m1, hq, ?_⟩
        have h1 := List.all_eq_true.mp h1 i (List.mem_range.mpr hi)
        have c2 : nearB (nb w i) b = false := by
          cases c : nearB (nb w i) b with
          | true => exact absurd (nearB_iff.mp c) m5
          | false => rfl
        rw [on8_iff.mpr m1, c2, decide_eq_false m4] at h1
        simpa using h1
      · subst e
        refine ⟨hw, m1, ?_⟩
        have h2 := List.all_eq_true.mp h2 (numS Q') (List.mem_range.mpr (numS_lt m1))
        rw [sqN_numS m1, decide_eq_false m2, decide_eq_false m3, (seesT_iff hw hq m1).mpr m4, (seesT_iff hb hq m1).mpr m5] at h2
        simpa using h2
    obtain ⟨hW, hQ, h⟩ := key
    rcases ansB_spec hW hQ hb h with ⟨b', hm, e | hp⟩ | ⟨g1, g2⟩
    · exact (all b' hm).1 e
    · exact lost8_not_win k hW hQ hm.1 hp (all b' hm).2
    · rcases live with l | l
      · exact g1 l
      · exact g2 l

/-- the start: W on (0,0), queen on (1,1), Black's king on (5,4) -/
def eightOK (k : Nat) : Bool := (lost8 k).getD (numS (0, 0) * 4096 + numS (1, 1) * 64 + numS (5, 4)) false

theorem eight_start (h : eightOK 9 = true) : Legal 8 8 (0, 0) (1, 1) (5, 4) ∧ ¬ Win 8 8 9 (0, 0) (1, 1) (5, 4) := by
  have hw : OnBoard 8 8 (0, 0) := by unfold OnBoard; decide
  have hq : OnBoard 8 8 (1, 1) := by unfold OnBoard; decide
  have hb : OnBoard 8 8 (5, 4) := by unfold OnBoard; decide
  refine ⟨⟨hw, hq, hb, by decide, by decide, by unfold Near; decide, ?_⟩, lost8_not_win 9 hw hq hb h⟩
  intro hs
  have := sees_onl hs
  simp only at this; omega

end QBlack
