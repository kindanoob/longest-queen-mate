import Black.Induct
/-! Start positions: what has to be looked up in the table. -/
namespace QBlack
open QMate

/-- the bit of the table for a position given relative to Black's king; a, b, c, d = distances to the left, right, upper, lower wall -/
def lookB (S : Tab) (T wx wy x y a b c d : Int) : Bool :=
  decide (0 ≤ a - hh T ∧ 0 ≤ b - hh T ∧ 0 ≤ c - hh T ∧ 0 ≤ d - hh T) &&
    (get S (row T) (cls wx wy) (qcls x y)).testBit (cix (a - hh T) (b - hh T) (c - hh T) (d - hh T))

/-- a legal start that the table calls safe with k White moves left -/
def startB (S : Tab) (m n k : Nat) (W Q B : Sq) : Bool :=
  decide ((0 ≤ W.1 ∧ W.1 < m ∧ 0 ≤ W.2 ∧ W.2 < n) ∧ (0 ≤ Q.1 ∧ Q.1 < m ∧ 0 ≤ Q.2 ∧ Q.2 < n) ∧ (0 ≤ B.1 ∧ B.1 < m ∧ 0 ≤ B.2 ∧ B.2 < n) ∧
    ¬ (W.1 = Q.1 ∧ W.2 = Q.2) ∧ 2 ≤ nrm (W.1 - B.1) (W.2 - B.2)) &&
  (!onl (Q.1 - B.1) (Q.2 - B.2) 0 0 &&
    lookB S (k - nrm (W.1 - B.1) (W.2 - B.2)) (W.1 - B.1) (W.2 - B.2) (Q.1 - B.1) (Q.2 - B.2) B.1 (m - 1 - B.1) (n - 1 - B.2) B.2)

theorem startB_ok {S : Tab} {m n k : Nat} {W Q B : Sq} (h : startB S m n k W Q B = true) : Legal m n W Q B ∧ Safe S m n k W Q B := by
  unfold startB at h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp h2
  obtain ⟨hW, hQ, hB, hne, hf⟩ := of_decide_eq_true h1
  have ho : ¬ onl (Q.1 - B.1) (Q.2 - B.2) 0 0 = true := by
    intro c; rw [c] at h2; exact absurd h2 (by decide)
  rw [onl_true] at ho
  unfold lookB at h3
  obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp h3
  have h3 := of_decide_eq_true h3
  refine ⟨⟨hW, hQ, hB, ?_, ?_, ?_, ?_⟩, ⟨hB, hQ, hf, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2, h4⟩⟩
  · intro e; exact hne ⟨by rw [e], by rw [e]⟩
  · intro e; rw [e] at ho; omega
  · rw [near_iff]; omega
  · intro hs; have := sees_onl hs; omega

/-- such a start needs more than k moves -/
theorem start_lost {S : Tab} (hS : checkAll S = true) {m n k : Nat} {W Q B : Sq} (h : startB S m n k W Q B = true) :
    Legal m n W Q B ∧ ¬ Win m n k W Q B :=
  ⟨(startB_ok h).1, not_win hS k W Q B (startB_ok h).2⟩

/-! ### classes of far positions -/

theorem cls_down {x D : Int} (h : max x (-x) + 4 ≤ D) : cls x (-D) = (176 + sg x + 9 * (D % 2)).toNat := by
  have e1 : nrm x (-D) = D := by unfold nrm; omega
  have e2 : max (-D) (- -D) = D := by omega
  have e3 : sg (-D) = -1 := by unfold sg; rw [ite_eq_left (by omega)]
  unfold cls
  rw [e1, e2, e3, ite_eq_right (by omega)]
  simp only
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1; omega

theorem qcls_file {x y : Int} (h : 13 ≤ y ∨ y ≤ -13) (hx : -6 ≤ x ∧ x ≤ 6) : qcls x y = (631 + x).toNat := by
  unfold qcls
  rw [ite_eq_right (by unfold nrm; omega), ite_eq_left hx]

theorem cod_top {a : Int} (h : 7 ≤ a) : cod a = 7 := by unfold cod; omega

/-- two more ranks between the kings and two more moves change nothing, once the kings are far apart -/
theorem shift_n {S : Tab} {m n k : Nat} {W Q B : Sq} (h : startB S m n k W Q B = true) (hW : W.2 = 0) (hq : -6 ≤ Q.1 - B.1 ∧ Q.1 - B.1 ≤ 6)
    (hf : Q.2 + 13 ≤ B.2) (hw : max (W.1 - B.1) (-(W.1 - B.1)) + 4 ≤ B.2) (hT : 7 + hh (k - B.2) ≤ B.2) :
    startB S m (n + 2) (k + 2) W Q (B.1, B.2 + 2) = true := by
  obtain ⟨w1, w2⟩ := W
  obtain ⟨q1, q2⟩ := Q
  obtain ⟨b1, b2⟩ := B
  simp only at *
  subst hW
  have e1 : nrm (w1 - b1) (0 - b2) = b2 := by unfold nrm; omega
  have e2 : nrm (w1 - b1) (0 - (b2 + 2)) = b2 + 2 := by unfold nrm; omega
  have c1 : cls (w1 - b1) (0 - b2) = cls (w1 - b1) (0 - (b2 + 2)) := by
    have a1 : (0 : Int) - b2 = -b2 := by omega
    have a2 : (0 : Int) - (b2 + 2) = -(b2 + 2) := by omega
    rw [a1, a2, cls_down hw, cls_down (by omega)]; congr 2; omega
  have c2 : qcls (q1 - b1) (q2 - b2) = qcls (q1 - b1) (q2 - (b2 + 2)) := by
    rw [qcls_file (by omega) hq, qcls_file (by omega) hq]
  have c3 : (((k + 2 : Nat) : Int) - (b2 + 2)) = k - b2 := by omega
  have c4 : (((n + 2 : Nat) : Int) - 1 - (b2 + 2)) = n - 1 - b2 := by omega
  unfold startB lookB at *
  simp only at *
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp h2
  obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp h3
  have h1 := of_decide_eq_true h1
  have h3 := of_decide_eq_true h3
  rw [e1] at h1 h3 h4
  rw [e2, c3, c4, ← c1, ← c2]
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega), Bool.and_eq_true_iff.mpr ⟨?_, Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega), ?_⟩⟩⟩
  · have ho : onl (q1 - b1) (q2 - b2) 0 0 = false := by
      cases c : onl (q1 - b1) (q2 - b2) 0 0 with
      | true => rw [c] at h2; exact absurd h2 (by decide)
      | false => rfl
    have ho := onl_false.mp ho
    have : onl (q1 - b1) (q2 - (b2 + 2)) 0 0 = false := onl_false.mpr (by omega)
    rw [this]; rfl
  · unfold cix at *
    rw [cod_top (a := b2 + 2 - hh (k - b2)) (by omega)]
    rw [cod_top (a := b2 - hh (k - b2)) (by omega)] at h4
    exact h4

end QBlack
