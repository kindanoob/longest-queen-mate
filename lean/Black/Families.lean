import Black.Small
/-! Start positions for m >= 21: five patterns, ten bits of the table. -/
namespace QBlack
open QMate

/-- (row, king class, queen class, code) -/
def FACTS : List (Nat × Nat × Nat × Nat) := [
  -- A: m = 2s, W (s-1,0), Q (s-7,0), B (s-1,D), D odd
  (10, 185, 625, 3 + 8 * 4 + 64 * 2 + 512 * 5), (10, 185, 625, 3 + 8 * 4 + 64 * 2 + 512 * 6), (10, 185, 625, 3 + 8 * 4 + 64 * 2 + 512 * 7),
  (11, 185, 625, 4 + 8 * 5 + 64 * 2 + 512 * 7),
  -- B: m = 2s+1, n >= m+2, W (s,0), Q (s-6,0), B (s,n+1-s)
  (10, 176, 625, 4 + 8 * 4 + 64 * 2 + 512 * 7), (10, 185, 625, 4 + 8 * 4 + 64 * 2 + 512 * 7),
  -- C: m = n = 2s+1, s even, W (0,0), Q (s+2,s-10), B (s+1,s)
  (10, 116, 327, 4 + 8 * 2 + 64 * 3 + 512 * 3),
  -- D: m = n = 2s+1, s odd, W (0,0), Q (s-1,s-9), B (s,s)
  (11, 115, 278, 3 + 8 * 3 + 64 * 3 + 512 * 3),
  -- E: m = 2s+1, n = m+1, W (0,0), Q (s-2,s-5), B (s,s+1) for even s, (s,s+2) for odd s
  (11, 114, 256, 3 + 8 * 3 + 64 * 3 + 512 * 4), (10, 113, 255, 3 + 8 * 3 + 64 * 2 + 512 * 5)]

def factsOK (S : Tab) : Bool := FACTS.all fun f => (get S f.1 f.2.1 f.2.2.1).testBit f.2.2.2

theorem fact {S : Tab} (h : factsOK S = true) {r c q i : Nat} (hf : (r, c, q, i) ∈ FACTS) : (get S r c q).testBit i = true :=
  List.all_eq_true.mp h (r, c, q, i) hf

/-- a start is safe if the table has the right bit -/
theorem startB_intro {S : Tab} {m n k : Nat} {w1 w2 q1 q2 b1 b2 T : Int} {r c q a b cc d : Nat}
    (hs : (get S r c q).testBit (a + 8 * b + 64 * cc + 512 * d) = true)
    (h0 : (0 ≤ w1 ∧ w1 < m ∧ 0 ≤ w2 ∧ w2 < n) ∧ (0 ≤ q1 ∧ q1 < m ∧ 0 ≤ q2 ∧ q2 < n) ∧ (0 ≤ b1 ∧ b1 < m ∧ 0 ≤ b2 ∧ b2 < n) ∧ ¬ (w1 = q1 ∧ w2 = q2))
    (h1 : 2 ≤ nrm (w1 - b1) (w2 - b2)) (hT : (k : Int) - nrm (w1 - b1) (w2 - b2) = T)
    (ho : ¬ (q1 - b1 = 0 ∨ q2 - b2 = 0 ∨ q1 - b1 = q2 - b2 ∨ q1 - b1 = -(q2 - b2)))
    (hr : row T = r) (hc : cls (w1 - b1) (w2 - b2) = c) (hq : qcls (q1 - b1) (q2 - b2) = q)
    (hp : 0 ≤ b1 - hh T ∧ 0 ≤ m - 1 - b1 - hh T ∧ 0 ≤ n - 1 - b2 - hh T ∧ 0 ≤ b2 - hh T)
    (ha : cod (b1 - hh T) = a) (hb : cod (m - 1 - b1 - hh T) = b) (hcc : cod (n - 1 - b2 - hh T) = cc) (hd : cod (b2 - hh T) = d) :
    startB S m n k (w1, w2) (q1, q2) (b1, b2) = true := by
  unfold startB lookB
  simp only
  rw [hT, hr, hc, hq]
  have ho' : onl (q1 - b1) (q2 - b2) 0 0 = false := onl_false.mpr (by omega)
  rw [ho']
  unfold cix
  rw [ha, hb, hcc, hd, hs]
  rw [decide_eq_true hp, decide_eq_true ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, h1⟩]
  rfl

theorem cls_corner {a b : Int} (ha : 4 ≤ a) (hb : 4 ≤ b) (h : a - b ≤ 3 ∧ b - a ≤ 3) : cls (-a) (-b) = (52 + (a - b) + 63 * (max a b % 2)).toNat := by
  have e1 : nrm (-a) (-b) = max a b := by unfold nrm; omega
  have e2 : max (-a) (- -a) = a := by omega
  have e3 : max (-b) (- -b) = b := by omega
  have e4 : sg (-a) = -1 := by unfold sg; rw [ite_eq_left (by omega)]
  have e5 : sg (-b) = -1 := by unfold sg; rw [ite_eq_left (by omega)]
  unfold cls
  rw [e1, e2, e3, e4, e5, ite_eq_right (by omega)]
  simp only
  rw [ite_eq_left h]
  congr 1; omega

/-- m = 2s -/
theorem fam_A {S : Tab} (h : factsOK S = true) {s n : Nat} (hs : 11 ≤ s) (hn : 2 * s ≤ n) :
    ∃ W Q B : Sq, startB S (2 * s) n (n + s - 4) W Q B = true := by
  by_cases hp : (n + s) % 2 = 0
  · -- D = n + 1 - s
    have e1 : nrm ((s : Int) - 1 - (s - 1)) (0 - (n + 1 - s)) = n + 1 - s := by unfold nrm; omega
    have e2 : cls ((s : Int) - 1 - (s - 1)) (0 - (n + 1 - s)) = 185 := by
      have a1 : (s : Int) - 1 - (s - 1) = 0 := by omega
      have a2 : (0 : Int) - (n + 1 - s) = -(n + 1 - s) := by omega
      rw [a1, a2, cls_down (by omega)]; unfold sg; omega
    have e3 : qcls ((s : Int) - 7 - (s - 1)) (0 - (n + 1 - s)) = 625 := by rw [qcls_file (by omega) (by omega)]; omega
    have go : ∀ d : Nat, (10, 185, 625, 3 + 8 * 4 + 64 * 2 + 512 * d) ∈ FACTS → cod (n + 1 - s - hh (2 * s - 5)) = d → 0 ≤ (n : Int) + 1 - s - hh (2 * s - 5) →
        startB S (2 * s) n (n + s - 4) ((s : Int) - 1, 0) ((s : Int) - 7, 0) ((s : Int) - 1, (n : Int) + 1 - s) = true := by
      intro d hd h1 h2
      refine startB_intro (T := 2 * s - 5) (fact h hd) (by omega) (by rw [e1]; omega) (by rw [e1]; omega) (by omega) ?_ e2 e3 ?_ ?_ ?_ ?_ h1
      · rw [row_gt (by omega)]; omega
      · unfold hh; omega
      · unfold cod hh; omega
      · unfold cod hh; omega
      · unfold cod hh; omega
    have c : n = 2 * s ∨ n = 2 * s + 1 ∨ 2 * s + 2 ≤ n := by omega
    rcases c with c | c | c
    · exact ⟨_, _, _, go 5 (by unfold FACTS; simp) (by unfold cod hh; omega) (by unfold hh; omega)⟩
    · exact ⟨_, _, _, go 6 (by unfold FACTS; simp) (by unfold cod hh; omega) (by unfold hh; omega)⟩
    · exact ⟨_, _, _, go 7 (by unfold FACTS; simp) (by unfold cod hh; omega) (by unfold hh; omega)⟩
  · -- D = n + 2 - s
    have e1 : nrm ((s : Int) - 1 - (s - 1)) (0 - (n + 2 - s)) = n + 2 - s := by unfold nrm; omega
    have e2 : cls ((s : Int) - 1 - (s - 1)) (0 - (n + 2 - s)) = 185 := by
      have a1 : (s : Int) - 1 - (s - 1) = 0 := by omega
      have a2 : (0 : Int) - (n + 2 - s) = -(n + 2 - s) := by omega
      rw [a1, a2, cls_down (by omega)]; unfold sg; omega
    have e3 : qcls ((s : Int) - 7 - (s - 1)) (0 - (n + 2 - s)) = 625 := by rw [qcls_file (by omega) (by omega)]; omega
    have hf : (11, 185, 625, 4 + 8 * 5 + 64 * 2 + 512 * 7) ∈ FACTS := by unfold FACTS; simp
    refine ⟨((s : Int) - 1, 0), ((s : Int) - 7, 0), ((s : Int) - 1, (n : Int) + 2 - s), ?_⟩
    refine startB_intro (T := 2 * s - 6) (fact h hf) (by omega) (by rw [e1]; omega) (by rw [e1]; omega) (by omega) ?_ e2 e3 ?_ ?_ ?_ ?_ ?_
    · rw [row_gt (by omega)]; omega
    · unfold hh; omega
    · unfold cod hh; omega
    · unfold cod hh; omega
    · unfold cod hh; omega
    · unfold cod hh; omega

/-- m = 2s+1, n >= m+2 -/
theorem fam_B {S : Tab} (h : factsOK S = true) {s n : Nat} (hs : 10 ≤ s) (hn : 2 * s + 3 ≤ n) :
    ∃ W Q B : Sq, startB S (2 * s + 1) n (n + s - 4) W Q B = true := by
  have e1 : nrm ((s : Int) - s) (0 - (n + 1 - s)) = n + 1 - s := by unfold nrm; omega
  have a1 : (s : Int) - s = 0 := by omega
  have a2 : (0 : Int) - (n + 1 - s) = -(n + 1 - s) := by omega
  have e3 : qcls ((s : Int) - 6 - s) (0 - (n + 1 - s)) = 625 := by rw [qcls_file (by omega) (by omega)]; omega
  have go : ∀ c : Nat, (10, c, 625, 4 + 8 * 4 + 64 * 2 + 512 * 7) ∈ FACTS → cls ((s : Int) - s) (0 - (n + 1 - s)) = c →
      startB S (2 * s + 1) n (n + s - 4) ((s : Int), 0) ((s : Int) - 6, 0) ((s : Int), (n : Int) + 1 - s) = true := by
    intro c hd h1
    refine startB_intro (T := 2 * s - 5) (fact h hd) (by omega) (by rw [e1]; omega) (by rw [e1]; omega) (by omega) ?_ h1 e3 ?_ ?_ ?_ ?_ ?_
    · rw [row_gt (by omega)]; omega
    · unfold hh; omega
    · unfold cod hh; omega
    · unfold cod hh; omega
    · unfold cod hh; omega
    · unfold cod hh; omega
  by_cases hp : (n + 1 + s) % 2 = 0
  · exact ⟨_, _, _, go 176 (by unfold FACTS; simp) (by rw [a1, a2, cls_down (by omega)]; unfold sg; omega)⟩
  · exact ⟨_, _, _, go 185 (by unfold FACTS; simp) (by rw [a1, a2, cls_down (by omega)]; unfold sg; omega)⟩

theorem qcls_exact {x y : Int} (h : -12 ≤ x ∧ x ≤ 12 ∧ -12 ≤ y ∧ y ≤ 12) : qcls x y = ((x + 12) * 25 + (y + 12)).toNat := by
  unfold qcls; rw [ite_eq_left (nrm_le.mpr h)]

/-- m = n = 2s+1, s even -/
theorem fam_C {S : Tab} (h : factsOK S = true) {s : Nat} (hs : 10 ≤ s) (hp : s % 2 = 0) :
    ∃ W Q B : Sq, startB S (2 * s + 1) (2 * s + 1) (3 * s - 2) W Q B = true := by
  have e1 : nrm (0 - ((s : Int) + 1)) (0 - s) = s + 1 := by unfold nrm; omega
  have a1 : (0 : Int) - (s + 1) = -(s + 1) := by omega
  have a2 : (0 : Int) - s = -s := by omega
  have hf : (10, 116, 327, 4 + 8 * 2 + 64 * 3 + 512 * 3) ∈ FACTS := by unfold FACTS; simp
  refine ⟨(0, 0), ((s : Int) + 2, (s : Int) - 10), ((s : Int) + 1, (s : Int)), ?_⟩
  refine startB_intro (T := 2 * s - 3) (fact h hf) (by omega) (by rw [e1]; omega) (by rw [e1]; omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [row_gt (by omega)]; omega
  · rw [a1, a2, cls_corner (by omega) (by omega) (by omega)]; omega
  · rw [qcls_exact (by omega)]; omega
  · unfold hh; omega
  · unfold cod hh; omega
  · unfold cod hh; omega
  · unfold cod hh; omega
  · unfold cod hh; omega

/-- m = n = 2s+1, s odd -/
theorem fam_D {S : Tab} (h : factsOK S = true) {s : Nat} (hs : 10 ≤ s) (hp : s % 2 = 1) :
    ∃ W Q B : Sq, startB S (2 * s + 1) (2 * s + 1) (3 * s - 2) W Q B = true := by
  have e1 : nrm (0 - (s : Int)) (0 - s) = s := by unfold nrm; omega
  have a2 : (0 : Int) - s = -s := by omega
  have hf : (11, 115, 278, 3 + 8 * 3 + 64 * 3 + 512 * 3) ∈ FACTS := by unfold FACTS; simp
  refine ⟨(0, 0), ((s : Int) - 1, (s : Int) - 9), ((s : Int), (s : Int)), ?_⟩
  refine startB_intro (T := 2 * s - 2) (fact h hf) (by omega) (by rw [e1]; omega) (by rw [e1]; omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [row_gt (by omega)]; omega
  · rw [a2, cls_corner (by omega) (by omega) (by omega)]; omega
  · rw [qcls_exact (by omega)]; omega
  · unfold hh; omega
  · unfold cod hh; omega
  · unfold cod hh; omega
  · unfold cod hh; omega
  · unfold cod hh; omega

/-- m = 2s+1, n = m+1 -/
theorem fam_E {S : Tab} (h : factsOK S = true) {s : Nat} (hs : 10 ≤ s) :
    ∃ W Q B : Sq, startB S (2 * s + 1) (2 * s + 2) (3 * s - 1) W Q B = true := by
  by_cases hp : s % 2 = 0
  · have e1 : nrm (0 - (s : Int)) (0 - (s + 1)) = s + 1 := by unfold nrm; omega
    have a1 : (0 : Int) - s = -s := by omega
    have a2 : (0 : Int) - (s + 1) = -(s + 1) := by omega
    have hf : (11, 114, 256, 3 + 8 * 3 + 64 * 3 + 512 * 4) ∈ FACTS := by unfold FACTS; simp
    refine ⟨(0, 0), ((s : Int) - 2, (s : Int) - 5), ((s : Int), (s : Int) + 1), ?_⟩
    refine startB_intro (T := 2 * s - 2) (fact h hf) (by omega) (by rw [e1]; omega) (by rw [e1]; omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [row_gt (by omega)]; omega
    · rw [a1, a2, cls_corner (by omega) (by omega) (by omega)]; omega
    · rw [qcls_exact (by omega)]; omega
    · unfold hh; omega
    · unfold cod hh; omega
    · unfold cod hh; omega
    · unfold cod hh; omega
    · unfold cod hh; omega
  · have e1 : nrm (0 - (s : Int)) (0 - (s + 2)) = s + 2 := by unfold nrm; omega
    have a1 : (0 : Int) - s = -s := by omega
    have a2 : (0 : Int) - (s + 2) = -(s + 2) := by omega
    have hf : (10, 113, 255, 3 + 8 * 3 + 64 * 2 + 512 * 5) ∈ FACTS := by unfold FACTS; simp
    refine ⟨(0, 0), ((s : Int) - 2, (s : Int) - 5), ((s : Int), (s : Int) + 2), ?_⟩
    refine startB_intro (T := 2 * s - 3) (fact h hf) (by omega) (by rw [e1]; omega) (by rw [e1]; omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [row_gt (by omega)]; omega
    · rw [a1, a2, cls_corner (by omega) (by omega) (by omega)]; omega
    · rw [qcls_exact (by omega)]; omega
    · unfold hh; omega
    · unfold cod hh; omega
    · unfold cod hh; omega
    · unfold cod hh; omega
    · unfold cod hh; omega

/-- a start on every board except 8 x 8 -/
theorem start_all {S : Tab} (hf : factsOK S = true) (hs : smallOK S = true) {m n : Nat} (hm : 8 ≤ m) (hn : m ≤ n) (h8 : ¬ (m = 8 ∧ n = 8)) :
    ∃ W Q B : Sq, startB S m n (F m n - 1) W Q B = true := by
  by_cases c : m ≤ 20
  · by_cases c2 : n ≤ 36
    · obtain ⟨w, q1, q2, b1, b2, h, -⟩ := small_start hs hm c hn c2 h8
      exact ⟨_, _, _, h⟩
    · obtain ⟨w, q1, q2, b1, b2, h, -⟩ := long_start hs hm c ((n - 35) / 2) (n := n) (by omega)
      exact ⟨_, _, _, h⟩
  · by_cases p : m % 2 = 0
    · obtain ⟨W, Q, B, h⟩ := fam_A hf (s := m / 2) (n := n) (by omega) (by omega)
      have e1 : 2 * (m / 2) = m := by omega
      have e2 : F m n - 1 = n + m / 2 - 4 := by unfold F; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      rw [e1] at h; rw [e2]; exact ⟨W, Q, B, h⟩
    · have e1 : 2 * (m / 2) + 1 = m := by omega
      by_cases c3 : m + 2 ≤ n
      · obtain ⟨W, Q, B, h⟩ := fam_B hf (s := m / 2) (n := n) (by omega) (by omega)
        have e2 : F m n - 1 = n + m / 2 - 4 := by unfold F; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
        rw [e1] at h; rw [e2]; exact ⟨W, Q, B, h⟩
      · by_cases c4 : n = m
        · subst c4
          have e2 : F n n - 1 = 3 * (n / 2) - 2 := by unfold F; rw [ite_eq_left (by omega), ite_eq_right (by omega)]; omega
          by_cases p2 : (n / 2) % 2 = 0
          · obtain ⟨W, Q, B, h⟩ := fam_C hf (s := n / 2) (by omega) p2
            rw [e1] at h; rw [e2]; exact ⟨W, Q, B, h⟩
          · obtain ⟨W, Q, B, h⟩ := fam_D hf (s := n / 2) (by omega) (by omega)
            rw [e1] at h; rw [e2]; exact ⟨W, Q, B, h⟩
        · obtain ⟨W, Q, B, h⟩ := fam_E hf (s := m / 2) (by omega)
          have e2 : F m n - 1 = 3 * (m / 2) - 1 := by unfold F; rw [ite_eq_left (by omega), ite_eq_right (by omega)]; omega
          have e3 : 2 * (m / 2) + 2 = n := by omega
          rw [e1, e3] at h; rw [e2]; exact ⟨W, Q, B, h⟩

end QBlack
