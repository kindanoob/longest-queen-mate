import Black.Answer
/-! The induction: a position in the table is not won for White. -/
namespace QBlack
open QMate

/-- one of Black's steps leads to a position in the table -/
theorem reply_step {S : Tab} (hV : validOK S = true) {m n : Nat} {k : Int} {W Q B : Sq} (hQ : OnBoard m n Q)
    (h : mem (join (replies S (k + 1 - nrm (W.1 - B.1) (W.2 - B.2)) (W.1 - B.1) (W.2 - B.2) (Q.1 - B.1) (Q.2 - B.2)) 7)
      (B.1 - hh (k + 1 - nrm (W.1 - B.1) (W.2 - B.2))) (m - 1 - B.1 - hh (k + 1 - nrm (W.1 - B.1) (W.2 - B.2)))
      (n - 1 - B.2 - hh (k + 1 - nrm (W.1 - B.1) (W.2 - B.2))) (B.2 - hh (k + 1 - nrm (W.1 - B.1) (W.2 - B.2)))) :
    ∃ B', BMove m n W Q B B' ∧ Safe S m n k W Q B' := by
  obtain ⟨i, hi, h⟩ := mem_join h
  have hd := D_bd i
  unfold replies at h
  simp only at h
  split at h
  · exact (mem_zero h).elim
  · rename_i hc
    have hc1 : ¬ nrm (W.1 - B.1 - DX i) (W.2 - B.2 - DY i) < 2 := fun c => hc (Or.inl c)
    have hc2 : ¬ onl (Q.1 - B.1) (Q.2 - B.2) (DX i) (DY i) = true := fun c => hc (Or.inr c)
    have h := pull_mem h
    have e1 : W.1 - B.1 - DX i = W.1 - (B.1 + DX i) := by omega
    have e2 : W.2 - B.2 - DY i = W.2 - (B.2 + DY i) := by omega
    have e3 : Q.1 - B.1 - DX i = Q.1 - (B.1 + DX i) := by omega
    have e4 : Q.2 - B.2 - DY i = Q.2 - (B.2 + DY i) := by omega
    have e5 : k + 1 - nrm (W.1 - B.1) (W.2 - B.2) - 1 + nrm (W.1 - B.1) (W.2 - B.2) - nrm (W.1 - (B.1 + DX i)) (W.2 - (B.2 + DY i)) =
        k - nrm (W.1 - (B.1 + DX i)) (W.2 - (B.2 + DY i)) := by omega
    rw [e1, e2, e3, e4, e5] at h
    rw [e1, e2] at hc1
    generalize hT0 : hh (k + 1 - nrm (W.1 - B.1) (W.2 - B.2)) = t0 at h
    generalize hT : k - nrm (W.1 - (B.1 + DX i)) (W.2 - (B.2 + DY i)) = T at h
    have f1 : B.1 - t0 + (t0 - hh T + DX i) = B.1 + DX i - hh T := by omega
    have f2 : (m : Int) - 1 - B.1 - t0 + (t0 - hh T - DX i) = m - 1 - (B.1 + DX i) - hh T := by omega
    have f3 : (n : Int) - 1 - B.2 - t0 + (t0 - hh T - DY i) = n - 1 - (B.2 + DY i) - hh T := by omega
    have f4 : B.2 - t0 + (t0 - hh T + DY i) = B.2 + DY i - hh T := by omega
    rw [f1, f2, f3, f4] at h
    have hv := tab_valid hV h
    have hB' : OnBoard m n (B.1 + DX i, B.2 + DY i) := by unfold OnBoard; simp only; omega
    refine ⟨(B.1 + DX i, B.2 + DY i), ⟨hB', ?_, ?_, ?_, ?_⟩, ⟨hB', hQ, ?_, ?_⟩⟩
    · unfold Near; simp only; omega
    · intro e; have := congrArg Prod.fst e; have := congrArg Prod.snd e; simp only at *; omega
    · rw [near_iff]; simp only; omega
    · intro hs
      have := sees_onl hs
      simp only at this
      apply hc2; rw [onl_true]; omega
    · simp only; omega
    · simp only; rw [hT]; exact h

/-- Black's answer: he takes the queen, or steps to a position in the table, or is stalemated -/
theorem answer_step {S : Tab} (hV : validOK S = true) {m n : Nat} {k : Int} {W Q B : Sq} (hB : OnBoard m n B) (hQ : OnBoard m n Q)
    (hW : 2 ≤ nrm (W.1 - B.1) (W.2 - B.2))
    (h : mem (gset S (k + 1 - nrm (W.1 - B.1) (W.2 - B.2)) (W.1 - B.1) (W.2 - B.2) (Q.1 - B.1) (Q.2 - B.2))
      (B.1 - hh (k + 1 - nrm (W.1 - B.1) (W.2 - B.2))) (m - 1 - B.1 - hh (k + 1 - nrm (W.1 - B.1) (W.2 - B.2)))
      (n - 1 - B.2 - hh (k + 1 - nrm (W.1 - B.1) (W.2 - B.2))) (B.2 - hh (k + 1 - nrm (W.1 - B.1) (W.2 - B.2)))) :
    (∃ B', BMove m n W Q B B' ∧ (B' = Q ∨ Safe S m n k W Q B')) ∨ (¬ Sees W Q B ∧ ¬ ∃ B', BMove m n W Q B B') := by
  unfold gset at h
  split at h
  · rename_i hc
    obtain ⟨h1, h2⟩ := hc
    have h1' := nrm_le.mp (Int.le_of_eq h1)
    have e1 : W.1 - B.1 - (Q.1 - B.1) = W.1 - Q.1 := by omega
    have e2 : W.2 - B.2 - (Q.2 - B.2) = W.2 - Q.2 := by omega
    rw [e1, e2] at h2
    refine Or.inl ⟨Q, ⟨hQ, ?_, ?_, ?_, ?_⟩, Or.inl rfl⟩
    · rw [near_iff]; omega
    · intro e; subst e; rw [nrm_def] at h1; omega
    · rw [near_iff]; omega
    · intro hs; exact sees_ne hs rfl
  · split at h
    · rename_i hc
      obtain ⟨h1, h2⟩ := hc
      rcases mem_or h with h | h
      · obtain ⟨B', h3, h4⟩ := reply_step hV hQ h
        exact Or.inl ⟨B', h3, Or.inr h4⟩
      · have h := mem_meet h
        refine Or.inr ⟨?_, ?_⟩
        · intro hs
          have := sees_onl hs
          rw [onl_false] at h2; omega
        · rintro ⟨B', b1, b2, b3, b4, b5⟩
          have hne : ¬ (B'.1 - B.1 = 0 ∧ B'.2 - B.2 = 0) := by
            rintro ⟨g1, g2⟩; apply b3; apply Prod.ext <;> omega
          unfold Near at b2
          obtain ⟨i, hi, d1, d2⟩ := exists_dir (a := B'.1 - B.1) (b := B'.2 - B.2) (by omega) hne
          have h := h i hi
          have eB : B' = (B.1 + DX i, B.2 + DY i) := by apply Prod.ext <;> simp only <;> omega
          unfold staleAt at h
          split at h
          · rename_i hc
            rcases hc with hc | hc
            · apply b4; rw [near_iff]
              have e1 : W.1 - B.1 - DX i = W.1 - B'.1 := by omega
              have e2 : W.2 - B.2 - DY i = W.2 - B'.2 := by omega
              rw [e1, e2] at hc; omega
            · apply b5; rw [eB]
              have hd := D_bd i
              exact knight_sees (by omega) hW h1 h2 hc
          · have := offb_mem h
            unfold OnBoard at b1 hB; omega
    · obtain ⟨B', h3, h4⟩ := reply_step hV hQ h
      exact Or.inl ⟨B', h3, Or.inr h4⟩

theorem check_valid {S : Tab} (hS : checkAll S = true) : validOK S = true := by
  unfold checkAll at hS; exact (Bool.and_eq_true_iff.mp hS).2

/-- the finite check covers every pair (T0, w) that can occur -/
theorem check_cell {S : Tab} (hS : checkAll S = true) {T0 wx wy : Int} (hw : 2 ≤ nrm wx wy) (hT : 1 ≤ T0 + nrm wx wy) :
    cellOK S (norT T0) (nor wx wy).1 (nor wx wy).2 = true := by
  unfold checkAll at hS
  have h := (Bool.and_eq_true_iff.mp hS).1
  rw [List.all_map, List.all_eq_true] at h
  have hn := nor_bd wx wy
  have ht := norT_bd T0
  have b := nrm_le.mp hn.1
  have hs : 2 ≤ nrm (nor wx wy).1 (nor wx wy).2 ∧ (5 ≤ nrm (nor wx wy).1 (nor wx wy).2 ∨ 1 ≤ norT T0 + nrm (nor wx wy).1 (nor wx wy).2) := by
    by_cases c : nrm wx wy ≤ 9
    · rw [nor_eq c]; simp only
      rcases norT_spec T0 with h | h | h <;> omega
    · have := hn.2 (by omega); omega
  have h := h (((norT T0 + 4) * 361 + ((nor wx wy).1 + 9) * 19 + ((nor wx wy).2 + 9)).toNat) (List.mem_range.mpr (by omega))
  have h : cellJ S (((norT T0 + 4) * 361 + ((nor wx wy).1 + 9) * 19 + ((nor wx wy).2 + 9)).toNat) = true := h
  unfold cellJ at h
  generalize norT T0 = t at *
  generalize (nor wx wy).1 = p at *
  generalize (nor wx wy).2 = q at *
  have e1 : ((((t + 4) * 361 + (p + 9) * 19 + (q + 9)).toNat / 361 : Nat) : Int) - 4 = t := by omega
  have e2 : ((((t + 4) * 361 + (p + 9) * 19 + (q + 9)).toNat % 361 / 19 : Nat) : Int) - 9 = p := by omega
  have e3 : ((((t + 4) * 361 + (p + 9) * 19 + (q + 9)).toNat % 19 : Nat) : Int) - 9 = q := by omega
  simp only [e1, e2, e3] at h
  have hneed : need t p q = true := by unfold need; exact decide_eq_true hs
  rw [hneed] at h
  simpa using h

/-- after every legal White move Black has a good answer -/
theorem white_step {S : Tab} (hS : checkAll S = true) {m n k : Nat} {W Q B W' Q' : Sq} (hs : Safe S m n ((k : Int) + 1) W Q B)
    (mv : WMove m n W Q B W' Q') :
    OnBoard m n Q' ∧ 2 ≤ nrm (W'.1 - B.1) (W'.2 - B.2) ∧
    mem (gset S ((k : Int) + 1 - nrm (W'.1 - B.1) (W'.2 - B.2)) (W'.1 - B.1) (W'.2 - B.2) (Q'.1 - B.1) (Q'.2 - B.2))
      (B.1 - hh ((k : Int) + 1 - nrm (W'.1 - B.1) (W'.2 - B.2))) (m - 1 - B.1 - hh ((k : Int) + 1 - nrm (W'.1 - B.1) (W'.2 - B.2)))
      (n - 1 - B.2 - hh ((k : Int) + 1 - nrm (W'.1 - B.1) (W'.2 - B.2))) (B.2 - hh ((k : Int) + 1 - nrm (W'.1 - B.1) (W'.2 - B.2))) := by
  rcases mv with ⟨e, h1, h2, h3, h4, h5⟩ | ⟨e, h1, h2, h3, h4, h5⟩
  · -- the king moves
    subst e
    have hw' : 2 ≤ nrm (W'.1 - B.1) (W'.2 - B.2) := by rw [near_iff] at h5; omega
    refine ⟨hs.onQ, hw', ?_⟩
    have hne : ¬ (W'.1 - W.1 = 0 ∧ W'.2 - W.2 = 0) := by
      rintro ⟨g1, g2⟩; apply h3; apply Prod.ext <;> omega
    unfold Near at h2
    obtain ⟨i, hi, d1, d2⟩ := exists_dir (a := W'.1 - W.1) (b := W'.2 - W.2) (by omega) hne
    have hc := check_cell hS (T0 := (k : Int) + 1 - nrm (W'.1 - B.1) (W'.2 - B.2)) hw' (by omega)
    unfold cellOK at hc
    have hk := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).1 i (List.mem_range.mpr (by omega))
    have e1 : W'.1 - B.1 - DX i = W.1 - B.1 := by omega
    have e2 : W'.2 - B.2 - DY i = W.2 - B.2 := by omega
    have e3 : (k : Int) + 1 - nrm (W'.1 - B.1) (W'.2 - B.2) + nrm (W'.1 - B.1) (W'.2 - B.2) - nrm (W.1 - B.1) (W.2 - B.2) =
      (k : Int) + 1 - nrm (W.1 - B.1) (W.2 - B.2) := by omega
    refine king_step hk (by rw [e1, e2]; exact hs.far) ?_
    rw [e1, e2, e3]
    exact hs.tab
  · -- the queen moves
    subst e
    refine ⟨h1, hs.far, ?_⟩
    obtain ⟨d, hd, t, ht, g1, g2, g3⟩ := h4
    unfold Dir at hd
    obtain ⟨i, hi, d1, d2⟩ := exists_dir (a := d.1) (b := d.2) (by omega) (by omega)
    have hc := check_cell hS (T0 := (k : Int) + 1 - nrm (W'.1 - B.1) (W'.2 - B.2)) hs.far (by omega)
    unfold cellOK at hc
    have hq := (Bool.and_eq_true_iff.mp hc).2
    rw [← d1] at g1 g3
    rw [← d2] at g2 g3
    have e1 : Q'.1 - B.1 = Q.1 - B.1 + t * DX i := by rw [g1]; omega
    have e2 : Q'.2 - B.2 = Q.2 - B.2 + t * DY i := by rw [g2]; omega
    rw [e1, e2]
    refine queen_step hi ht ?_ hq hs.tab
    intro j j1 j2 hj
    by_cases c : j = t
    · subst c; apply h2; apply Prod.ext <;> omega
    · apply g3 j.toNat (by omega) (by omega)
      have : ((j.toNat : Nat) : Int) = j := by omega
      rw [this]; omega

/-- a position in the table is not won for White -/
theorem not_win {S : Tab} (hS : checkAll S = true) {m n : Nat} : ∀ (k : Nat) (W Q B : Sq), Safe S m n k W Q B → ¬ Win m n k W Q B
  | 0, _, _, _, _, h => h
  | k+1, W, Q, B, hs, ⟨W', Q', mv, live, all⟩ => by
    have hs' : Safe S m n ((k : Int) + 1) W Q B := by have e : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
                                                      rw [e] at hs; exact hs
    obtain ⟨hq, hw, h⟩ := white_step hS hs' mv
    rcases answer_step (check_valid hS) hs.onB hq hw h with ⟨B', hb, e | s⟩ | ⟨h1, h2⟩
    · exact (all B' hb).1 e
    · exact not_win hS k W' Q' B' s (all B' hb).2
    · rcases live with l | l
      · exact h1 l
      · exact h2 l

end QBlack
