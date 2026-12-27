import Black.Queen
/-! Black's answers, and the induction: a position in the table is not won for White. -/
namespace QBlack
open QMate

/-- the position with White to move and `k` moves left is in the table -/
structure Safe (S : Tab) (m n : Nat) (k : Int) (W Q B : Sq) : Prop where
  onB : OnBoard m n B
  onQ : OnBoard m n Q
  far : 2 ≤ nrm (W.1 - B.1) (W.2 - B.2)
  tab : mem (get S (row (k - nrm (W.1 - B.1) (W.2 - B.2))) (cls (W.1 - B.1) (W.2 - B.2)) (qcls (Q.1 - B.1) (Q.2 - B.2)))
    (B.1 - hh (k - nrm (W.1 - B.1) (W.2 - B.2))) (m - 1 - B.1 - hh (k - nrm (W.1 - B.1) (W.2 - B.2)))
    (n - 1 - B.2 - hh (k - nrm (W.1 - B.1) (W.2 - B.2))) (B.2 - hh (k - nrm (W.1 - B.1) (W.2 - B.2)))

theorem near_iff (a b : Sq) : Near a b ↔ nrm (a.1 - b.1) (a.2 - b.2) ≤ 1 := by
  rw [nrm_le]; unfold Near; omega

theorem onl_true {x y a b : Int} : onl x y a b = true ↔ (x = a ∨ y = b ∨ x - a = y - b ∨ x - a = b - y) := by unfold onl; exact decide_eq_true_iff
theorem onl_false {x y a b : Int} : onl x y a b = false ↔ ¬ (x = a ∨ y = b ∨ x - a = y - b ∨ x - a = b - y) := by unfold onl; exact decide_eq_false_iff_not

theorem mul_dir {k d : Int} (h : -1 ≤ d ∧ d ≤ 1) : (d = 0 ∧ k * d = 0) ∨ (d = 1 ∧ k * d = k) ∨ (d = -1 ∧ k * d = -k) := by
  have : d = 0 ∨ d = 1 ∨ d = -1 := by omega
  rcases this with e | e | e <;> subst e <;> simp

/-- a queen sees only squares on her lines -/
theorem sees_onl {X Q T : Sq} (h : Sees X Q T) : Q.1 = T.1 ∨ Q.2 = T.2 ∨ Q.1 - T.1 = Q.2 - T.2 ∨ Q.1 - T.1 = T.2 - Q.2 := by
  obtain ⟨d, hd, k, hk, e1, e2, -⟩ := h
  unfold Dir at hd
  rcases mul_dir (k := k) (d := d.1) (by omega) with h1 | h1 | h1 <;> rcases mul_dir (k := k) (d := d.2) (by omega) with h2 | h2 | h2 <;> omega

theorem sees_ne {X Q T : Sq} (h : Sees X Q T) : Q ≠ T := by
  obtain ⟨d, hd, k, hk, e1, e2, -⟩ := h
  unfold Dir at hd
  intro e; subst e
  rcases mul_dir (k := k) (d := d.1) (by omega) with h1 | h1 | h1 <;> rcases mul_dir (k := k) (d := d.2) (by omega) with h2 | h2 | h2 <;> omega

/-- a queen a knight's move away from Black's king sees every square next to him that is on her lines -/
theorem knight_sees {W Q B : Sq} {a b : Int} (hab : -1 ≤ a ∧ a ≤ 1 ∧ -1 ≤ b ∧ b ≤ 1) (hW : 2 ≤ nrm (W.1 - B.1) (W.2 - B.2))
    (hq : nrm (Q.1 - B.1) (Q.2 - B.2) = 2) (ho : onl (Q.1 - B.1) (Q.2 - B.2) 0 0 = false)
    (h : onl (Q.1 - B.1) (Q.2 - B.2) a b = true) : Sees W Q (B.1 + a, B.2 + b) := by
  have hq1 := nrm_le.mp (Int.le_of_eq hq)
  have hq2 : ¬ (-1 ≤ Q.1 - B.1 ∧ Q.1 - B.1 ≤ 1 ∧ -1 ≤ Q.2 - B.2 ∧ Q.2 - B.2 ≤ 1) := fun c => by have := nrm_le.mpr c; omega
  have hW2 : ¬ (-1 ≤ W.1 - B.1 ∧ W.1 - B.1 ≤ 1 ∧ -1 ≤ W.2 - B.2 ∧ W.2 - B.2 ≤ 1) := fun c => by have := nrm_le.mpr c; omega
  have ho := onl_false.mp ho
  have h := onl_true.mp h
  clear hq hW
  obtain ⟨w1, w2⟩ := W
  obtain ⟨q1, q2⟩ := Q
  obtain ⟨b1, b2⟩ := B
  simp only at *
  have go : ∀ e1 e2 : Int, Dir (e1, e2) → ∀ k : Nat, 0 < k → b1 + a = q1 + k * e1 → b2 + b = q2 + k * e2 →
      (∀ j : Nat, 0 < j → j < k → ¬ (w1 = q1 + j * e1 ∧ w2 = q2 + j * e2)) → Sees (w1, w2) (q1, q2) (b1 + a, b2 + b) :=
    fun e1 e2 hd k hk g1 g2 g3 => ⟨(e1, e2), hd, k, hk, g1, g2, g3⟩
  have c1 : b1 + a - q1 < 0 ∨ b1 + a - q1 = 0 ∨ 0 < b1 + a - q1 := by omega
  have c2 : b2 + b - q2 < 0 ∨ b2 + b - q2 = 0 ∨ 0 < b2 + b - q2 := by omega
  rcases c1 with c1 | c1 | c1 <;> rcases c2 with c2 | c2 | c2
  · refine go (-1) (-1) (by unfold Dir; decide) (q1 - b1 - a).toNat (by omega) (by omega) (by omega) (fun j j1 j2 => by omega)
  · refine go (-1) 0 (by unfold Dir; decide) (q1 - b1 - a).toNat (by omega) (by omega) (by omega) (fun j j1 j2 => by omega)
  · refine go (-1) 1 (by unfold Dir; decide) (q1 - b1 - a).toNat (by omega) (by omega) (by omega) (fun j j1 j2 => by omega)
  · refine go 0 (-1) (by unfold Dir; decide) (q2 - b2 - b).toNat (by omega) (by omega) (by omega) (fun j j1 j2 => by omega)
  · omega
  · refine go 0 1 (by unfold Dir; decide) (b2 + b - q2).toNat (by omega) (by omega) (by omega) (fun j j1 j2 => by omega)
  · refine go 1 (-1) (by unfold Dir; decide) (b1 + a - q1).toNat (by omega) (by omega) (by omega) (fun j j1 j2 => by omega)
  · refine go 1 0 (by unfold Dir; decide) (b1 + a - q1).toNat (by omega) (by omega) (by omega) (fun j j1 j2 => by omega)
  · refine go 1 1 (by unfold Dir; decide) (b1 + a - q1).toNat (by omega) (by omega) (by omega) (fun j j1 j2 => by omega)

/-! ### the walls -/

theorem VAL_get {r : Nat} (hr : r < 12) : VAL.getD r 0 = mkN (fun c => (List.range 4).all fun i => decide (-hh ((r : Int) - 3) ≤ (dig i c : Nat))) 4096 :=
  ofFn_get (fun r => mkN (fun c => (List.range 4).all fun i => decide (-hh ((r : Int) - 3) ≤ (dig i c : Nat))) 4096) 0 hr

theorem row_bd (T : Int) : row T < 12 := by unfold row; split <;> omega

theorem row_hh (T : Int) : hh ((row T : Int) - 3) = hh T ∨ (0 ≤ hh ((row T : Int) - 3) ∧ 0 ≤ hh T) := by
  by_cases h : T ≤ 8
  · rw [row_le h]; left; unfold hh; omega
  · rw [row_gt (by omega)]; right; unfold hh; omega

theorem mem_range {r : Nat} (hr : r < 12) {a b c d : Int} (h : mem (VAL.getD r 0) a b c d) :
    -hh ((r : Int) - 3) ≤ a ∧ -hh ((r : Int) - 3) ≤ b ∧ -hh ((r : Int) - 3) ≤ c ∧ -hh ((r : Int) - 3) ≤ d := by
  obtain ⟨ha, hb, hc, hd, h⟩ := h
  rw [VAL_get hr, testBit_mkN, Bool.and_eq_true] at h
  have h := List.all_eq_true.mp h.2
  have h0 := of_decide_eq_true (h 0 (by simp))
  have h1 := of_decide_eq_true (h 1 (by simp))
  have h2 := of_decide_eq_true (h 2 (by simp))
  have h3 := of_decide_eq_true (h 3 (by simp))
  rw [dig0] at h0; rw [dig1] at h1; rw [dig2] at h2; rw [dig3] at h3
  unfold cod at h0 h1 h2 h3
  omega

theorem cls_lt (x y : Int) : cls x y < nCls := by
  unfold cls nCls sg
  split
  · rename_i h; have := nrm_le.mp h; omega
  · simp only
    split
    · omega
    · split <;> omega

theorem qcls_lt (x y : Int) : qcls x y < nQ := by
  unfold qcls nQ
  split
  · rename_i h; have := nrm_le.mp h; omega
  · repeat' split
    all_goals omega

/-- positions in the table have all four distances at least 0 -/
theorem tab_valid {S : Tab} (hS : validOK S = true) {T wx wy x y a b c d : Int}
    (h : mem (get S (row T) (cls wx wy) (qcls x y)) (a - hh T) (b - hh T) (c - hh T) (d - hh T)) : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d := by
  unfold validOK at hS
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hS _ (List.mem_range.mpr (row_bd T))) _ (List.mem_range.mpr (cls_lt wx wy))) _
    (List.mem_range.mpr (qcls_lt x y))
  have h2 := mem_range (row_bd T) (subs_mem h1 h)
  obtain ⟨h3, h4, h5, h6, -⟩ := h
  have := row_hh T
  omega

/-- the bits of `zw`: the distance to wall i is 0 -/
theorem ZW_get {i j : Nat} (hi : i < 4) (hj : j < 7) : ZW.getD (i * 7 + j) 0 = mkN (fun c => dig i c == j) 4096 := by
  have := ofFn_get (n := 28) (fun j => eqD (j / 7) (j % 7)) 0 (i := i * 7 + j) (by omega)
  have e1 : (i * 7 + j) / 7 = i := by omega
  have e2 : (i * 7 + j) % 7 = j := by omega
  simp only [e1, e2] at this
  exact this

theorem zw_mem {T : Int} {i : Nat} (hi : i < 4) {a b c d : Int} (h : mem (zw T i) (a - hh T) (b - hh T) (c - hh T) (d - hh T)) :
    (i = 0 → a = 0) ∧ (i = 1 → b = 0) ∧ (i = 2 → c = 0) ∧ (i = 3 → d = 0) := by
  unfold zw at h
  split at h
  · rename_i hr
    rw [ZW_get hi (by omega)] at h
    obtain ⟨ha, hb, hc, hd, h⟩ := h
    rw [testBit_mkN, Bool.and_eq_true] at h
    have h := h.2
    have h := (beq_iff_eq).mp h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e
    · rw [dig0] at h; unfold cod at h; omega
    · rw [dig1] at h; unfold cod at h; omega
    · rw [dig2] at h; unfold cod at h; omega
    · rw [dig3] at h; unfold cod at h; omega
  · exact (mem_zero h).elim

theorem offb_mem {T : Int} {i : Nat} {a b c d : Int} (h : mem (offb T i) (a - hh T) (b - hh T) (c - hh T) (d - hh T)) :
    (DX i = -1 ∧ a = 0) ∨ (DX i = 1 ∧ b = 0) ∨ (DY i = 1 ∧ c = 0) ∨ (DY i = -1 ∧ d = 0) := by
  unfold offb at h
  rcases mem_or h with h | h
  · rcases mem_or h with h | h
    · rcases mem_or h with h | h
      · split at h
        · exact Or.inl ⟨by assumption, (zw_mem (by omega) h).1 rfl⟩
        · exact (mem_zero h).elim
      · split at h
        · exact Or.inr (Or.inl ⟨by assumption, (zw_mem (by omega) h).2.1 rfl⟩)
        · exact (mem_zero h).elim
    · split at h
      · exact Or.inr (Or.inr (Or.inl ⟨by assumption, (zw_mem (by omega) h).2.2.1 rfl⟩))
      · exact (mem_zero h).elim
  · split at h
    · exact Or.inr (Or.inr (Or.inr ⟨by assumption, (zw_mem (by omega) h).2.2.2 rfl⟩))
    · exact (mem_zero h).elim

end QBlack
