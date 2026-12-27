import Black.Sets
/-! Classes of positions: what the table sees does not change under the reductions to finitely many cases. -/
namespace QBlack

theorem nrm_le {x y r : Int} : nrm x y ≤ r ↔ -r ≤ x ∧ x ≤ r ∧ -r ≤ y ∧ y ≤ r := by unfold nrm; omega
theorem nrm_nonneg (x y : Int) : 0 ≤ nrm x y := by unfold nrm; omega

theorem D_bd (i : Nat) : -1 ≤ DX i ∧ DX i ≤ 1 ∧ -1 ≤ DY i ∧ DY i ≤ 1 ∧ ¬(DX i = 0 ∧ DY i = 0) := by
  match i with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | n+7 => simp [DX, DY]

theorem exists_dir {a b : Int} (h : -1 ≤ a ∧ a ≤ 1 ∧ -1 ≤ b ∧ b ≤ 1) (h0 : ¬(a = 0 ∧ b = 0)) : ∃ i, i ≤ 7 ∧ DX i = a ∧ DY i = b := by
  have : (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 1) ∨ (a = -1 ∧ b = 1) ∨
    (a = -1 ∧ b = 0) ∨ (a = -1 ∧ b = -1) ∨ (a = 0 ∧ b = -1) ∨ (a = 1 ∧ b = -1) := by omega
  rcases this with h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h
  · exact ⟨0, by simp [DX, DY]⟩
  · exact ⟨1, by simp [DX, DY]⟩
  · exact ⟨2, by simp [DX, DY]⟩
  · exact ⟨3, by simp [DX, DY]⟩
  · exact ⟨4, by simp [DX, DY]⟩
  · exact ⟨5, by simp [DX, DY]⟩
  · exact ⟨6, by simp [DX, DY]⟩
  · exact ⟨7, by simp [DX, DY]⟩

/-! ### the queen -/

/-- the numbers u and v are equal or both more than 6 away from 0 -/
def Same6 (u v : Int) : Prop := u = v ∨ ((u < -6 ∨ 6 < u) ∧ (v < -6 ∨ 6 < v))

theorem qcls_congr {x y x' y' : Int} (h : 13 ≤ nrm x y) (h' : 13 ≤ nrm x' y') (h1 : Same6 x x') (h2 : Same6 y y')
    (h3 : Same6 (x - y) (x' - y')) (h4 : Same6 (x + y) (x' + y')) : qcls x y = qcls x' y' := by
  unfold Same6 at h1 h2 h3 h4
  have e : ¬ nrm x y ≤ 12 := by omega
  have e' : ¬ nrm x' y' ≤ 12 := by omega
  unfold qcls
  simp only [e, e', ite_false]
  by_cases c1 : -6 ≤ x ∧ x ≤ 6
  · have d1 : -6 ≤ x' ∧ x' ≤ 6 := by omega
    rw [ite_eq_left c1, ite_eq_left d1]; congr 1; omega
  · have d1 : ¬ (-6 ≤ x' ∧ x' ≤ 6) := by omega
    rw [ite_eq_right c1, ite_eq_right d1]
    by_cases c2 : -6 ≤ y ∧ y ≤ 6
    · have d2 : -6 ≤ y' ∧ y' ≤ 6 := by omega
      rw [ite_eq_left c2, ite_eq_left d2]; congr 1; omega
    · have d2 : ¬ (-6 ≤ y' ∧ y' ≤ 6) := by omega
      rw [ite_eq_right c2, ite_eq_right d2]
      by_cases c3 : -6 ≤ x - y ∧ x - y ≤ 6
      · have d3 : -6 ≤ x' - y' ∧ x' - y' ≤ 6 := by omega
        rw [ite_eq_left c3, ite_eq_left d3]; congr 1; omega
      · have d3 : ¬ (-6 ≤ x' - y' ∧ x' - y' ≤ 6) := by omega
        rw [ite_eq_right c3, ite_eq_right d3]
        by_cases c4 : -6 ≤ x + y ∧ x + y ≤ 6
        · have d4 : -6 ≤ x' + y' ∧ x' + y' ≤ 6 := by omega
          rw [ite_eq_left c4, ite_eq_left d4]; congr 1; omega
        · have d4 : ¬ (-6 ≤ x' + y' ∧ x' + y' ≤ 6) := by omega
          rw [ite_eq_right c4, ite_eq_right d4]

theorem fine_lt (x y : Int) : fine x y < nF := by
  have h := @nrm_le x y 15
  unfold fine nF
  split
  · rename_i c; have := h.mp c; omega
  · split
    · omega
    · split
      · omega
      · split
        · omega
        · split <;> omega

theorem rep_in {x y : Int} (h : nrm x y ≤ 15) : rep (fine x y) = (x, y) := by
  have h' := nrm_le.mp h
  unfold fine rep
  rw [ite_eq_left h, ite_eq_left (by omega)]
  apply Prod.ext <;> simp only <;> omega

theorem rep_file {x : Int} (h : -7 ≤ x ∧ x ≤ 7) : rep (968 + x).toNat = (x, 40) := by
  unfold rep
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  apply Prod.ext <;> simp only; omega
theorem rep_rank {y : Int} (h : -7 ≤ y ∧ y ≤ 7) : rep (983 + y).toNat = (40, y) := by
  unfold rep
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  apply Prod.ext <;> simp only; omega
theorem rep_diff {d : Int} (h : -8 ≤ d ∧ d ≤ 8) : rep (999 + d).toNat = (40, 40 - d) := by
  unfold rep
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  apply Prod.ext <;> simp only; omega
theorem rep_sum {d : Int} (h : -8 ≤ d ∧ d ≤ 8) : rep (1016 + d).toNat = (40, d - 40) := by
  unfold rep
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  apply Prod.ext <;> simp only; omega

/-- the five kinds of far squares -/
theorem rep_far {x y : Int} (h : 16 ≤ nrm x y) :
    (-7 ≤ x ∧ x ≤ 7 ∧ (y ≤ -16 ∨ 16 ≤ y) ∧ rep (fine x y) = (x, 40)) ∨
    ((x < -7 ∨ 7 < x) ∧ -7 ≤ y ∧ y ≤ 7 ∧ (x ≤ -16 ∨ 16 ≤ x) ∧ rep (fine x y) = (40, y)) ∨
    ((x < -7 ∨ 7 < x) ∧ (y < -7 ∨ 7 < y) ∧ -8 ≤ x - y ∧ x - y ≤ 8 ∧ rep (fine x y) = (40, 40 - (x - y))) ∨
    ((x < -7 ∨ 7 < x) ∧ (y < -7 ∨ 7 < y) ∧ (x - y < -8 ∨ 8 < x - y) ∧ -8 ≤ x + y ∧ x + y ≤ 8 ∧ rep (fine x y) = (40, x + y - 40)) ∨
    ((x < -7 ∨ 7 < x) ∧ (y < -7 ∨ 7 < y) ∧ (x - y < -8 ∨ 8 < x - y) ∧ (x + y < -8 ∨ 8 < x + y) ∧ rep (fine x y) = (40, 17)) := by
  have hn : ¬ nrm x y ≤ 15 := by omega
  have h' : ¬ (-15 ≤ x ∧ x ≤ 15 ∧ -15 ≤ y ∧ y ≤ 15) := fun c => hn (nrm_le.mpr c)
  unfold fine
  rw [ite_eq_right hn]
  by_cases c1 : -7 ≤ x ∧ x ≤ 7
  · rw [ite_eq_left c1]; exact Or.inl ⟨c1.1, c1.2, by omega, rep_file c1⟩
  · rw [ite_eq_right c1]
    by_cases c2 : -7 ≤ y ∧ y ≤ 7
    · rw [ite_eq_left c2]; exact Or.inr (Or.inl ⟨by omega, c2.1, c2.2, by omega, rep_rank c2⟩)
    · rw [ite_eq_right c2]
      by_cases c3 : -8 ≤ x - y ∧ x - y ≤ 8
      · rw [ite_eq_left c3]; exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, c3.1, c3.2, rep_diff c3⟩))
      · rw [ite_eq_right c3]
        by_cases c4 : -8 ≤ x + y ∧ x + y ≤ 8
        · rw [ite_eq_left c4]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, c4.1, c4.2, rep_sum c4⟩)))
        · rw [ite_eq_right c4]; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega, rfl⟩)))

theorem rep_nrm {x y : Int} (h : 16 ≤ nrm x y) : 40 ≤ nrm (rep (fine x y)).1 (rep (fine x y)).2 := by
  rcases rep_far h with h | h | h | h | h
  · rw [h.2.2.2]; unfold nrm; simp only; omega
  · rw [h.2.2.2.2]; unfold nrm; simp only; omega
  · rw [h.2.2.2.2]; unfold nrm; simp only; omega
  · rw [h.2.2.2.2.2]; unfold nrm; simp only; omega
  · rw [h.2.2.2.2]; unfold nrm; simp only; omega

/-- the square standing for a fine class looks the same to Black -/
theorem rep_same (x y : Int) {a b : Int} (hab : -1 ≤ a ∧ a ≤ 1 ∧ -1 ≤ b ∧ b ≤ 1) :
    qcls ((rep (fine x y)).1 - a) ((rep (fine x y)).2 - b) = qcls (x - a) (y - b) ∧
    onl (rep (fine x y)).1 (rep (fine x y)).2 a b = onl x y a b := by
  by_cases h : nrm x y ≤ 15
  · rw [rep_in h]; exact ⟨rfl, rfl⟩
  · have h : 16 ≤ nrm x y := by omega
    have hn : ¬ (-15 ≤ x ∧ x ≤ 15 ∧ -15 ≤ y ∧ y ≤ 15) := fun c => by have := nrm_le.mpr c; omega
    have g1 : 13 ≤ nrm (x - a) (y - b) := by unfold nrm; omega
    rcases rep_far h with h | h | h | h | h
    · rw [h.2.2.2]; simp only
      refine ⟨qcls_congr (by unfold nrm; omega) g1 (Or.inl rfl) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)), ?_⟩
      unfold onl; rw [decide_eq_decide]; omega
    · rw [h.2.2.2.2]; simp only
      refine ⟨qcls_congr (by unfold nrm; omega) g1 (Or.inr (by omega)) (Or.inl rfl) (Or.inr (by omega)) (Or.inr (by omega)), ?_⟩
      unfold onl; rw [decide_eq_decide]; omega
    · rw [h.2.2.2.2]; simp only
      refine ⟨qcls_congr (by unfold nrm; omega) g1 (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inr (by omega)), ?_⟩
      unfold onl; rw [decide_eq_decide]; omega
    · rw [h.2.2.2.2.2]; simp only
      refine ⟨qcls_congr (by unfold nrm; omega) g1 (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega)), ?_⟩
      unfold onl; rw [decide_eq_decide]; omega
    · rw [h.2.2.2.2]; simp only
      refine ⟨qcls_congr (by unfold nrm; omega) g1 (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)), ?_⟩
      unfold onl; rw [decide_eq_decide]; omega

theorem qc_fine (x y : Int) : qc (fine x y) = qcls x y := by
  have := (rep_same x y (a := 0) (b := 0) (by omega)).1
  simpa [qc] using this

/-! ### White's king -/

theorem cls_congr {x y x' y' : Int} (h : 4 ≤ nrm x y) (h' : 4 ≤ nrm x' y') (h1 : sg x = sg x') (h2 : sg y = sg y')
    (h3 : nrm x y % 2 = nrm x' y' % 2)
    (h4 : max x (-x) - max y (-y) = max x' (-x') - max y' (-y') ∨ (3 < max x (-x) - max y (-y) ∧ 3 < max x' (-x') - max y' (-y')) ∨
      (max x (-x) - max y (-y) < -3 ∧ max x' (-x') - max y' (-y') < -3)) : cls x y = cls x' y' := by
  have e : ¬ nrm x y ≤ 3 := by omega
  have e' : ¬ nrm x' y' ≤ 3 := by omega
  unfold cls
  simp only [e, e', ite_false, h1, h2, h3]
  generalize max x (-x) = a at *
  generalize max y (-y) = b at *
  generalize max x' (-x') = a' at *
  generalize max y' (-y') = b' at *
  by_cases c : a - b ≤ 3 ∧ b - a ≤ 3
  · have d : a' - b' ≤ 3 ∧ b' - a' ≤ 3 := by omega
    rw [ite_eq_left c, ite_eq_left d]; congr 1; omega
  · have d : ¬ (a' - b' ≤ 3 ∧ b' - a' ≤ 3) := by omega
    rw [ite_eq_right c, ite_eq_right d]
    by_cases c2 : a < b
    · have d2 : a' < b' := by omega
      rw [ite_eq_left c2, ite_eq_left d2]
    · have d2 : ¬ a' < b' := by omega
      rw [ite_eq_right c2, ite_eq_right d2]

/-- a with the sign of x -/
def ws (x a : Int) : Int := if x < 0 then -a else a

/-- a king more than 9 away is replaced by one at distance 8 or 9 -/
def nor (x y : Int) : Int × Int :=
  if nrm x y ≤ 9 then (x, y)
  else if max x (-x) - max y (-y) ≤ 5 ∧ max y (-y) - max x (-x) ≤ 5 then
    (ws x (max x (-x) - (nrm x y - (8 + nrm x y % 2))), ws y (max y (-y) - (nrm x y - (8 + nrm x y % 2))))
  else if max x (-x) < max y (-y) then (ws x (min (max x (-x)) 2), ws y (8 + nrm x y % 2))
  else (ws x (8 + nrm x y % 2), ws y (min (max y (-y)) 2))

/-- what `nor` does, as plain inequalities -/
theorem nor_spec (x y : Int) : (nrm x y ≤ 9 ∧ nor x y = (x, y)) ∨
    (10 ≤ nrm x y ∧ ∃ x' y', nor x y = (x', y') ∧ nrm x' y' = 8 + nrm x y % 2 ∧ (x < 0 → x' ≤ 0) ∧ (0 ≤ x → 0 ≤ x') ∧ (y < 0 → y' ≤ 0) ∧ (0 ≤ y → 0 ≤ y') ∧
      ((-5 ≤ max x (-x) - max y (-y) ∧ max x (-x) - max y (-y) ≤ 5 ∧ max x' (-x') - max y' (-y') = max x (-x) - max y (-y)) ∨
       (max x (-x) - max y (-y) < -5 ∧ max x' (-x') = min (max x (-x)) 2) ∨
       (5 < max x (-x) - max y (-y) ∧ max y' (-y') = min (max y (-y)) 2))) := by
  unfold nor
  by_cases h : nrm x y ≤ 9
  · rw [ite_eq_left h]; exact Or.inl ⟨h, rfl⟩
  · rw [ite_eq_right h]
    refine Or.inr ⟨by omega, ?_⟩
    by_cases c : max x (-x) - max y (-y) ≤ 5 ∧ max y (-y) - max x (-x) ≤ 5
    · rw [ite_eq_left c]
      refine ⟨_, _, rfl, ?_⟩
      unfold nrm at h
      have e : nrm x y = max (max x (-x)) (max y (-y)) := rfl
      rw [e]
      generalize hD : max (max x (-x)) (max y (-y)) = D at *
      unfold nrm ws
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try split) <;> (try split) <;> omega
    · rw [ite_eq_right c]
      by_cases c2 : max x (-x) < max y (-y)
      · rw [ite_eq_left c2]
        refine ⟨_, _, rfl, ?_⟩
        unfold nrm at h
        have e : nrm x y = max (max x (-x)) (max y (-y)) := rfl
        rw [e]
        generalize hD : max (max x (-x)) (max y (-y)) = D at *
        unfold nrm ws
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try split) <;> (try split) <;> omega
      · rw [ite_eq_right c2]
        refine ⟨_, _, rfl, ?_⟩
        unfold nrm at h
        have e : nrm x y = max (max x (-x)) (max y (-y)) := rfl
        rw [e]
        generalize hD : max (max x (-x)) (max y (-y)) = D at *
        unfold nrm ws
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try split) <;> (try split) <;> omega

end QBlack
