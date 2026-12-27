import Black.Reduce
/-! From the finite check to all boards: White's move. -/
namespace QBlack

theorem nrm_step (x y : Int) {a b : Int} (hab : -1 ≤ a ∧ a ≤ 1 ∧ -1 ≤ b ∧ b ≤ 1) :
    -1 ≤ nrm x y - nrm (x - a) (y - b) ∧ nrm x y - nrm (x - a) (y - b) ≤ 1 := by
  have h1 : max (x - a) (-(x - a)) ≤ max x (-x) + 1 ∧ max x (-x) ≤ max (x - a) (-(x - a)) + 1 := by omega
  have h2 : max (y - b) (-(y - b)) ≤ max y (-y) + 1 ∧ max y (-y) ≤ max (y - b) (-(y - b)) + 1 := by omega
  simp only [nrm_def]; omega

theorem replies_same (S : Tab) (T0 wx wy x y : Int) (i : Nat) :
    replies S (norT T0) (nor wx wy).1 (nor wx wy).2 (rep (fine x y)).1 (rep (fine x y)).2 i = replies S T0 wx wy x y i := by
  have hd := D_bd i
  have hd' : -1 ≤ DX i ∧ DX i ≤ 1 ∧ -1 ≤ DY i ∧ DY i ≤ 1 := ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1⟩
  obtain ⟨h1, h2, h3⟩ := nor_same wx wy hd'
  obtain ⟨g1, g2⟩ := rep_same x y hd'
  have hb := nrm_step wx wy hd'
  obtain ⟨t1, t2⟩ := norT_same T0 (j := -1 + nrm wx wy - nrm (wx - DX i) (wy - DY i)) (by omega)
  have e1 : norT T0 - 1 + nrm (nor wx wy).1 (nor wx wy).2 - nrm ((nor wx wy).1 - DX i) ((nor wx wy).2 - DY i) =
      norT T0 + (-1 + nrm wx wy - nrm (wx - DX i) (wy - DY i)) := by omega
  have e2 : T0 - 1 + nrm wx wy - nrm (wx - DX i) (wy - DY i) = T0 + (-1 + nrm wx wy - nrm (wx - DX i) (wy - DY i)) := by omega
  have e3 : hh (norT T0) - hh (norT T0 + (-1 + nrm wx wy - nrm (wx - DX i) (wy - DY i))) =
      hh T0 - hh (T0 + (-1 + nrm wx wy - nrm (wx - DX i) (wy - DY i))) := by omega
  unfold replies
  simp only [h3, g1, g2, h1, e1, e2, t1, e3]

theorem offb_same (T0 : Int) (i : Nat) : offb (norT T0) i = offb T0 i := by
  unfold offb; simp only [zw_same]

theorem staleAt_same (T0 wx wy x y : Int) (i : Nat) :
    staleAt (norT T0) (nor wx wy).1 (nor wx wy).2 (rep (fine x y)).1 (rep (fine x y)).2 i = staleAt T0 wx wy x y i := by
  have hd := D_bd i
  have hd' : -1 ≤ DX i ∧ DX i ≤ 1 ∧ -1 ≤ DY i ∧ DY i ≤ 1 := ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1⟩
  obtain ⟨h1, h2, h3⟩ := nor_same wx wy hd'
  obtain ⟨g1, g2⟩ := rep_same x y hd'
  unfold staleAt
  simp only [h3, g2, offb_same]

/-- the good answers do not change under the reductions -/
theorem gset_same (S : Tab) (T0 wx wy x y : Int) :
    gset S (norT T0) (nor wx wy).1 (nor wx wy).2 (rep (fine x y)).1 (rep (fine x y)).2 = gset S T0 wx wy x y := by
  have hr := funext (replies_same S T0 wx wy x y)
  have hs := funext (staleAt_same T0 wx wy x y)
  unfold gset
  rw [hr, hs]
  by_cases h : nrm x y ≤ 15
  · rw [rep_in h]; simp only
    by_cases h1 : nrm x y = 1
    · have h1' := nrm_le.mp (Int.le_of_eq h1)
      have := (nor_same wx wy (a := x) (b := y) (by omega)).2.2
      have e : (2 ≤ nrm ((nor wx wy).1 - x) ((nor wx wy).2 - y)) ↔ (2 ≤ nrm (wx - x) (wy - y)) := by omega
      simp only [e]
    · simp only [h1, false_and, ite_false]
  · have h2 := @rep_nrm x y (by omega)
    have c1 : ¬ nrm (rep (fine x y)).1 (rep (fine x y)).2 = 1 := by omega
    have c2 : ¬ nrm (rep (fine x y)).1 (rep (fine x y)).2 = 2 := by omega
    have c3 : ¬ nrm x y = 1 := by omega
    have c4 : ¬ nrm x y = 2 := by omega
    simp only [c1, c2, c3, c4, false_and, ite_false]

theorem allG_get (S : Tab) (T0 wx wy : Int) {f : Nat} (hf : f < nF) :
    (allG S T0 wx wy).getD f 0 = gset S T0 wx wy (rep f).1 (rep f).2 :=
  ofFn_get (fun f => gset S T0 wx wy (rep f).1 (rep f).2) 0 hf

theorem allG_fine (S : Tab) (T0 wx wy x y : Int) :
    (allG S (norT T0) (nor wx wy).1 (nor wx wy).2).getD (fine x y) 0 = gset S T0 wx wy x y := by
  rw [allG_get _ _ _ _ (fine_lt x y), gset_same]

theorem QC_fine (x y : Int) : QC.getD (fine x y) 0 = qcls x y := by
  have : QC.getD (fine x y) 0 = qc (fine x y) := ofFn_get qc 0 (fine_lt x y)
  rw [this, qc_fine]

/-! ### White's king moves -/

theorem king_step {S : Tab} {T0 wx wy x y : Int} {i : Nat}
    (h : kingOK S (allG S (norT T0) (nor wx wy).1 (nor wx wy).2) (norT T0) (nor wx wy).1 (nor wx wy).2 i = true)
    (hn : 2 ≤ nrm (wx - DX i) (wy - DY i)) {a b c d : Int}
    (hm : mem (get S (row (T0 + nrm wx wy - nrm (wx - DX i) (wy - DY i))) (cls (wx - DX i) (wy - DY i)) (qcls x y))
      (a - hh (T0 + nrm wx wy - nrm (wx - DX i) (wy - DY i))) (b - hh (T0 + nrm wx wy - nrm (wx - DX i) (wy - DY i)))
      (c - hh (T0 + nrm wx wy - nrm (wx - DX i) (wy - DY i))) (d - hh (T0 + nrm wx wy - nrm (wx - DX i) (wy - DY i)))) :
    mem (gset S T0 wx wy x y) (a - hh T0) (b - hh T0) (c - hh T0) (d - hh T0) := by
  have hd := D_bd i
  have hd' : -1 ≤ DX i ∧ DX i ≤ 1 ∧ -1 ≤ DY i ∧ DY i ≤ 1 := ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1⟩
  obtain ⟨h1, h2, h3⟩ := nor_same wx wy hd'
  have hb := nrm_step wx wy hd'
  obtain ⟨t1, t2⟩ := norT_same T0 (j := nrm wx wy - nrm (wx - DX i) (wy - DY i)) (by omega)
  have e1 : norT T0 + nrm (nor wx wy).1 (nor wx wy).2 - nrm ((nor wx wy).1 - DX i) ((nor wx wy).2 - DY i) =
      norT T0 + (nrm wx wy - nrm (wx - DX i) (wy - DY i)) := by omega
  have e2 : T0 + nrm wx wy - nrm (wx - DX i) (wy - DY i) = T0 + (nrm wx wy - nrm (wx - DX i) (wy - DY i)) := by omega
  unfold kingOK at h
  have hn' : ¬ nrm (wx - DX i) (wy - DY i) < 2 := by omega
  simp only [h3, hn', ite_false, e1, t1, h1, t2, List.all_eq_true, List.mem_range] at h
  have h := h (fine x y) (fine_lt x y)
  rw [QC_fine, allG_fine] at h
  rw [e2] at hm
  unfold get at hm
  generalize ((S.getD (row (T0 + (nrm wx wy - nrm (wx - DX i) (wy - DY i))) * nCls + cls (wx - DX i) (wy - DY i)) #[]).getD (qcls x y) 0) = A at *
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · have : A = 0 := by simpa using h
    rw [this] at hm; exact (mem_zero hm).elim
  · have := pull_mem (subs_mem h hm)
    have r : ∀ z : Int, z - hh (T0 + (nrm wx wy - nrm (wx - DX i) (wy - DY i))) + (hh (T0 + (nrm wx wy - nrm (wx - DX i) (wy - DY i))) - hh T0) = z - hh T0 := by
      intro z; omega
    simpa only [r] using this

end QBlack
