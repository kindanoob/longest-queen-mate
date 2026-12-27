import White.EvenCheck
/-! The single number-crunching step for all boards: the table is computed once, layer by layer, and checked on the way. -/
namespace QMate

def chkAll (k : Nat) (L : Tab) : Bool := edgeChk edge0 k L && chkN edge0 k L && chkC edge0 k L && chkE edge0 k L
def whiteCheck (K : Nat) : Bool := go edge0 chkAll (finChk edge0) K 0 #[] layer0 && edgeFull edge0

theorem checked_of_check (h : whiteCheck 41 = true) : Checked edge0 ∧ ∀ j, j ≤ 41 → chkE edge0 j (tb edge0 j) = true := by
  unfold whiteCheck at h
  rw [Bool.and_eq_true] at h
  have h0 : tb edge0 0 = layer0 := rfl
  have h1 := h.1
  rw [← h0] at h1
  have := go_spec h1 (Or.inl (by omega))
  have h2 : ∀ j, j ≤ 41 → edgeChk edge0 j (tb edge0 j) = true ∧ chkN edge0 j (tb edge0 j) = true ∧ chkC edge0 j (tb edge0 j) = true ∧ chkE edge0 j (tb edge0 j) = true := by
    intro j hj
    have := this.1 j (by omega) (by omega)
    unfold chkAll at this
    simp only [Bool.and_eq_true] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  exact ⟨⟨fun j hj => (h2 j hj).1, fun j hj => (h2 j hj).2.1, fun j hj => (h2 j hj).2.2.1, this.2, h.2⟩, fun j hj => (h2 j hj).2.2.2⟩

end QMate
