import Black.Gen
import Black.Families
import Black.Eight
/-! Everything that is computed: the table is found, checked, and the starts are looked up; the 8 x 8 board is done directly. -/
namespace QBlack

def blackCheck (i k : Nat) : Bool :=
  let S := findTable i tab0
  checkAll S && factsOK S && smallOK S && eightOK k

theorem blackCheck_spec {i k : Nat} (h : blackCheck i k = true) :
    (∃ S : Tab, checkAll S = true ∧ factsOK S = true ∧ smallOK S = true) ∧ eightOK k = true := by
  unfold blackCheck at h
  obtain ⟨h, h4⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h3⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨⟨_, h1, h2, h3⟩, h4⟩

end QBlack
