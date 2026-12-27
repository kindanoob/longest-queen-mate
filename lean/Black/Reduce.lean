import Black.Geom
/-! Reductions of White's king and of the time to finitely many cases. -/
namespace QBlack

theorem nor_bd (x y : Int) : nrm (nor x y).1 (nor x y).2 ≤ 9 ∧ (10 ≤ nrm x y → 8 ≤ nrm (nor x y).1 (nor x y).2) := by
  rcases nor_spec x y with ⟨h, e⟩ | ⟨h, x', y', e, h1, -⟩
  · rw [e]; exact ⟨h, fun c => by omega⟩
  · rw [e]; simp only; omega

theorem nor_eq {x y : Int} (h : nrm x y ≤ 9) : nor x y = (x, y) := by unfold nor; rw [ite_eq_left h]

theorem sg_congr {x x' : Int} (h : (0 < x ∧ 0 < x') ∨ (x < 0 ∧ x' < 0) ∨ (x = 0 ∧ x' = 0)) : sg x = sg x' := by
  unfold sg; omega

theorem shift {x x' a : Int} (h : (0 ≤ x ∧ 0 ≤ x') ∨ (x < 0 ∧ x' ≤ 0)) (ha : -1 ≤ a ∧ a ≤ 1) :
    ∃ α : Int, -1 ≤ α ∧ α ≤ 1 ∧ (1 ≤ max x (-x) → max (x - a) (-(x - a)) = max x (-x) + α) ∧
      (1 ≤ max x' (-x') → max (x' - a) (-(x' - a)) = max x' (-x') + α) ∧
      max (x - a) (-(x - a)) ≤ max x (-x) + 1 ∧ max (x' - a) (-(x' - a)) ≤ max x' (-x') + 1 := by
  rcases h with h | h
  · exact ⟨-a, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · exact ⟨a, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem sg_shift {x x' a : Int} (h : (0 ≤ x ∧ 0 ≤ x') ∨ (x < 0 ∧ x' ≤ 0)) (ha : -1 ≤ a ∧ a ≤ 1)
    (hs : max x' (-x') = max x (-x) ∨ (2 ≤ max x (-x) ∧ 2 ≤ max x' (-x'))) : sg (x - a) = sg (x' - a) := by
  apply sg_congr
  rcases h with h | h <;> rcases hs with hs | hs <;> omega

theorem nrm_def (x y : Int) : nrm x y = max (max x (-x)) (max y (-y)) := rfl

theorem nor_same (x y : Int) {a b : Int} (hab : -1 ≤ a ∧ a ≤ 1 ∧ -1 ≤ b ∧ b ≤ 1) :
    cls ((nor x y).1 - a) ((nor x y).2 - b) = cls (x - a) (y - b) ∧
    nrm (nor x y).1 (nor x y).2 - nrm ((nor x y).1 - a) ((nor x y).2 - b) = nrm x y - nrm (x - a) (y - b) ∧
    (nrm ((nor x y).1 - a) ((nor x y).2 - b) < 2 ↔ nrm (x - a) (y - b) < 2) := by
  rcases nor_spec x y with ⟨h, e⟩ | ⟨h, x', y', e, h1, h2, h3, h4, h5, h6⟩
  · rw [e]; exact ⟨rfl, rfl, Iff.rfl⟩
  · rw [e]; simp only
    have hx : (0 ≤ x ∧ 0 ≤ x') ∨ (x < 0 ∧ x' ≤ 0) := by omega
    have hy : (0 ≤ y ∧ 0 ≤ y') ∨ (y < 0 ∧ y' ≤ 0) := by omega
    clear h2 h3 h4 h5 e
    obtain ⟨α, a1, a2, a3, a4, a5, a6⟩ := shift hx (a := a) (by omega)
    obtain ⟨β, b1, b2, b3, b4, b5, b6⟩ := shift hy (a := b) (by omega)
    have key : nrm x' y' - nrm (x' - a) (y' - b) = nrm x y - nrm (x - a) (y - b) ∧ 7 ≤ nrm (x' - a) (y' - b) ∧ 7 ≤ nrm (x - a) (y - b) ∧
      (max (x - a) (-(x - a)) - max (y - b) (-(y - b)) = max (x' - a) (-(x' - a)) - max (y' - b) (-(y' - b)) ∨
        (3 < max (x - a) (-(x - a)) - max (y - b) (-(y - b)) ∧ 3 < max (x' - a) (-(x' - a)) - max (y' - b) (-(y' - b))) ∨
        (max (x - a) (-(x - a)) - max (y - b) (-(y - b)) < -3 ∧ max (x' - a) (-(x' - a)) - max (y' - b) (-(y' - b)) < -3)) := by
      clear hx hy hab
      simp only [nrm_def] at *
      have p1 : 0 ≤ max x (-x) := by omega
      have p2 : 0 ≤ max y (-y) := by omega
      have p3 : 0 ≤ max x' (-x') := by omega
      have p4 : 0 ≤ max y' (-y') := by omega
      have p5 : 0 ≤ max (x - a) (-(x - a)) := by omega
      have p6 : 0 ≤ max (y - b) (-(y - b)) := by omega
      have p7 : 0 ≤ max (x' - a) (-(x' - a)) := by omega
      have p8 : 0 ≤ max (y' - b) (-(y' - b)) := by omega
      generalize max x (-x) = X at *
      generalize max y (-y) = Y at *
      generalize max x' (-x') = X' at *
      generalize max y' (-y') = Y' at *
      generalize max (x - a) (-(x - a)) = Xa at *
      generalize max (y - b) (-(y - b)) = Yb at *
      generalize max (x' - a) (-(x' - a)) = Xa' at *
      generalize max (y' - b) (-(y' - b)) = Yb' at *
      rcases h6 with h6 | h6 | h6
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    obtain ⟨k1, k2, k3, k4⟩ := key
    have sx : max x' (-x') = max x (-x) ∨ (2 ≤ max x (-x) ∧ 2 ≤ max x' (-x')) := by
      clear hx hy hab a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 k1 k2 k3 k4
      rw [nrm_def] at h h1
      have p1 : 0 ≤ max x (-x) := by omega
      have p2 : 0 ≤ max y (-y) := by omega
      generalize max x (-x) = X at *
      generalize max y (-y) = Y at *
      generalize max x' (-x') = X' at *
      generalize max y' (-y') = Y' at *
      rcases h6 with h6 | h6 | h6 <;> omega
    have sy : max y' (-y') = max y (-y) ∨ (2 ≤ max y (-y) ∧ 2 ≤ max y' (-y')) := by
      clear hx hy hab a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 k1 k2 k3 k4 sx
      rw [nrm_def] at h h1
      have p1 : 0 ≤ max x (-x) := by omega
      have p2 : 0 ≤ max y (-y) := by omega
      generalize max x (-x) = X at *
      generalize max y (-y) = Y at *
      generalize max x' (-x') = X' at *
      generalize max y' (-y') = Y' at *
      rcases h6 with h6 | h6 | h6 <;> omega
    exact ⟨(cls_congr (by omega) (by omega) (sg_shift hx (by omega) sx) (sg_shift hy (by omega) sy) (by omega) k4).symm, k1, by omega⟩

/-! ### time -/

/-- rows -4, ..., 10 are enough -/
def norT (T : Int) : Int := if T < -4 then -4 else if T ≤ 10 then T else 9 + (T + 1) % 2

theorem norT_spec (T : Int) : (T < -4 ∧ norT T = -4) ∨ (-4 ≤ T ∧ T ≤ 10 ∧ norT T = T) ∨ (10 < T ∧ norT T = 9 + (T + 1) % 2) := by
  unfold norT; split
  · exact Or.inl ⟨by assumption, rfl⟩
  · split
    · exact Or.inr (Or.inl ⟨by omega, by omega, rfl⟩)
    · exact Or.inr (Or.inr ⟨by omega, rfl⟩)

theorem norT_bd (T : Int) : -4 ≤ norT T ∧ norT T ≤ 10 := by rcases norT_spec T with h | h | h <;> omega

theorem row_le {T : Int} (h : T ≤ 8) : row T = (max T (-3) + 3).toNat := by unfold row; rw [ite_eq_left h]
theorem row_gt {T : Int} (h : 8 < T) : row T = (10 + (T + 1) % 2).toNat := by unfold row; rw [ite_eq_right (by omega)]

theorem norT_same (T : Int) {j : Int} (hj : -2 ≤ j ∧ j ≤ 1) :
    row (norT T + j) = row (T + j) ∧ hh (norT T + j) - hh (norT T) = hh (T + j) - hh T := by
  rcases norT_spec T with ⟨h, e⟩ | ⟨-, -, e⟩ | ⟨h, e⟩
  · rw [e, row_le (by omega), row_le (by omega)]; unfold hh; constructor <;> omega
  · rw [e]; exact ⟨rfl, rfl⟩
  · rw [e]
    constructor
    · rw [row_gt (T := T + j) (by omega)]
      by_cases c : 9 + (T + 1) % 2 + j ≤ 8
      · rw [row_le c]; omega
      · rw [row_gt (by omega)]; omega
    · unfold hh; omega

theorem zw_same (T : Int) (i : Nat) : zw (norT T) i = zw T i := by
  unfold zw
  rcases norT_spec T with ⟨h, e⟩ | ⟨-, -, e⟩ | ⟨h, e⟩
  · have : hh (norT T) = hh T := by rw [e]; unfold hh; omega
    rw [this]
  · rw [e]
  · have h1 : ¬ (-6 ≤ hh T ∧ hh T ≤ 0) := by unfold hh; omega
    have h2 : ¬ (-6 ≤ hh (norT T) ∧ hh (norT T) ≤ 0) := by rw [e]; unfold hh; omega
    simp only [h1, h2, ite_false]

end QBlack
