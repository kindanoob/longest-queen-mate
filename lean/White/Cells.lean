import White.CellSound
namespace QMate

theorem lost_board {g : Geo} {w1 w2 c1 c2 : Int} (hbox : Box w1 w2 c1 c2) (r : g.r < 9 ∧ g.u < 9 ∧ g.l < 9 ∧ g.d < 9)
    (h : mem (okM g) w1 w2 c1 c2 = true) :
    baseP w1 w2 c1 c2 = true ∧ onRP g.r w1 w2 c1 c2 = true ∧ onUP g.u w1 w2 c1 c2 = true ∧ onLP g.l w1 w2 c1 c2 = true ∧ onDP g.d w1 w2 c1 c2 = true := by
  unfold okM baseM onRM onUM onLM onDM at h
  rw [mem_and, mem_and, mem_and, mem_and, tab_get _ r.1, tab_get _ r.2.1, tab_get _ r.2.2.1, tab_get _ r.2.2.2,
    mem_mk _ hbox, mem_mk _ hbox, mem_mk _ hbox, mem_mk _ hbox, mem_mk _ hbox] at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- the queen can run from c in direction i to a square of L, over free squares -/
theorem ray_mem {i : Nat} (hi : i < 8) {L fo : Nat} {w1 w2 : Int} : ∀ {j : Nat} {c1 c2 : Int}, Box w1 w2 c1 c2 →
    mem (ray i L fo j) w1 w2 c1 c2 = true → ∃ t : Nat, 0 < t ∧ Box w1 w2 (c1 + t * D1 i) (c2 + t * D2 i) ∧
      mem L w1 w2 (c1 + t * D1 i) (c2 + t * D2 i) = true ∧
      ∀ s : Nat, 0 < s → s < t → mem fo w1 w2 (c1 + s * D1 i) (c2 + s * D2 i) = true ∧ Box w1 w2 (c1 + s * D1 i) (c2 + s * D2 i)
  | 0, _, _, _, h => by rw [ray, mem_zero] at h; exact absurd h (by simp)
  | j+1, c1, c2, hb, h => by
    unfold ray cinM at h
    rw [mem_and, tab_get _ hi, mem_mk _ hb, Bool.and_eq_true] at h
    obtain ⟨h, hc⟩ := h
    unfold cinP at hc; simp only [decide_eq_true_eq] at hc
    have hb' : Box w1 w2 (c1 + D1 i) (c2 + D2 i) := by unfold Box at *; omega
    rw [mem_shi _ _ hb hb' (by omega), mem_or, mem_and, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h, hf⟩
    · refine ⟨1, by omega, by simpa using hb', by simpa using h, fun s a b => by omega⟩
    · obtain ⟨t, t0, hB, hL, hs⟩ := ray_mem hi hb' h
      have e : ∀ s : Nat, ∀ x d : Int, x + d + s * d = x + ((s + 1 : Nat) : Int) * d := by
        intro s x d; rw [Int.natCast_add, Int.add_mul]; omega
      rw [e, e] at hB hL
      refine ⟨t+1, by omega, hB, hL, fun s a b => ?_⟩
      by_cases h1 : s = 1
      · subst h1; exact ⟨by simpa using hf, by simpa using hb'⟩
      · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
        have := hs s' (by omega) (by omega)
        rw [e, e] at this; exact this

/-- the real queen (on q, in cell c) runs along with its cell -/
theorem run_real {i : Nat} {c1 c2 q1 q2 : Int} {t : Nat} {w1 w2 : Int} (h1 : clamp q1 = c1) (h2 : clamp q2 = c2) (t0 : 0 < t)
    (hB : Box w1 w2 (c1 + t * D1 i) (c2 + t * D2 i)) (hs : staP i w1 w2 c1 c2 = true) :
    ∃ T : Nat, 0 < T ∧ clamp (q1 + T * D1 i) = c1 + t * D1 i ∧ clamp (q2 + T * D2 i) = c2 + t * D2 i ∧
      (D1 i ≠ 0 → q1 + T * D1 i = c1 + t * D1 i) ∧ (D2 i ≠ 0 → q2 + T * D2 i = c2 + t * D2 i) ∧
      ∀ j : Nat, 0 < j → j < T → (∃ s : Nat, 0 < s ∧ s < t ∧ q1 + j * D1 i = c1 + s * D1 i ∧ q2 + j * D2 i = c2 + s * D2 i) ∨
        8 ≤ q1 + j * D1 i ∨ q1 + j * D1 i ≤ -8 ∨ 8 ≤ q2 + j * D2 i ∨ q2 + j * D2 i ≤ -8 := by
  unfold staP inn at hs
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  unfold Box at hB
  have hd := D_cases i
  generalize D1 i = d1 at *
  generalize D2 i = d2 at *
  have fin : ∀ T : Nat, (T : Int) * d1 = c1 + t * d1 - q1 ∨ d1 = 0 → (T : Int) * d2 = c2 + t * d2 - q2 ∨ d2 = 0 → t ≤ T →
      ((c1 = q1 ∧ c2 = q2) ∨ (d2 = 0 ∧ (c1 = q1 ∨ c1 = -8 * d1)) ∨ (d1 = 0 ∧ (c2 = q2 ∨ c2 = -8 * d2))) →
    ∃ T : Nat, 0 < T ∧ clamp (q1 + T * d1) = c1 + t * d1 ∧ clamp (q2 + T * d2) = c2 + t * d2 ∧
      (d1 ≠ 0 → q1 + T * d1 = c1 + t * d1) ∧ (d2 ≠ 0 → q2 + T * d2 = c2 + t * d2) ∧
      ∀ j : Nat, 0 < j → j < T → (∃ s : Nat, 0 < s ∧ s < t ∧ q1 + j * d1 = c1 + s * d1 ∧ q2 + j * d2 = c2 + s * d2) ∨
        8 ≤ q1 + j * d1 ∨ q1 + j * d1 ≤ -8 ∨ 8 ≤ q2 + j * d2 ∨ q2 + j * d2 ≤ -8 := by
    intro T e1 e2 e3 e4
    refine ⟨T, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · unfold clamp at *; rcases hd with h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;> omega
    · unfold clamp at *; rcases hd with h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;> omega
    · intro _; omega
    · intro _; omega
    · intro j j0 jT
      by_cases hb : 8 ≤ q1 + j * d1 ∨ q1 + j * d1 ≤ -8 ∨ 8 ≤ q2 + j * d2 ∨ q2 + j * d2 ≤ -8
      · exact Or.inr hb
      · refine Or.inl ⟨j + t - T, ?_, ?_, ?_, ?_⟩ <;>
        · unfold clamp at *; rcases hd with h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;> omega
  unfold clamp at h1 h2
  rcases hd with h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h
  · exact fin (c1 + t - q1).toNat (by omega) (by omega) (by omega) (by omega)
  · exact fin (q1 + t - c1).toNat (by omega) (by omega) (by omega) (by omega)
  · exact fin (c2 + t - q2).toNat (by omega) (by omega) (by omega) (by omega)
  · exact fin (q2 + t - c2).toNat (by omega) (by omega) (by omega) (by omega)
  · exact fin t (by omega) (by omega) (by omega) (by omega)
  · exact fin t (by omega) (by omega) (by omega) (by omega)
  · exact fin t (by omega) (by omega) (by omega) (by omega)
  · exact fin t (by omega) (by omega) (by omega) (by omega)

theorem geo9 {m n : Nat} {b : Sq} {g : Geo} (hg : GeoOK m n b g) : g.r < 9 ∧ g.u < 9 ∧ g.l < 9 ∧ g.d < 9 := by
  unfold GeoOK at hg; omega

/-- what `okM` says about the board -/
theorem ok_board {m n : Nat} {b1 b2 : Int} {g : Geo} (hg : GeoOK m n (b1, b2) g) {w1 w2 c1 c2 : Int}
    (hbox : Box w1 w2 c1 c2) (h : mem (okM g) w1 w2 c1 c2 = true) :
    ¬(c1 = w1 ∧ c2 = w2) ∧ ¬(c1 = 0 ∧ c2 = 0) ∧
      (c1 ≤ m - 1 - b1 ∧ c2 ≤ n - 1 - b2 ∧ -b1 ≤ c1 ∧ -b2 ≤ c2) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := lost_board hbox (geo9 hg) h
  unfold GeoOK at hg; simp only at hg
  obtain ⟨g1, g2, g3, g4⟩ := hg
  unfold onRP at h1; unfold onUP at h2; unfold onLP at h3; unfold onDP at h4
  simp only [decide_eq_true_eq] at h1 h2 h3 h4
  unfold baseP at h0
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h0
  unfold Box at hbox
  exact ⟨h0.1.2, h0.2, by clear h2 h3 h4 g2 g3 g4 h0; omega, by clear h1 h3 h4 g1 g3 g4 h0; omega,
    by clear h1 h2 h4 g1 g2 g4 h0; omega, by clear h1 h2 h3 g1 g2 g3 h0; omega⟩

theorem lostS_ok {g : Geo} {V : Nat → Nat} {w1 w2 c1 c2 : Int} (h : mem (lostS g V) w1 w2 c1 c2 = true) :
    mem (okM g) w1 w2 c1 c2 = true := by
  unfold lostS at h
  rw [mem_and, mem_and] at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1

/-- impossible placements are no legal positions -/
theorem vac_sound {m n : Nat} {b1 b2 : Int} {g : Geo} (_ : OnBoard m n (b1, b2)) (hg : GeoOK m n (b1, b2) g)
    {w1 w2 q1 q2 : Int} (hw : -7 ≤ w1 ∧ w1 ≤ 7 ∧ -7 ≤ w2 ∧ w2 ≤ 7) (h : mem (ofM g) w1 w2 (clamp q1) (clamp q2) = true) :
    ¬Legal m n (b1 + w1, b2 + w2) (b1 + q1, b2 + q2) (b1, b2) := by
  intro hL
  have hc1 := clamp_bd q1
  have hc2 := clamp_bd q2
  have hbox : Box w1 w2 (clamp q1) (clamp q2) := by unfold Box; omega
  obtain ⟨hW, hQ, _, hWQ, hQB, hNear, hSees⟩ := hL
  have r := geo9 hg
  unfold ofM vacM ofRM ofUM ofLM ofDM at h
  rw [mem_or, mem_or, mem_or, mem_or, tab_get _ r.1, tab_get _ r.2.1, tab_get _ r.2.2.1, tab_get _ r.2.2.2,
    mem_mk _ hbox, mem_mk _ hbox, mem_mk _ hbox, mem_mk _ hbox, mem_mk _ hbox] at h
  unfold GeoOK at hg; simp only at hg
  obtain ⟨g1, g2, g3, g4⟩ := hg
  unfold OnBoard at hW hQ; simp only at hW hQ
  simp only [Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h) | h
  · unfold vacP baseP at h
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at h
    rcases h with ((h | h) | h) | h
    · exact hNear (near0_iff.mp h)
    · apply hWQ; rw [Prod.mk.injEq]; unfold clamp at h; omega
    · apply hQB; rw [Prod.mk.injEq]; unfold clamp at h; omega
    · apply hSees
      have := (sees_tr (b1 := b1) (b2 := b2)).mpr (sees_of_att (by omega) (by omega) rfl rfl h)
      simpa using this
  · unfold onRP at h; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
    clear g2 g3 g4; unfold clamp at h; omega
  · unfold onUP at h; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
    clear g1 g3 g4; unfold clamp at h; omega
  · unfold onLP at h; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
    clear g1 g2 g4; unfold clamp at h; omega
  · unfold onDP at h; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
    clear g1 g2 g3; unfold clamp at h; omega

theorem cell_sound {m n k : Nat} {b1 b2 : Int} {g : Geo} {V : Nat → Nat}
    (hb : OnBoard m n (b1, b2)) (hg : GeoOK m n (b1, b2) g)
    (hV : ∀ i, i ≤ 7 → OnBoard m n (b1 + D1 i, b2 + D2 i) → SoundS m n k (b1 + D1 i, b2 + D2 i) (V i)) :
    SoundS m n (k+1) (b1, b2) (cell g V) := by
  intro w1 w2 q1 q2 hw h hL
  have hL0 := hL
  have hc1 := clamp_bd q1
  have hc2 := clamp_bd q2
  have hbox : Box w1 w2 (clamp q1) (clamp q2) := by unfold Box; omega
  obtain ⟨hW, hQ, _, hWQ, hQB, hNear, hSees⟩ := hL
  simp only at hW hQ hWQ hQB hNear hSees h ⊢
  unfold cell at h
  simp only [mem_or, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact absurd hL0 (vac_sound hb hg hw h)
  · -- White's king moves
    unfold kings at h
    obtain ⟨i, hi, h⟩ := mem_join h
    unfold kinM at h
    rw [mem_and, tab_get _ (by omega), mem_mk _ hbox, Bool.and_eq_true] at h
    obtain ⟨h, hk⟩ := h
    unfold kinP at hk; simp only [decide_eq_true_eq] at hk
    have hd := D_bd i
    have hbox' : Box (w1 + D1 i) (w2 + D2 i) (clamp q1) (clamp q2) := by unfold Box; omega
    rw [mem_shi _ _ hbox hbox' (by omega)] at h
    have hl := lost_sound hb hg hV hk hQ h
    obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hl
    refine ⟨(b1 + (w1 + D1 i), b2 + (w2 + D2 i)), (b1 + q1, b2 + q2), Or.inl ⟨rfl, l1, ?_, ?_, l2, l4⟩, l5, l6⟩
    · unfold Near; simp only; omega
    · intro e; rw [Prod.mk.injEq] at e; omega
  · -- the queen moves
    unfold queens at h
    obtain ⟨i, hi, h⟩ := mem_join h
    unfold staM at h
    rw [mem_and, tab_get _ (by omega), mem_mk _ hbox, Bool.and_eq_true] at h
    obtain ⟨h, hst⟩ := h
    obtain ⟨t, t0, hB, hL, hfree⟩ := ray_mem (by omega) hbox h
    obtain ⟨T, T0, e1, e2, e3, e4, hj⟩ := run_real rfl rfl t0 hB hst
    have hd := D_bd i
    obtain ⟨o1, o2, o3⟩ := ok_board hg hB (lostS_ok hL)
    have hQ' : OnBoard m n (b1 + (q1 + T * D1 i), b2 + (q2 + T * D2 i)) := by
      unfold OnBoard at hQ ⊢; simp only at hQ ⊢
      constructor
      · by_cases z : D1 i = 0
        · rw [z]; omega
        · rw [e3 z]; omega
      constructor
      · by_cases z : D1 i = 0
        · rw [z]; omega
        · rw [e3 z]; omega
      constructor
      · by_cases z : D2 i = 0
        · rw [z]; omega
        · rw [e4 z]; omega
      · by_cases z : D2 i = 0
        · rw [z]; omega
        · rw [e4 z]; omega
    have hl := lost_sound hb hg hV hw hQ' (by rw [e1, e2]; exact hL)
    obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hl
    have hdir : Dir (D1 i, D2 i) := by unfold Dir; simp only; omega
    refine ⟨(b1 + w1, b2 + w2), (b1 + (q1 + T * D1 i), b2 + (q2 + T * D2 i)), Or.inr ⟨rfl, hQ', fun e => l2 e.symm, l3, ?_, ?_⟩, l5, l6⟩
    · refine ⟨(D1 i, D2 i), hdir, T, T0, by simp only; omega, by simp only; omega, ?_⟩
      intro j j0 jT hh
      simp only at hh
      rcases hj j j0 jT with ⟨s, s0, st, f1, f2⟩ | hf
      · obtain ⟨o1, _⟩ := ok_board hg (hfree s s0 st).2 (hfree s s0 st).1
        apply o1; omega
      · omega
    · refine ⟨(D1 i, D2 i), hdir, T, T0, by simp only; omega, by simp only; omega, ?_⟩
      intro j j0 jT hh
      simp only at hh
      rcases hj j j0 jT with ⟨s, s0, st, f1, f2⟩ | hf
      · obtain ⟨_, o1, _⟩ := ok_board hg (hfree s s0 st).2 (hfree s s0 st).1
        apply o1; omega
      · omega

end QMate
