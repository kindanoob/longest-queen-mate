import Black.Step
/-! From the finite check to all boards: White's queen moves. -/
namespace QBlack

theorem fine_congr {x y x' y' : Int} (h : 16 ≤ nrm x y) (h' : 16 ≤ nrm x' y')
    (h1 : x = x' ∨ ((x < -7 ∨ 7 < x) ∧ (x' < -7 ∨ 7 < x'))) (h2 : y = y' ∨ ((y < -7 ∨ 7 < y) ∧ (y' < -7 ∨ 7 < y')))
    (h3 : x - y = x' - y' ∨ ((x - y < -8 ∨ 8 < x - y) ∧ (x' - y' < -8 ∨ 8 < x' - y')))
    (h4 : x + y = x' + y' ∨ ((x + y < -8 ∨ 8 < x + y) ∧ (x' + y' < -8 ∨ 8 < x' + y'))) : fine x y = fine x' y' := by
  have e : ¬ nrm x y ≤ 15 := by omega
  have e' : ¬ nrm x' y' ≤ 15 := by omega
  unfold fine
  simp only [e, e', ite_false]
  by_cases c1 : -7 ≤ x ∧ x ≤ 7
  · have d1 : -7 ≤ x' ∧ x' ≤ 7 := by omega
    rw [ite_eq_left c1, ite_eq_left d1]; congr 1; omega
  · have d1 : ¬ (-7 ≤ x' ∧ x' ≤ 7) := by omega
    rw [ite_eq_right c1, ite_eq_right d1]
    by_cases c2 : -7 ≤ y ∧ y ≤ 7
    · have d2 : -7 ≤ y' ∧ y' ≤ 7 := by omega
      rw [ite_eq_left c2, ite_eq_left d2]; congr 1; omega
    · have d2 : ¬ (-7 ≤ y' ∧ y' ≤ 7) := by omega
      rw [ite_eq_right c2, ite_eq_right d2]
      by_cases c3 : -8 ≤ x - y ∧ x - y ≤ 8
      · have d3 : -8 ≤ x' - y' ∧ x' - y' ≤ 8 := by omega
        rw [ite_eq_left c3, ite_eq_left d3]; congr 1; omega
      · have d3 : ¬ (-8 ≤ x' - y' ∧ x' - y' ≤ 8) := by omega
        rw [ite_eq_right c3, ite_eq_right d3]
        by_cases c4 : -8 ≤ x + y ∧ x + y ≤ 8
        · have d4 : -8 ≤ x' + y' ∧ x' + y' ≤ 8 := by omega
          rw [ite_eq_left c4, ite_eq_left d4]; congr 1; omega
        · have d4 : ¬ (-8 ≤ x' + y' ∧ x' + y' ≤ 8) := by omega
          rw [ite_eq_right c4, ite_eq_right d4]

theorem dir_cases {i : Nat} (hi : i ≤ 7) : (DX i = 1 ∧ DY i = 0) ∨ (DX i = 1 ∧ DY i = 1) ∨ (DX i = 0 ∧ DY i = 1) ∨ (DX i = -1 ∧ DY i = 1) ∨
    (DX i = -1 ∧ DY i = 0) ∨ (DX i = -1 ∧ DY i = -1) ∨ (DX i = 0 ∧ DY i = -1) ∨ (DX i = 1 ∧ DY i = -1) := by
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide

/-- after 33 steps a queen that started within 12 no longer changes its class -/
theorem fine_ray {x y t : Int} {i : Nat} (hi : i ≤ 7) (h : nrm x y ≤ 12) (ht : 33 ≤ t) :
    fine (x + t * DX i) (y + t * DY i) = fine (x + 33 * DX i) (y + 33 * DY i) := by
  have h := nrm_le.mp h
  rcases dir_cases hi with e | e | e | e | e | e | e | e <;> rw [e.1, e.2] <;>
    simp only [Int.mul_one, Int.mul_zero, Int.mul_neg] <;>
    exact fine_congr (by rw [nrm_def]; omega) (by rw [nrm_def]; omega) (by omega) (by omega) (by omega) (by omega)

theorem meetG_sub {G : Array Nat} {a b c d : Int} : ∀ (l : List Nat) (s : Nat), mem (meetG G l s) a b c d → mem s a b c d
  | [], _, h => h
  | _ :: fs, _, h => (mem_and (meetG_sub fs _ h)).1

theorem meetG_mem {G : Array Nat} {a b c d : Int} {f : Nat} : ∀ (l : List Nat) (s : Nat), f ∈ l → mem (meetG G l s) a b c d → mem (G.getD f 0) a b c d
  | [], _, hf, _ => by simp at hf
  | g :: fs, s, hf, h => by
    rcases List.mem_cons.mp hf with e | e
    · subst e; exact (mem_and (meetG_sub fs _ h)).2
    · exact meetG_mem fs _ e h

theorem qcls_near {x y : Int} (h : nrm x y ≤ 12) : qcls x y < 625 ∧ ((qcls x y / 25 : Nat) : Int) - 12 = x ∧ ((qcls x y % 25 : Nat) : Int) - 12 = y := by
  have h' := nrm_le.mp h
  unfold qcls; rw [ite_eq_left h]; omega

theorem ray_mem {x y : Int} (h : nrm x y ≤ 12) {i t : Nat} (h1 : 1 ≤ t) (ht : t ≤ 33) :
    fine (x + t * DX i) (y + t * DY i) ∈ ray (qcls x y) i := by
  obtain ⟨-, e1, e2⟩ := qcls_near h
  unfold ray
  rw [List.mem_eraseDups, List.mem_map]
  refine ⟨t - 1, List.mem_range.mpr (by omega), ?_⟩
  have e3 : ((t - 1 : Nat) : Int) + 1 = t := by omega
  rw [e1, e2, e3]

theorem RAY_get {q i : Nat} (hq : q < 625) (hi : i ≤ 7) : RAY.getD (q * 8 + i) [] = ray q i := by
  have := ofFn_get (n := 5000) (fun j => ray (j / 8) (j % 8)) [] (i := q * 8 + i) (by omega)
  have e1 : (q * 8 + i) / 8 = q := by omega
  have e2 : (q * 8 + i) % 8 = i := by omega
  simp only [e1, e2] at this
  exact this

/-- queen within 12, White's king at distance at least 3 -/
theorem near_step {A G : Array Nat} {x y : Int} {i t : Nat} (hq : nrm x y ≤ 12) (hi : i ≤ 7) (ht : 1 ≤ t)
    (h : nearOK A G (qcls x y) = true) {a b c d : Int} (hm : mem (A.getD (qcls x y) 0) a b c d) :
    mem (G.getD (fine (x + t * DX i) (y + t * DY i)) 0) a b c d := by
  unfold nearOK at h
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · have : A.getD (qcls x y) 0 = 0 := by simpa using h
    rw [this] at hm; exact (mem_zero hm).elim
  · have h := List.all_eq_true.mp h i (List.mem_range.mpr (by omega))
    rw [RAY_get (qcls_near hq).1 hi] at h
    have h := subs_mem h hm
    by_cases c : t ≤ 33
    · exact meetG_mem _ _ (ray_mem hq ht c) h
    · have := ray_mem hq (i := i) (t := 33) (by omega) (by omega)
      rw [fine_ray hi hq (by omega)]
      exact meetG_mem _ _ this h

/-- queen within 12, White's king at distance 2 may stop it -/
theorem nearW_step {A G : Array Nat} {wx wy x y : Int} {i t : Nat} (hq : nrm x y ≤ 12) (hi : i ≤ 7) (ht : 1 ≤ t)
    (hb : ∀ j : Int, 1 ≤ j → j ≤ t → ¬ (wx = x + j * DX i ∧ wy = y + j * DY i))
    (h : nearW A G wx wy (qcls x y) = true) {a b c d : Int} (hm : mem (A.getD (qcls x y) 0) a b c d) :
    mem (G.getD (fine (x + t * DX i) (y + t * DY i)) 0) a b c d := by
  obtain ⟨-, e1, e2⟩ := qcls_near hq
  unfold nearW at h
  simp only [e1, e2] at h
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · have : A.getD (qcls x y) 0 = 0 := by simpa using h
    rw [this] at hm; exact (mem_zero hm).elim
  · have h := List.all_eq_true.mp h i (List.mem_range.mpr (by omega))
    have key : ∀ s : Nat, 1 ≤ s → s ≤ 33 → s ≤ t → mem (G.getD (fine (x + s * DX i) (y + s * DY i)) 0) a b c d := by
      intro s h1 h2 h3
      have h := List.all_eq_true.mp h (s - 1) (List.mem_range.mpr (by omega))
      have e3 : ((s - 1 : Nat) : Int) + 1 = s := by omega
      rw [e3] at h
      rcases Bool.or_eq_true _ _ ▸ h with h | h
      · have h := of_decide_eq_true h
        exact (hb _ h.2.2.1 (by omega) ⟨by omega, by omega⟩).elim
      · exact subs_mem h hm
    by_cases c : t ≤ 33
    · exact key t ht c (Nat.le_refl t)
    · rw [fine_ray hi hq (by omega)]
      exact key 33 (by omega) (by omega) (by omega)

/-- a far queen -/
theorem far_step {A G : Array Nat} {wx wy x y : Int} {i t : Nat} (hq : 13 ≤ nrm x y) (hi : i ≤ 7) (ht : 1 ≤ t)
    (hb : nrm (x + t * DX i) (y + t * DY i) ≤ 6 → ¬ (x + t * DX i = wx ∧ y + t * DY i = wy))
    (h : farOK A G wx wy = true) {a b c d : Int} (hm : mem (A.getD (qcls x y) 0) a b c d) :
    mem (G.getD (fine (x + t * DX i) (y + t * DY i)) 0) a b c d := by
  unfold farOK at h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have hc : 625 ≤ qcls x y ∧ qcls x y < 678 := by
    unfold qcls; rw [ite_eq_right (by omega)]
    repeat' split
    all_goals omega
  have hf := fine_lt (x + t * DX i) (y + t * DY i)
  generalize hx1 : x + t * DX i = x1 at *
  generalize hy1 : y + t * DY i = y1 at *
  cases hw : wideF (fine x1 y1) with
  | true =>
    have h1 := List.all_eq_true.mp h1 (qcls x y - 625) (List.mem_range.mpr (by omega))
    have e : 625 + (qcls x y - 625) = qcls x y := by omega
    rw [e] at h1
    exact meetG_mem _ _ (List.mem_filter.mpr ⟨List.mem_range.mpr hf, hw⟩) (subs_mem h1 hm)
  | false =>
    have h2 := List.all_eq_true.mp h2 (fine x1 y1) (List.mem_filter.mpr ⟨List.mem_range.mpr hf, by rw [hw]; rfl⟩)
    unfold wideF at hw
    obtain ⟨w1, w2⟩ := Bool.or_eq_false_iff.mp hw
    have w1 := of_decide_eq_false w1
    have w2 := of_decide_eq_false w2
    have hn : nrm x1 y1 ≤ 15 := by
      apply Int.not_lt.mp; intro hn
      apply w1
      unfold fine; rw [ite_eq_right (by omega)]
      repeat' split
      all_goals omega
    rw [rep_in hn] at h2 w2
    simp only at h2 w2
    have hn6 : nrm x1 y1 ≤ 6 := by rw [nrm_def]; omega
    have hb := hb hn6
    rcases Bool.or_eq_true _ _ ▸ h2 with h2 | h2
    · exact (hb (of_decide_eq_true h2)).elim
    · obtain ⟨h2, r4⟩ := Bool.and_eq_true_iff.mp h2
      obtain ⟨h2, r3⟩ := Bool.and_eq_true_iff.mp h2
      obtain ⟨r1, r2⟩ := Bool.and_eq_true_iff.mp h2
      have hq' : ¬ nrm x y ≤ 12 := by omega
      have hq2 : ¬ (-12 ≤ x ∧ x ≤ 12 ∧ -12 ≤ y ∧ y ≤ 12) := fun c => hq' (nrm_le.mpr c)
      have line : (x = x1 ∧ qcls x y = (631 + x1).toNat) ∨ (y = y1 ∧ qcls x y = (644 + y1).toNat) ∨
          (x - y = x1 - y1 ∧ qcls x y = (657 + (x1 - y1)).toNat) ∨ (x + y = x1 + y1 ∧ qcls x y = (670 + (x1 + y1)).toNat) := by
        have l : x = x1 ∨ y = y1 ∨ x - y = x1 - y1 ∨ x + y = x1 + y1 := by
          rcases dir_cases hi with e | e | e | e | e | e | e | e <;> rw [e.1] at hx1 <;> rw [e.2] at hy1 <;>
            simp only [Int.mul_one, Int.mul_zero, Int.mul_neg] at hx1 hy1 <;> omega
        unfold qcls
        rw [ite_eq_right hq']
        rcases l with l | l | l | l
        · exact Or.inl ⟨l, by rw [ite_eq_left (by omega), l]⟩
        · exact Or.inr (Or.inl ⟨l, by rw [ite_eq_right (by omega), ite_eq_left (by omega), l]⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨l, by rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), l]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨l, by rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), l]⟩))
      rcases line with l | l | l | l
      · rw [l.2] at hm; exact subs_mem r1 hm
      · rw [l.2] at hm; exact subs_mem r2 hm
      · rw [l.2] at hm; exact subs_mem r3 hm
      · rw [l.2] at hm; exact subs_mem r4 hm

/-- a queen move leaves Black with a good answer -/
theorem queen_step {S : Tab} {T0 wx wy x y : Int} {i t : Nat} (hi : i ≤ 7) (ht : 1 ≤ t)
    (hb : ∀ j : Int, 1 ≤ j → j ≤ t → ¬ (wx = x + j * DX i ∧ wy = y + j * DY i))
    (h : queenOK S (allG S (norT T0) (nor wx wy).1 (nor wx wy).2) (norT T0) (nor wx wy).1 (nor wx wy).2 = true)
    {a b c d : Int} (hm : mem (get S (row T0) (cls wx wy) (qcls x y)) a b c d) :
    mem (gset S T0 wx wy (x + t * DX i) (y + t * DY i)) a b c d := by
  have t1 := (norT_same T0 (j := 0) (by omega)).1
  have c1 := (nor_same wx wy (a := 0) (b := 0) (by omega)).1
  simp only [Int.add_zero, Int.sub_zero] at t1 c1
  unfold queenOK at h
  rw [t1, c1] at h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  unfold get at hm
  rw [← allG_fine]
  by_cases hq : nrm x y ≤ 12
  · split at h2
    · rename_i hw
      have hn := nor_bd wx wy
      have e := nor_eq (x := wx) (y := wy) (by omega)
      have h2 := List.all_eq_true.mp h2 (qcls x y) (List.mem_range.mpr (qcls_near hq).1)
      refine nearW_step hq hi ht ?_ h2 hm
      rw [e]; exact hb
    · have h2 := List.all_eq_true.mp h2 (qcls x y) (List.mem_range.mpr (qcls_near hq).1)
      exact near_step hq hi ht h2 hm
  · refine far_step (by omega) hi ht ?_ h1 hm
    intro h6 e6
    have hn := nor_bd wx wy
    have e := nor_eq (x := wx) (y := wy) (by
      apply Int.not_lt.mp; intro c
      have := hn.2 (by omega)
      rw [e6.1, e6.2] at h6; omega)
    rw [e] at e6
    exact hb t (by omega) (by omega) ⟨e6.1.symm, e6.2.symm⟩

end QBlack
