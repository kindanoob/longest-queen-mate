import Black.Check
/-! Sets of codes: membership, shifts, walls. -/
namespace QBlack

theorem testBit_mkN (f : Nat → Bool) (n i : Nat) : (mkN f n).testBit i = (decide (i < n) && f i) := by
  induction n with
  | zero => simp [mkN]
  | succ n ih =>
    rw [mkN, Nat.testBit_or, ih]
    by_cases h : i = n
    · subst h
      by_cases hf : f i <;> simp [hf, Nat.testBit_shiftLeft]
    · have h1 : (if f n then 1 <<< n else 0).testBit i = false := by
        by_cases hf : f n
        · simp only [hf, ite_true, Nat.testBit_shiftLeft]
          by_cases h2 : i ≥ n
          · have h3 : i - n ≠ 0 := by omega
            have : Nat.testBit 1 (i - n) = false := by
              obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h3
              rw [hk, Nat.succ_eq_add_one, Nat.testBit_succ]; simp
            simp [this]
          · simp [h2]
        · simp [hf]
      rw [h1]
      have : (i < n + 1) = (i < n) := by apply propext; omega
      simp [this]

theorem ofFn_get {α : Type} (f : Nat → α) (d : α) {n i : Nat} (h : i < n) : (Array.ofFn (n := n) fun r => f r.1).getD i d = f i := by
  simp [Array.getD, h]

/-- code of a (shifted) distance -/
def cod (a : Int) : Nat := (min 7 a).toNat

def cix (a b c d : Int) : Nat := cod a + 8 * cod b + 64 * cod c + 512 * cod d

/-- the wall distances (a,b,c,d), counted from hh T, are in S -/
def mem (S : Nat) (a b c d : Int) : Prop := 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ S.testBit (cix a b c d) = true

theorem cod_le (a : Int) : cod a ≤ 7 := by unfold cod; omega
theorem cix_lt (a b c d : Int) : cix a b c d < 4096 := by
  have := cod_le a; have := cod_le b; have := cod_le c; have := cod_le d
  unfold cix; omega

theorem dig0 (a b c d : Int) : dig 0 (cix a b c d) = cod a := by
  have := cod_le a; have := cod_le b; have := cod_le c; have := cod_le d
  show cix a b c d / 1 % 8 = cod a
  unfold cix; omega
theorem dig1 (a b c d : Int) : dig 1 (cix a b c d) = cod b := by
  have := cod_le a; have := cod_le b; have := cod_le c; have := cod_le d
  show cix a b c d / 8 % 8 = cod b
  unfold cix; omega
theorem dig2 (a b c d : Int) : dig 2 (cix a b c d) = cod c := by
  have := cod_le a; have := cod_le b; have := cod_le c; have := cod_le d
  show cix a b c d / 64 % 8 = cod c
  unfold cix; omega
theorem dig3 (a b c d : Int) : dig 3 (cix a b c d) = cod d := by
  have := cod_le a; have := cod_le b; have := cod_le c; have := cod_le d
  show cix a b c d / 512 % 8 = cod d
  unfold cix; omega

theorem mem_zero {a b c d : Int} (h : mem 0 a b c d) : False := by
  have := h.2.2.2.2; simp at this

theorem mem_or {S T : Nat} {a b c d : Int} (h : mem (S ||| T) a b c d) : mem S a b c d ∨ mem T a b c d := by
  obtain ⟨h1, h2, h3, h4, h⟩ := h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inl ⟨h1, h2, h3, h4, h⟩
  · exact Or.inr ⟨h1, h2, h3, h4, h⟩

theorem mem_and {S T : Nat} {a b c d : Int} (h : mem (S &&& T) a b c d) : mem S a b c d ∧ mem T a b c d := by
  obtain ⟨h1, h2, h3, h4, h⟩ := h
  rw [Nat.testBit_and, Bool.and_eq_true] at h
  exact ⟨⟨h1, h2, h3, h4, h.1⟩, ⟨h1, h2, h3, h4, h.2⟩⟩

theorem mem_join {f : Nat → Nat} {n : Nat} {a b c d : Int} (h : mem (join f n) a b c d) : ∃ i, i ≤ n ∧ mem (f i) a b c d := by
  induction n with
  | zero => exact ⟨0, by omega, h⟩
  | succ n ih =>
    rcases mem_or h with h | h
    · obtain ⟨i, hi, h⟩ := ih h; exact ⟨i, by omega, h⟩
    · exact ⟨n+1, by omega, h⟩

theorem mem_meet {f : Nat → Nat} {n : Nat} {a b c d : Int} (h : mem (meet f n) a b c d) : ∀ i, i ≤ n → mem (f i) a b c d := by
  induction n with
  | zero => intro i hi; have : i = 0 := by omega
            subst this; exact h
  | succ n ih =>
    have h := mem_and h
    intro i hi
    by_cases e : i = n+1
    · subst e; exact h.2
    · exact ih h.1 i (by omega)

theorem subs_mem {S T : Nat} (h : subs S T = true) {a b c d : Int} (hm : mem S a b c d) : mem T a b c d := by
  unfold subs at h
  rw [beq_iff_eq] at h
  rw [← h] at hm
  exact (mem_and hm).2

theorem E7_get {i : Nat} (hi : i < 4) : E7.getD i 0 = mkN (fun c => dig i c == 7) 4096 :=
  ofFn_get (fun i => mkN (fun c => dig i c == 7) 4096) 0 hi
theorem N7_get {i : Nat} (hi : i < 4) : N7.getD i 0 = mkN (fun c => dig i c != 7) 4096 :=
  ofFn_get (fun i => mkN (fun c => dig i c != 7) 4096) 0 hi
theorem N0_get {i : Nat} (hi : i < 4) : N0.getD i 0 = mkN (fun c => dig i c != 0) 4096 :=
  ofFn_get (fun i => mkN (fun c => dig i c != 0) 4096) 0 hi

/-- bits of `up` and `dn` at an index below 4096 -/
theorem up_bit {i S x : Nat} (hi : i < 4) (hx : x < 4096) (h : (up i S).testBit x = true) :
    (dig i x ≠ 7 ∧ S.testBit (x + 8 ^ i) = true) ∨ (dig i x = 7 ∧ S.testBit x = true) := by
  unfold up at h
  rw [E7_get hi, N7_get hi] at h
  simp only [Nat.testBit_or, Nat.testBit_and, testBit_mkN, Nat.testBit_shiftRight, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, bne_iff_ne] at h
  rcases h with ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩
  · exact Or.inl ⟨h2, by rw [Nat.add_comm]; exact h1⟩
  · exact Or.inr ⟨h2, h1⟩

theorem dn_bit {i S x : Nat} (hi : i < 4) (hx : x < 4096) (h : (dn i S).testBit x = true) :
    dig i x ≠ 0 ∧ S.testBit (x - 8 ^ i) = true ∧ (dig i x = 7 → S.testBit x = true) := by
  unfold dn at h
  rw [N0_get hi, N7_get hi] at h
  simp only [Nat.testBit_or, Nat.testBit_and, testBit_mkN, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    bne_iff_ne] at h
  obtain ⟨⟨⟨_, h1⟩, _, h2⟩, h3⟩ := h
  refine ⟨h2, h1, fun h7 => ?_⟩
  rcases h3 with h3 | h3
  · exact h3
  · exact absurd h7 h3.2

theorem up0 {S : Nat} {a b c d : Int} (h : mem (up 0 S) a b c d) : mem S (a + 1) b c d := by
  obtain ⟨h1, h2, h3, h4, h⟩ := h
  refine ⟨by omega, h2, h3, h4, ?_⟩
  rcases up_bit (by omega) (cix_lt a b c d) h with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [dig0] at e
  · have : cix (a + 1) b c d = cix a b c d + 8 ^ 0 := by unfold cix cod at *; omega
    rw [this]; exact h
  · have : cix (a + 1) b c d = cix a b c d := by unfold cix cod at *; omega
    rw [this]; exact h
theorem up1 {S : Nat} {a b c d : Int} (h : mem (up 1 S) a b c d) : mem S a (b + 1) c d := by
  obtain ⟨h1, h2, h3, h4, h⟩ := h
  refine ⟨h1, by omega, h3, h4, ?_⟩
  rcases up_bit (by omega) (cix_lt a b c d) h with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [dig1] at e
  · have : cix a (b + 1) c d = cix a b c d + 8 ^ 1 := by show _ = _ + 8; unfold cix cod at *; omega
    rw [this]; exact h
  · have : cix a (b + 1) c d = cix a b c d := by unfold cix cod at *; omega
    rw [this]; exact h
theorem up2 {S : Nat} {a b c d : Int} (h : mem (up 2 S) a b c d) : mem S a b (c + 1) d := by
  obtain ⟨h1, h2, h3, h4, h⟩ := h
  refine ⟨h1, h2, by omega, h4, ?_⟩
  rcases up_bit (by omega) (cix_lt a b c d) h with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [dig2] at e
  · have : cix a b (c + 1) d = cix a b c d + 8 ^ 2 := by show _ = _ + 64; unfold cix cod at *; omega
    rw [this]; exact h
  · have : cix a b (c + 1) d = cix a b c d := by unfold cix cod at *; omega
    rw [this]; exact h
theorem up3 {S : Nat} {a b c d : Int} (h : mem (up 3 S) a b c d) : mem S a b c (d + 1) := by
  obtain ⟨h1, h2, h3, h4, h⟩ := h
  refine ⟨h1, h2, h3, by omega, ?_⟩
  rcases up_bit (by omega) (cix_lt a b c d) h with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [dig3] at e
  · have : cix a b c (d + 1) = cix a b c d + 8 ^ 3 := by show _ = _ + 512; unfold cix cod at *; omega
    rw [this]; exact h
  · have : cix a b c (d + 1) = cix a b c d := by unfold cix cod at *; omega
    rw [this]; exact h

theorem dn0 {S : Nat} {a b c d : Int} (h : mem (dn 0 S) a b c d) : mem S (a - 1) b c d := by
  obtain ⟨h1, h2, h3, h4, h⟩ := h
  obtain ⟨e0, h5, h7⟩ := dn_bit (by omega) (cix_lt a b c d) h
  rw [dig0] at e0 h7
  refine ⟨by unfold cod at e0; omega, h2, h3, h4, ?_⟩
  by_cases h8 : 8 ≤ a
  · have : cix (a - 1) b c d = cix a b c d := by unfold cix cod at *; omega
    rw [this]; exact h7 (by unfold cod; omega)
  · have : cix (a - 1) b c d = cix a b c d - 8 ^ 0 := by unfold cix cod at *; omega
    rw [this]; exact h5
theorem dn1 {S : Nat} {a b c d : Int} (h : mem (dn 1 S) a b c d) : mem S a (b - 1) c d := by
  obtain ⟨h1, h2, h3, h4, h⟩ := h
  obtain ⟨e0, h5, h7⟩ := dn_bit (by omega) (cix_lt a b c d) h
  rw [dig1] at e0 h7
  refine ⟨h1, by unfold cod at e0; omega, h3, h4, ?_⟩
  by_cases h8 : 8 ≤ b
  · have : cix a (b - 1) c d = cix a b c d := by unfold cix cod at *; omega
    rw [this]; exact h7 (by unfold cod; omega)
  · have : cix a (b - 1) c d = cix a b c d - 8 ^ 1 := by show _ = _ - 8; unfold cix cod at *; omega
    rw [this]; exact h5
theorem dn2 {S : Nat} {a b c d : Int} (h : mem (dn 2 S) a b c d) : mem S a b (c - 1) d := by
  obtain ⟨h1, h2, h3, h4, h⟩ := h
  obtain ⟨e0, h5, h7⟩ := dn_bit (by omega) (cix_lt a b c d) h
  rw [dig2] at e0 h7
  refine ⟨h1, h2, by unfold cod at e0; omega, h4, ?_⟩
  by_cases h8 : 8 ≤ c
  · have : cix a b (c - 1) d = cix a b c d := by unfold cix cod at *; omega
    rw [this]; exact h7 (by unfold cod; omega)
  · have : cix a b (c - 1) d = cix a b c d - 8 ^ 2 := by show _ = _ - 64; unfold cix cod at *; omega
    rw [this]; exact h5
theorem dn3 {S : Nat} {a b c d : Int} (h : mem (dn 3 S) a b c d) : mem S a b c (d - 1) := by
  obtain ⟨h1, h2, h3, h4, h⟩ := h
  obtain ⟨e0, h5, h7⟩ := dn_bit (by omega) (cix_lt a b c d) h
  rw [dig3] at e0 h7
  refine ⟨h1, h2, h3, by unfold cod at e0; omega, ?_⟩
  by_cases h8 : 8 ≤ d
  · have : cix a b c (d - 1) = cix a b c d := by unfold cix cod at *; omega
    rw [this]; exact h7 (by unfold cod; omega)
  · have : cix a b c (d - 1) = cix a b c d - 8 ^ 3 := by show _ = _ - 512; unfold cix cod at *; omega
    rw [this]; exact h5

theorem pl0 {s : Int} {S : Nat} {a b c d : Int} (h : mem (pl 0 s S) a b c d) : mem S (a + s) b c d := by
  unfold pl at h
  split at h
  · rename_i e; subst e; simpa using h
  · split at h
    · rename_i e; subst e; exact up0 h
    · split at h
      · rename_i e; subst e; exact dn0 h
      · split at h
        · rename_i e; subst e
          have := up0 (up0 h)
          have e : a + 2 = a + 1 + 1 := by omega
          rw [e]; exact this
        · exact (mem_zero h).elim
theorem pl1 {s : Int} {S : Nat} {a b c d : Int} (h : mem (pl 1 s S) a b c d) : mem S a (b + s) c d := by
  unfold pl at h
  split at h
  · rename_i e; subst e; simpa using h
  · split at h
    · rename_i e; subst e; exact up1 h
    · split at h
      · rename_i e; subst e; exact dn1 h
      · split at h
        · rename_i e; subst e
          have := up1 (up1 h)
          have e : b + 2 = b + 1 + 1 := by omega
          rw [e]; exact this
        · exact (mem_zero h).elim
theorem pl2 {s : Int} {S : Nat} {a b c d : Int} (h : mem (pl 2 s S) a b c d) : mem S a b (c + s) d := by
  unfold pl at h
  split at h
  · rename_i e; subst e; simpa using h
  · split at h
    · rename_i e; subst e; exact up2 h
    · split at h
      · rename_i e; subst e; exact dn2 h
      · split at h
        · rename_i e; subst e
          have := up2 (up2 h)
          have e : c + 2 = c + 1 + 1 := by omega
          rw [e]; exact this
        · exact (mem_zero h).elim
theorem pl3 {s : Int} {S : Nat} {a b c d : Int} (h : mem (pl 3 s S) a b c d) : mem S a b c (d + s) := by
  unfold pl at h
  split at h
  · rename_i e; subst e; simpa using h
  · split at h
    · rename_i e; subst e; exact up3 h
    · split at h
      · rename_i e; subst e; exact dn3 h
      · split at h
        · rename_i e; subst e
          have := up3 (up3 h)
          have e : d + 2 = d + 1 + 1 := by omega
          rw [e]; exact this
        · exact (mem_zero h).elim

theorem pull_mem {s1 s2 s3 s4 : Int} {S : Nat} {a b c d : Int} (h : mem (pull s1 s2 s3 s4 S) a b c d) :
    mem S (a + s1) (b + s2) (c + s3) (d + s4) := pl0 (pl1 (pl2 (pl3 h)))

end QBlack
