import White.Table
namespace QMate

theorem SoundS.mono {m n k l : Nat} {b : Sq} {S : Nat} (h : SoundS m n k b S) (hk : k ≤ l) : SoundS m n l b S :=
  fun w1 w2 q1 q2 a b' c => (h w1 w2 q1 q2 a b' c).mono hk

theorem SoundS.sub {m n k : Nat} {b : Sq} {S T : Nat} (h : SoundS m n k b S)
    (hs : ∀ a1 a2 c1 c2, Box a1 a2 c1 c2 → mem T a1 a2 c1 c2 = true → mem S a1 a2 c1 c2 = true) : SoundS m n k b T := by
  intro w1 w2 q1 q2 a b' c
  have h1 := clamp_bd q1
  have h2 := clamp_bd q2
  exact h w1 w2 q1 q2 a (hs _ _ _ _ (by unfold Box; omega) b') c

/-- T is contained in S -/
def subs (T S : Nat) : Bool := (T ||| S) == S
theorem subs_mem {T S : Nat} (h : subs T S = true) {a b c d : Int} (hm : mem T a b c d = true) : mem S a b c d = true := by
  unfold subs at h
  have h := eq_of_beq h
  rw [← h, mem_or, hm]; rfl

theorem SoundS.or {m n k : Nat} {b : Sq} {S T : Nat} (h1 : SoundS m n k b S) (h2 : SoundS m n k b T) : SoundS m n k b (S ||| T) := by
  intro w1 w2 q1 q2 a b' c
  rw [mem_or, Bool.or_eq_true] at b'
  rcases b' with b' | b'
  · exact h1 w1 w2 q1 q2 a b' c
  · exact h2 w1 w2 q1 q2 a b' c

theorem SoundS.zero {m n k : Nat} {b : Sq} : SoundS m n k b 0 := by
  intro w1 w2 q1 q2 _ b' _; rw [mem_zero] at b'; exact absurd b' (by simp)

/-- the table of layer k is right about every board with sides at least 8 -/
def Good (E : Edge) (L : Tab) (k : Nat) : Prop :=
  ∀ r u l d : Nat, 8 ≤ l + r + 1 → 8 ≤ d + u + 1 → SoundS (l + r + 1) (d + u + 1) k ((l : Int), (d : Int)) (look E L k r u l d)

theorem mem_full {a b c d : Int} (h : Box a b c d) : mem full a b c d = true := by unfold full; rw [mem_mk _ h]

theorem meetL_mem : ∀ {xs : List Nat} {a b c d : Int}, mem (meetL xs) a b c d = true → ∀ x ∈ xs, mem x a b c d = true
  | [], _, _, _, _, _, _, hx => by simp at hx
  | [y], _, _, _, _, h, x, hx => by simp at hx; subst hx; exact h
  | y :: z :: xs, _, _, _, _, h, x, hx => by
    rw [meetL, mem_and, Bool.and_eq_true] at h
    · rcases List.mem_cons.mp hx with e | e
      · subst e; exact h.1
      · exact meetL_mem h.2 x e
    · intro e; simp at e

theorem code_code (k v : Nat) : code k (code k v) = code k v := by unfold code; omega

/-- the options contain the distance after the move -/
theorem opt_code {k v v' : Nat} {t : Int} (ht : -1 ≤ t ∧ t ≤ 1) (hv : (v' : Int) = v - t) :
    ∃ o ∈ opt k (code (k+1) v) t, code k o = code k v' := by
  have hc : cap k ≤ cap (k+1) ∧ cap (k+1) ≤ cap k + 1 := by unfold cap; omega
  unfold opt
  by_cases h1 : code (k+1) v ≤ cap (k+1)
  · rw [if_pos h1]
    have : code (k+1) v = v := by unfold code at *; omega
    exact ⟨_, List.mem_singleton.mpr rfl, by rw [this, ← hv]; simp⟩
  · rw [if_neg h1]
    have hv1 : cap (k+1) < v := by unfold code at h1; omega
    split
    · rename_i h2
      by_cases h3 : v' = cap k
      · exact ⟨cap k, by simp, by rw [h3]⟩
      · exact ⟨cap k + 1, by simp, by unfold code; omega⟩
    · rename_i h2
      exact ⟨cap k + 1, by simp, by unfold code; omega⟩

theorem look_code (E : Edge) (L : Tab) {k r u l d r' u' l' d' : Nat} (h1 : code k r = code k r') (h2 : code k u = code k u')
    (h3 : code k l = code k l') (h4 : code k d = code k d') : look E L k r u l d = look E L k r' u' l' d' := by
  unfold look; rw [h1, h2, h3, h4]

theorem nextS_mem {E : Edge} {L : Tab} {k r u l d i : Nat} {r' u' l' d' : Nat} (hr : (r' : Int) = r - D1 i) (hu : (u' : Int) = u - D2 i)
    (hl : (l' : Int) = l + D1 i) (hd : (d' : Int) = d + D2 i) {a1 a2 a3 a4 : Int}
    (h : mem (nextS E L k (code (k+1) r) (code (k+1) u) (code (k+1) l) (code (k+1) d) i) a1 a2 a3 a4 = true) :
    mem (look E L k r' u' l' d') a1 a2 a3 a4 = true := by
  have hD := D_bd i
  obtain ⟨o1, m1, e1⟩ := opt_code (k := k) (v := r) (v' := r') (t := D1 i) hD.1 hr
  obtain ⟨o2, m2, e2⟩ := opt_code (k := k) (v := u) (v' := u') (t := D2 i) hD.2.1 hu
  obtain ⟨o3, m3, e3⟩ := opt_code (k := k) (v := l) (v' := l') (t := -D1 i) (by omega) (by omega)
  obtain ⟨o4, m4, e4⟩ := opt_code (k := k) (v := d) (v' := d') (t := -D2 i) (by omega) (by omega)
  rw [← look_code E L e1 e2 e3 e4]
  unfold nextS at h
  apply meetL_mem h
  simp only [List.mem_flatMap, List.mem_map]
  exact ⟨o1, m1, o2, m2, o3, m3, o4, m4, rfl⟩

/-- one cell of the next layer -/
theorem cellAt_sound {E : Edge} {L : Tab} {k : Nat} (hG : Good E L k) {r u l d : Nat} (hm : 8 ≤ l + r + 1) (hn : 8 ≤ d + u + 1) :
    SoundS (l + r + 1) (d + u + 1) (k+1) ((l : Int), (d : Int))
      (cellAt E L k (code (k+1) r) (code (k+1) u) (code (k+1) l) (code (k+1) d)) := by
  have hc : 8 ≤ cap (k+1) := by unfold cap; omega
  unfold cellAt
  rw [if_neg (by unfold code; omega)]
  have hb : OnBoard (l + r + 1) (d + u + 1) ((l : Int), (d : Int)) := by unfold OnBoard; simp only; omega
  have hg : GeoOK (l + r + 1) (d + u + 1) ((l : Int), (d : Int))
      ⟨min 8 (code (k+1) r), min 8 (code (k+1) u), min 8 (code (k+1) l), min 8 (code (k+1) d)⟩ := by
    unfold GeoOK code; simp only
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  refine cell_sound hb hg ?_
  intro i _ hon
  unfold OnBoard at hon; simp only at hon
  have e1 : (((l : Int) + D1 i).toNat : Int) = l + D1 i := Int.toNat_of_nonneg hon.1
  have e2 : (((d : Int) + D2 i).toNat : Int) = d + D2 i := Int.toNat_of_nonneg hon.2.2.1
  have e3 : (((r : Int) - D1 i).toNat : Int) = r - D1 i := Int.toNat_of_nonneg (by omega)
  have e4 : (((u : Int) - D2 i).toNat : Int) = u - D2 i := Int.toNat_of_nonneg (by omega)
  have h1 : ((l : Int) + D1 i).toNat + ((r : Int) - D1 i).toNat + 1 = l + r + 1 := by omega
  have h2 : ((d : Int) + D2 i).toNat + ((u : Int) - D2 i).toNat + 1 = d + u + 1 := by omega
  have := hG ((r : Int) - D1 i).toNat ((u : Int) - D2 i).toNat ((l : Int) + D1 i).toNat ((d : Int) + D2 i).toNat (by omega) (by omega)
  rw [h1, h2, e1, e2] at this
  exact this.sub (fun a1 a2 c1 c2 _ hm => nextS_mem e3 e4 e1 e2 hm)

theorem layer0_sound {E : Edge} : Good E layer0 0 := by
  intro r u l d hm hn
  unfold look
  rw [layer0_get] <;> try (unfold code; omega)
  have hb : OnBoard (l + r + 1) (d + u + 1) ((l : Int), (d : Int)) := by unfold OnBoard; simp only; omega
  have hc : 8 ≤ cap 0 := by unfold cap; omega
  have hg : GeoOK (l + r + 1) (d + u + 1) ((l : Int), (d : Int)) ⟨min 8 (code 0 r), min 8 (code 0 u), min 8 (code 0 l), min 8 (code 0 d)⟩ := by
    unfold GeoOK code; simp only
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  intro w1 w2 q1 q2 hw h hL
  exact absurd hL (vac_sound hb hg hw h)

end QMate
