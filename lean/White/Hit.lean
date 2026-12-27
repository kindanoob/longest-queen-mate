import White.Reduce
namespace QMate

section
variable {m n s h F : Int} {SP : Prop} {k X Y a b x y : Int}

theorem apart_of {X Y x y : Int} (hf : ¬Far X Y x y) : -6 ≤ X - x ∧ X - x ≤ 6 ∧ -6 ≤ Y - y ∧ Y - y ≤ 6 ∧ ¬(X - x = -6 ∧ Y - y = -6) := by
  unfold Far at hf; omega

/-- where White's king can be at the hand-over -/
theorem cls_w (S : Shape m n s h F SP) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < n)
    (hc : Cls m n s h F SP k X Y a b x y) (hf : ¬Far X Y x y) :
    handW (X - x) (Y - y) = true ∧ ¬((X - x = 6 ∨ X - x = -6) ∧ (Y - y = 6 ∨ Y - y = -6)) := by
  have m8 := S.m8; have mn := S.mn
  have tx := T_bd m8 hx.1 hx.2
  have ty := T_bd (by omega) hy.1 hy.2
  have hw := apart_of hf
  unfold handW; rw [decide_eq_true_eq]
  cases hc with
  | a h1 d => obtain ⟨a1, a2, _⟩ := h1; unfold Apart Corner4 at d; omega
  | l h1 d => obtain ⟨_, a1, a2, _⟩ := h1; unfold Apart Corner4 at d; omega
  | sb h1 d => obtain ⟨_, a1, a2, _⟩ := h1; unfold Apart Corner4 at d; omega
  | hb h1 d => obtain ⟨_, a1, a2, _⟩ := h1; unfold Apart Corner4 at d; omega
  | ly h1 d => obtain ⟨a0, a1, a2⟩ := h1; unfold Apart at d; omega
  | lx h1 d => obtain ⟨a0, a1, a2⟩ := h1; unfold Apart at d; omega
  | ct h1 d => obtain ⟨a0, a1, a2, a3, _⟩ := h1; unfold Apart at d; omega
  | ys h1 d => obtain ⟨a0, a1, a2, a3, a4⟩ := h1; clear a3; unfold Apart at d; omega
  | xs h1 d =>
    obtain ⟨a0, a1, a2, a3⟩ := h1
    have a4 : T n y - 2 ≤ Y ∧ Y ≤ T n y + 2 := by omega
    clear a3; unfold Apart at d; omega
  | yh h1 d => obtain ⟨a0, a1, a2, a3, _⟩ := h1; unfold Apart at d; omega
  | xh h1 d => obtain ⟨a0, a1, a2, a3, _⟩ := h1; unfold Apart at d; omega

/-- every class bounds the distances to the walls, except the distance to the lower wall in a lane -/
theorem cls_rng (S : Shape m n s h F SP) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < n)
    (hc : Cls m n s h F SP k X Y a b x y) (hf : ¬Far X Y x y) :
    (n + s ≤ k + x) ∨ (n - 1 - y + s ≤ k ∧ (n ≤ m + 3 ∨ n - 1 + s ≤ k + x + 5)) ∨
    (n - 1 - y + s + 3 ≤ k ∧ LY m n F k X Y a b x y ∧ Apart X Y x y ∧ Y - y ≤ -5) := by
  have m8 := S.m8; have mn := S.mn
  have tx := T_bd m8 hx.1 hx.2
  have ty := T_bd (by omega) hy.1 hy.2
  have hw := apart_of hf
  have hF : n + s - 3 ≤ F := by have := S.hF; split at this <;> omega
  have hsp : SP → n ≤ m + 2 := by intro sp; have := S.sp.mp sp; omega
  cases hc with
  | a h1 d => obtain ⟨a1, a2, a3, a4⟩ := h1; clear hsp hf; unfold Apart Corner4 at d; omega
  | l h1 d => obtain ⟨_, a1, a2, a3, a4, _⟩ := h1; clear hsp hf; unfold Apart Corner4 at d; omega
  | sb h1 d => obtain ⟨a0, a1, a2, a3, a4, _⟩ := h1; have := hsp a0; clear hsp hf; unfold Apart Corner4 at d; omega
  | hb h1 d => obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h1; have := hsp a0; clear hsp hf; unfold Apart Corner4 at d; omega
  | ly h1 d =>
    have h1' := h1
    have d' := d
    obtain ⟨a0, a1, a2⟩ := h1; unfold Apart at d
    exact Or.inr (Or.inr ⟨by omega, h1', d', by omega⟩)
  | lx h1 d => obtain ⟨a0, a1, a2⟩ := h1; clear hsp hf; unfold Apart at d; omega
  | ct h1 d => obtain ⟨a0, a1, a2, a3, a4, _⟩ := h1; clear hsp hf; unfold Apart at d; omega
  | ys h1 d => obtain ⟨a0, a1, a2, a3, a4⟩ := h1; have := hsp a0; clear a3 hsp hf; unfold Apart at d; omega
  | xs h1 d =>
    obtain ⟨a0, a1, a2, a3⟩ := h1
    have a4 : T n y - 2 ≤ Y ∧ Y ≤ T n y + 2 := by omega
    have := hsp a0
    clear a3 hsp hf; unfold Apart at d; omega
  | yh h1 d => obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h1; have := hsp a0; clear a6 hsp hf; unfold Apart at d; omega
  | xh h1 d => obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h1; have := hsp a0; clear hsp hf; unfold Apart at d; omega
end

/-- a hand-over position inside the range of the check -/
theorem hit_in {E : Edge} {L : Tab} {k δ r u l d : Nat} (hN : chkN E k L = true) (hδ : δ = 0 ∨ 40 ≤ k)
    (hlo : lo k ≤ r ∧ lo k ≤ u ∧ lo k ≤ l ∧ lo k ≤ d) (hr2 : r ≤ 2 * k + 20 ∧ u ≤ 2 * k + 20 ∧ l ≤ 2 * k + 20 ∧ d ≤ 2 * k + 20)
    (hp : pre k r u l d = true) {w1 w2 a b : Int}
    (hS : Shape (((l + δ) + (r + δ) + 1 : Nat) : Int) (((d + δ) + (u + δ) + 1 : Nat) : Int) ((((l + δ) + (r + δ) + 1) / 2 : Nat) : Int)
      ((((d + δ) + (u + δ) + 1 : Nat) : Int) - ((((l + δ) + (r + δ) + 1) / 2 : Nat) : Int)) (F ((l + δ) + (r + δ) + 1) ((d + δ) + (u + δ) + 1))
      (SPs ((l + δ) + (r + δ) + 1) ((d + δ) + (u + δ) + 1)))
    (hc : Cls (((l + δ) + (r + δ) + 1 : Nat) : Int) (((d + δ) + (u + δ) + 1 : Nat) : Int) ((((l + δ) + (r + δ) + 1) / 2 : Nat) : Int)
      ((((d + δ) + (u + δ) + 1 : Nat) : Int) - ((((l + δ) + (r + δ) + 1) / 2 : Nat) : Int)) (F ((l + δ) + (r + δ) + 1) ((d + δ) + (u + δ) + 1))
      (SPs ((l + δ) + (r + δ) + 1) ((d + δ) + (u + δ) + 1)) ((k + 2 * δ : Nat) : Int) (((l + δ : Nat) : Int) + w1) (((d + δ : Nat) : Int) + w2) a b
      ((l + δ : Nat) : Int) ((d + δ : Nat) : Int))
    (hf : ¬Far (((l + δ : Nat) : Int) + w1) (((d + δ : Nat) : Int) + w2) ((l + δ : Nat) : Int) ((d + δ : Nat) : Int)) :
    mem (look E L k r u l d) w1 w2 (clamp (a - ((l + δ : Nat) : Int))) (clamp (b - ((d + δ : Nat) : Int))) = true := by
  have hw := apart_of hf
  have hW := cls_w hS (by omega) (by omega) hc hf
  have ew1 : ((l + δ : Nat) : Int) + w1 - ((l + δ : Nat) : Int) = w1 := by omega
  have ew2 : ((d + δ : Nat) : Int) + w2 - ((d + δ : Nat) : Int) = w2 := by omega
  rw [ew1, ew2] at hw hW
  have h1 := (cellOK_get (chkN_get hN ⟨hlo.1, hr2.1⟩ ⟨hlo.2.1, hr2.2.1⟩ ⟨hlo.2.2.1, hr2.2.2.1⟩ ⟨hlo.2.2.2, hr2.2.2.2⟩ hp) (w1 := w1) (w2 := w2) (by omega)).1 hW.1
  have hI := invAt_of (k := k) (δ := δ) (r := r) (u := u) (l := l) (d := d) (w1 := w1) (w2 := w2) (by unfold lo at hlo; omega)
  have := near_sound hI (by rw [ew1, ew2]; omega) (by omega) hc h1
  rwa [slice_cel _ (by omega)] at this

/-- any hand-over position with all walls at least `lo k` away -/
theorem hit {E : Edge} {L : Tab} {k δ r u l d : Nat} (hN : chkN E k L = true) (hδ : δ = 0 ∨ 40 ≤ k)
    (hlo : lo k ≤ r ∧ lo k ≤ u ∧ lo k ≤ l ∧ lo k ≤ d)
    (hm : 8 ≤ l + r + 1) (hmn : l + r ≤ d + u) (hne : ¬((l + r + 1) % 2 = 0 ∧ l + r = d + u)) {w1 w2 a b : Int}
    (hc : Cls (((l + δ) + (r + δ) + 1 : Nat) : Int) (((d + δ) + (u + δ) + 1 : Nat) : Int) ((((l + δ) + (r + δ) + 1) / 2 : Nat) : Int)
      ((((d + δ) + (u + δ) + 1 : Nat) : Int) - ((((l + δ) + (r + δ) + 1) / 2 : Nat) : Int)) (F ((l + δ) + (r + δ) + 1) ((d + δ) + (u + δ) + 1))
      (SPs ((l + δ) + (r + δ) + 1) ((d + δ) + (u + δ) + 1)) ((k + 2 * δ : Nat) : Int) (((l + δ : Nat) : Int) + w1) (((d + δ : Nat) : Int) + w2) a b
      ((l + δ : Nat) : Int) ((d + δ : Nat) : Int))
    (hf : ¬Far (((l + δ : Nat) : Int) + w1) (((d + δ : Nat) : Int) + w2) ((l + δ : Nat) : Int) ((d + δ : Nat) : Int)) :
    mem (look E L k r u l d) w1 w2 (clamp (a - ((l + δ : Nat) : Int))) (clamp (b - ((d + δ : Nat) : Int))) = true := by
  have hS := shape_mk (m := (l + δ) + (r + δ) + 1) (n := (d + δ) + (u + δ) + 1) (by omega) (by omega) (by omega)
  have hR := cls_rng hS (by omega) (by omega) hc hf
  have hcap : cap k + 1 ≤ 2 * k + 20 := by unfold cap; omega
  by_cases hs : (d ≤ cap k + 1 ∨ d + u ≤ l + r + 3 ∨ d + u + (l + r + 1) / 2 ≤ k + l + 5)
  · have hR' : (d + u + (l + r + 1) / 2 + 1 ≤ k + l) ∨ (u + (l + r + 1) / 2 ≤ k ∧ (d ≤ cap k + 1 ∨ d + u ≤ l + r + 3 ∨ d + u + (l + r + 1) / 2 ≤ k + l + 5)) := by
      rcases hR with h | h | h
      · left; omega
      · right; omega
      · right; exact ⟨by omega, hs⟩
    refine hit_in hN hδ hlo (by omega) ?_ hS hc hf
    unfold pre; rw [decide_eq_true_eq]; omega
  · -- a lane with the lower wall far away: move that wall closer
    rcases hR with h | h | ⟨h, hly, hap, hw2⟩
    · exfalso; omega
    · exfalso; omega
    · obtain ⟨e, he⟩ : ∃ e, e = max (cap k + 1) (l + r + 3 - u) := ⟨_, rfl⟩
      have hS' := shape_mk (m := (l + δ) + (r + δ) + 1) (n := (e + δ) + (u + δ) + 1) (by omega) (by omega) (by omega)
      have hlook : look E L k r u l d = look E L k r u l e := look_code E L rfl rfl rfl (by unfold code; omega)
      have hF : F ((l + δ) + (r + δ) + 1) ((d + δ) + (u + δ) + 1) = F ((l + δ) + (r + δ) + 1) ((e + δ) + (u + δ) + 1) + ((d : Int) - e) := by
        unfold F
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      have ty := T_bd (m := (((e + δ) + (u + δ) + 1 : Nat) : Int)) (x := ((e + δ : Nat) : Int)) (by omega) (by omega) (by omega)
      have hly' : LY (((l + δ) + (r + δ) + 1 : Nat) : Int) (((e + δ) + (u + δ) + 1 : Nat) : Int) (F ((l + δ) + (r + δ) + 1) ((e + δ) + (u + δ) + 1))
          ((k + 2 * δ : Nat) : Int) (((l + δ : Nat) : Int) + w1) (((e + δ : Nat) : Int) + w2) a (b - ((d : Int) - e)) ((l + δ : Nat) : Int) ((e + δ : Nat) : Int) := by
        obtain ⟨a1, a2, a3⟩ := hly
        exact ⟨by omega, by omega, by omega⟩
      have := hit_in (E := E) (L := L) (k := k) (δ := δ) (r := r) (u := u) (l := l) (d := e) (w1 := w1) (w2 := w2) (a := a) (b := b - ((d : Int) - e)) hN hδ
        ⟨hlo.1, hlo.2.1, hlo.2.2.1, by have := (wid_pos k).1; omega⟩ (by omega) (by unfold pre; rw [decide_eq_true_eq]; omega) hS'
        (.ly hly' (by unfold Apart; omega)) (by unfold Far at *; omega)
      rw [hlook, ← this]
      congr 1; congr 1; omega

end QMate
