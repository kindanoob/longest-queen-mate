import White.Run
/-! The table is right for every k and every board with both sides at least 8, once the finite check has passed. -/
namespace QMate

theorem tasks_all {N : Nat} {f : Nat → Bool} (h : (((List.range N).map fun r => Task.spawn fun _ => f r).all Task.get) = true) :
    ∀ r, r < N → f r = true := by
  intro r hr
  rw [List.all_eq_true] at h
  exact h (Task.spawn fun _ => f r) (List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩)

theorem range_all {N : Nat} {f : Nat → Bool} (h : ((List.range N).all f) = true) : ∀ r, r < N → f r = true := by
  intro r hr
  rw [List.all_eq_true] at h
  exact h r (List.mem_range.mpr hr)

/-- the entry of a table -/
def ent (L : Tab) (r j : Nat) : Nat := (L.getD r #[]).getD j 0

theorem tabSub_ent {T S : Tab} {N : Nat} (h : tabSub T S N = true) {r j : Nat} (hr : r < N) (hj : j < N * N * N) :
    subs (ent T r j) (ent S r j) = true := range_all (tasks_all h r hr) j hj

theorem edgeChk_ent {E : Edge} {k : Nat} {L : Tab} (h : edgeChk E k L = true) (hk : k % 2 = 1 ∧ 13 ≤ k) {r u l d : Nat}
    (hr : r < wid k) (hu : u < wid k) (hl : l < wid k) (hd : d < wid k) :
    subs (edgeS E 0 r u l d) (ent L r ((u * wid k + l) * wid k + d)) = true := by
  unfold edgeChk at h
  rw [ite_eq_right (by omega)] at h
  have h1 := range_all (tasks_all h r hr) _ (mix_lt hu hl hd)
  obtain ⟨m1, m2, m3⟩ := mix_dec (a := u) hl hd
  simp only [m1, m2, m3] at h1
  split at h1
  · exact h1
  · rename_i hn
    have : edgeS E 0 r u l d = 0 := by
      unfold edgeS
      have a1 : ¬ r = 0 := by omega
      have a2 : ¬ u = 0 := by omega
      have a3 : ¬ l = 0 := by omega
      have a4 : ¬ d = 0 := by omega
      simp [a1, a2, a3, a4]
    rw [this]; unfold subs; simp

theorem lookC_ent {E : Edge} {L : Tab} {k r u l d : Nat} (h : lo k ≤ r ∧ lo k ≤ u ∧ lo k ≤ l ∧ lo k ≤ d) :
    lookC E L k r u l d = ent L (r - lo k) (((u - lo k) * wid k + (l - lo k)) * wid k + (d - lo k)) := by
  unfold lookC ent
  have : ¬ (min (min r u) (min l d) < lo k) := by omega
  simp only [this, ite_false]

/-! ### shifting by δ steps and 2δ moves -/

theorem cap_shift {k δ : Nat} (hk : 9 ≤ k) : cap (k + 2 * δ) = cap k + δ := by unfold cap; omega
theorem lo_shift {k δ : Nat} (hk : 12 ≤ k) : lo (k + 2 * δ) = lo k + δ := by unfold lo; omega
theorem wid_shift {k δ : Nat} (hk : 12 ≤ k) : wid (k + 2 * δ) = wid k := by
  unfold wid; rw [cap_shift (by omega), lo_shift hk]; omega

theorem look_shift (E : Edge) (L : Tab) {k δ : Nat} (hk : 12 ≤ k) (r u l d : Nat) :
    look E L (k + 2 * δ) (r + δ) (u + δ) (l + δ) (d + δ) = look E L k r u l d := by
  have hc : ∀ v, code (k + 2 * δ) (v + δ) = code k v + δ := by
    intro v; unfold code; rw [cap_shift (by omega)]; omega
  unfold look
  rw [hc, hc, hc, hc]
  generalize code k r = r'
  generalize code k u = u'
  generalize code k l = l'
  generalize code k d = d'
  unfold lookC
  rw [lo_shift hk, wid_shift hk]
  have e : min (min (r' + δ) (u' + δ)) (min (l' + δ) (d' + δ)) = min (min r' u') (min l' d') + δ := by omega
  have s : ∀ v, v + δ - (lo k + δ) = v - lo k := by intro v; omega
  simp only [e, s, Nat.add_lt_add_iff_right]
  split
  · unfold edgeS; simp only [Nat.add_right_cancel_iff]
  · rfl

theorem opt_shift {k δ e : Nat} {t : Int} (hk : 9 ≤ k) (ht : t ≤ 1) (he : 1 ≤ e) : opt (k + 2 * δ) (e + δ) t = (opt k e t).map (· + δ) := by
  have h1 : k + 2 * δ + 1 = (k + 1) + 2 * δ := by omega
  unfold opt
  rw [h1, cap_shift (by omega), cap_shift hk]
  have a : (e + δ ≤ cap (k+1) + δ) = (e ≤ cap (k+1)) := by apply propext; omega
  have b : (cap (k+1) + δ = cap k + δ) = (cap (k+1) = cap k) := by apply propext; omega
  simp only [a, b]
  split
  · simp only [List.map_cons, List.map_nil]
    congr 1; omega
  · split <;> simp <;> omega

theorem nextS_shift (E : Edge) (L : Tab) {k δ : Nat} (hk : 12 ≤ k) {r u l d i : Nat} (h : 1 ≤ r ∧ 1 ≤ u ∧ 1 ≤ l ∧ 1 ≤ d) :
    nextS E L (k + 2 * δ) (r + δ) (u + δ) (l + δ) (d + δ) i = nextS E L k r u l d i := by
  have hd := D_bd i
  unfold nextS
  rw [opt_shift (by omega) (by omega) h.1, opt_shift (by omega) (by omega) h.2.1, opt_shift (by omega) (by omega) h.2.2.1,
    opt_shift (by omega) (by omega) h.2.2.2]
  simp only [List.flatMap_map, List.map_map, Function.comp_def, look_shift E L hk]

theorem cellAt_shift (E : Edge) (L : Tab) {k δ : Nat} (hk : 12 ≤ k) {r u l d : Nat} (h : 8 ≤ r ∧ 8 ≤ u ∧ 8 ≤ l ∧ 8 ≤ d) :
    cellAt E L (k + 2 * δ) (r + δ) (u + δ) (l + δ) (d + δ) = cellAt E L k r u l d := by
  unfold cellAt
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have e : ∀ v, 8 ≤ v → min 8 (v + δ) = min 8 v := by intro v hv; omega
  rw [e r h.1, e u h.2.1, e l h.2.2.1, e d h.2.2.2]
  congr 1
  funext i
  exact nextS_shift E L hk (by omega)

theorem lookC_shift (E : Edge) (L : Tab) {k δ : Nat} (hk : 12 ≤ k) {r u l d : Nat} (h : lo k ≤ r ∧ lo k ≤ u ∧ lo k ≤ l ∧ lo k ≤ d) :
    lookC E L (k + 2 * δ) (r + δ) (u + δ) (l + δ) (d + δ) = lookC E L k r u l d := by
  have e : ∀ v, v + δ - (lo k + δ) = v - lo k := by intro v; omega
  rw [lookC_ent h, lookC_ent (by rw [lo_shift hk]; omega), lo_shift hk, wid_shift hk, e, e, e, e]

/-- one step of the periodic part: T is contained in layer K+1 computed from L; the same then holds 2δ moves later -/
theorem period_step {E : Edge} {T L : Tab} {K δ : Nat} (hK : 41 ≤ K) (hsub : tabSub T (layer E L K) (wid (K+1)) = true) {r u l d : Nat}
    (hr : lo (K+1) ≤ r ∧ r ≤ cap (K+1) + 1) (hu : lo (K+1) ≤ u ∧ u ≤ cap (K+1) + 1)
    (hl : lo (K+1) ≤ l ∧ l ≤ cap (K+1) + 1) (hd : lo (K+1) ≤ d ∧ d ≤ cap (K+1) + 1) {a1 a2 c1 c2 : Int}
    (hmem : mem (lookC E T (K + 1 + 2 * δ) (r + δ) (u + δ) (l + δ) (d + δ)) a1 a2 c1 c2 = true) :
    mem (cellAt E L (K + 2 * δ) (r + δ) (u + δ) (l + δ) (d + δ)) a1 a2 c1 c2 = true := by
  have hlo : 8 ≤ lo (K+1) := by unfold lo; omega
  have hw := wid_pos (K+1)
  rw [lookC_shift E T (by omega) ⟨hr.1, hu.1, hl.1, hd.1⟩, lookC_ent ⟨hr.1, hu.1, hl.1, hd.1⟩] at hmem
  rw [cellAt_shift E L (by omega) (by omega), ← layer_get E L K r u l d hr hu hl hd, lookC_ent ⟨hr.1, hu.1, hl.1, hd.1⟩]
  exact subs_mem (tabSub_ent hsub (by omega) (mix_lt (by omega) (by omega) (by omega))) hmem

theorem unshift {k K δ v : Nat} (hK : 41 ≤ K) (hk : k = K + 2 * δ) (hv : lo (k+1) ≤ v ∧ v ≤ cap (k+1) + 1) :
    ∃ v', v = v' + δ ∧ lo (K+1) ≤ v' ∧ v' ≤ cap (K+1) + 1 := by
  subst hk
  have e : K + 2 * δ + 1 = K + 1 + 2 * δ := by omega
  rw [e, lo_shift (by omega), cap_shift (by omega)] at hv
  exact ⟨v - δ, by omega, by omega, by omega⟩

/-! ### all k -/

/-- the table for every k: from 42 on it repeats with period 2 -/
def tbl (E : Edge) (k : Nat) : Tab := if k ≤ 41 then tb E k else if k % 2 = 1 then tb E 41 else tb E 40

theorem edge_of_entry {E : Edge} {k : Nat} (hk : k % 2 = 1 ∧ 13 ≤ k)
    (hE : ∀ j, j ≤ 41 → edgeChk E j (tb E j) = true) {r u l d : Nat} (h : lo k ≤ r ∧ lo k ≤ u ∧ lo k ≤ l ∧ lo k ≤ d)
    (h2 : r ≤ cap k + 1 ∧ u ≤ cap k + 1 ∧ l ≤ cap k + 1 ∧ d ≤ cap k + 1) :
    subs (edgeS E (lo k) r u l d) (lookC E (tbl E k) k r u l d) = true := by
  have hw := wid_pos k
  rw [lookC_ent h]
  have hs : edgeS E (lo k) r u l d = edgeS E 0 (r - lo k) (u - lo k) (l - lo k) (d - lo k) := by
    unfold edgeS
    have e : ∀ v, lo k ≤ v → (v = lo k) = (v - lo k = 0) := by intro v hv; apply propext; omega
    simp only [e r h.1, e u h.2.1, e l h.2.2.1, e d h.2.2.2]
  rw [hs]
  unfold tbl
  split
  · exact edgeChk_ent (hE k (by assumption)) hk (by omega) (by omega) (by omega) (by omega)
  · rename_i h41
    rw [ite_eq_left hk.1]
    have hwid : wid k = wid 41 := by
      obtain ⟨δ, hδ⟩ : ∃ δ, k = 41 + 2 * δ := ⟨(k - 41) / 2, by omega⟩
      rw [hδ]; exact wid_shift (by omega)
    rw [hwid]
    rw [hwid] at hw
    exact edgeChk_ent (hE 41 (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem good_all {E : Edge} (hE : ∀ j, j ≤ 41 → edgeChk E j (tb E j) = true) (hF : finChk E 41 (tb E 40) (tb E 41) = true) :
    ∀ k, Good E (tbl E k) k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
  match k, ih with
  | 0, _ => exact layer0_sound
  | k+1, ih =>
    intro r u l d hm hn
    have hlc := (wid_pos (k+1)).1
    by_cases hx : min (min r u) (min l d) < lo (k+1)
    · -- one wall is near: go back to the moment when its clock was 13
      generalize hxx : min (min r u) (min l d) = x at hx
      have hk' : 2 * x + 13 ≤ k := by unfold lo at hx; omega
      have hlo : lo (2 * x + 13) = x := by unfold lo; omega
      have hcap : x + 1 ≤ cap (2 * x + 13) := by unfold cap; omega
      have hs := ih (2 * x + 13) (by omega) r u l d hm hn
      refine (SoundS.sub (hs.mono (l := k+1) (by omega)) ?_)
      intro a1 a2 c1 c2 _ hmem
      unfold look at hmem ⊢
      have h1 : lo (2*x+13) ≤ code (2*x+13) r ∧ lo (2*x+13) ≤ code (2*x+13) u ∧ lo (2*x+13) ≤ code (2*x+13) l ∧ lo (2*x+13) ≤ code (2*x+13) d := by
        unfold code; omega
      have h2 : code (2*x+13) r ≤ cap (2*x+13) + 1 ∧ code (2*x+13) u ≤ cap (2*x+13) + 1 ∧ code (2*x+13) l ≤ cap (2*x+13) + 1 ∧
          code (2*x+13) d ≤ cap (2*x+13) + 1 := by unfold code; omega
      refine subs_mem (edge_of_entry (by omega) hE h1 h2) ?_
      unfold lookC at hmem
      have e1 : min (min (code (k+1) r) (code (k+1) u)) (min (code (k+1) l) (code (k+1) d)) = x := by unfold code; omega
      simp only [e1, hx, ite_true] at hmem
      rw [hlo]
      have e2 : ∀ v, x ≤ v → (code (k+1) v = x) = (code (2*x+13) v = x) := by
        intro v hv; apply propext; unfold code; omega
      unfold edgeS at hmem ⊢
      simpa only [e2 r (by omega), e2 u (by omega), e2 l (by omega), e2 d (by omega)] using hmem
    · have hG := ih k (by omega)
      have hcell := cellAt_sound hG hm hn
      refine hcell.sub ?_
      intro a1 a2 c1 c2 _ hmem
      have b1 : ∀ v, lo (k+1) ≤ v → lo (k+1) ≤ code (k+1) v ∧ code (k+1) v ≤ cap (k+1) + 1 := by intro v hv; unfold code; omega
      have br := b1 r (by omega)
      have bu := b1 u (by omega)
      have bl := b1 l (by omega)
      have bd := b1 d (by omega)
      unfold look at hmem
      by_cases h41 : k + 1 ≤ 41
      · have e1 : tbl E (k+1) = layer E (tb E k) k := by unfold tbl; rw [ite_eq_left h41]; rfl
        have e2 : tbl E k = tb E k := by unfold tbl; rw [ite_eq_left (by omega)]
        rw [e1, layer_get E _ k _ _ _ _ br bu bl bd] at hmem
        rw [e2]; exact hmem
      · -- the periodic part
        unfold finChk at hF
        rw [Bool.and_eq_true] at hF
        have w40 : wid (41 - 1) = wid (41 + 1) := by decide
        have w41 : wid 41 = wid (42 + 1) := by decide
        have hF1 := hF.1
        have hF2 := hF.2
        rw [w40] at hF1
        rw [w41] at hF2
        by_cases hpar : k % 2 = 1
        · obtain ⟨δ, hδ⟩ : ∃ δ, k = 41 + 2 * δ := ⟨(k - 41) / 2, by omega⟩
          have e1 : tbl E (k+1) = tb E 40 := by unfold tbl; rw [ite_eq_right h41, ite_eq_right (by omega)]
          have e2 : tbl E k = tb E 41 := by
            unfold tbl; split
            · have : k = 41 := by omega
              rw [this]
            · rfl
          obtain ⟨r', hr', r1⟩ := unshift (K := 41) (by omega) hδ br
          obtain ⟨u', hu', u1⟩ := unshift (K := 41) (by omega) hδ bu
          obtain ⟨l', hl', l1⟩ := unshift (K := 41) (by omega) hδ bl
          obtain ⟨d', hd', d1⟩ := unshift (K := 41) (by omega) hδ bd
          have e3 : k + 1 = 41 + 1 + 2 * δ := by omega
          rw [e1, hr', hu', hl', hd', e3] at hmem
          rw [e2, hr', hu', hl', hd', hδ]
          exact period_step (by omega) hF1 r1 u1 l1 d1 hmem
        · obtain ⟨δ, hδ⟩ : ∃ δ, k = 42 + 2 * δ := ⟨(k - 42) / 2, by omega⟩
          have e1 : tbl E (k+1) = tb E 41 := by unfold tbl; rw [ite_eq_right h41, ite_eq_left (by omega)]
          have e2 : tbl E k = tb E 40 := by unfold tbl; rw [ite_eq_right (by omega), ite_eq_right hpar]
          obtain ⟨r', hr', r1⟩ := unshift (K := 42) (by omega) hδ br
          obtain ⟨u', hu', u1⟩ := unshift (K := 42) (by omega) hδ bu
          obtain ⟨l', hl', l1⟩ := unshift (K := 42) (by omega) hδ bl
          obtain ⟨d', hd', d1⟩ := unshift (K := 42) (by omega) hδ bd
          have e3 : k + 1 = 42 + 1 + 2 * δ := by omega
          rw [e1, hr', hu', hl', hd', e3] at hmem
          rw [e2, hr', hu', hl', hd', hδ]
          exact period_step (by omega) hF2 r1 u1 l1 d1 hmem

end QMate
