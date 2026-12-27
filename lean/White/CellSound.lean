import White.Stale
namespace QMate

theorem near_iff {w1 w2 t1 t2 b1 b2 : Int} : near w1 w2 t1 t2 = true ↔ Near (b1 + w1, b2 + w2) (b1 + t1, b2 + t2) := by
  unfold near Near; simp only [decide_eq_true_eq]; omega

theorem near0_iff {w1 w2 b1 b2 : Int} : near w1 w2 0 0 = true ↔ Near (b1 + w1, b2 + w2) (b1, b2) := by
  unfold near Near; simp only [decide_eq_true_eq]; omega

theorem clamp_small {q t : Int} (ht : -1 ≤ t ∧ t ≤ 1) (h : q = t) : clamp q = t := by unfold clamp; omega

theorem wall_hi {r : Nat} {e w c : Int} (h : r < 8 → w ≤ r ∧ c ≤ r) (hr : (r : Int) = min 8 e) (hw : w ≤ 7) : w ≤ e := by omega
theorem wall_lo {r : Nat} {e w c : Int} (h : r < 8 → -(r : Int) ≤ w ∧ -(r : Int) ≤ c) (hr : (r : Int) = min 8 e) (hw : -7 ≤ w) : -e ≤ w := by omega
theorem min8_zero {r : Nat} {e : Int} (hr : (r : Int) = min 8 e) (he : 0 ≤ e) : r ≠ 0 ↔ 1 ≤ e := by omega

/-- on which squares Black's king may step -/
theorem usable_on {m n : Nat} {b1 b2 : Int} {g : Geo} (hb : OnBoard m n (b1, b2)) (hg : GeoOK m n (b1, b2) g) (i : Nat) :
    OnBoard m n (b1 + D1 i, b2 + D2 i) ↔ usz (zz g) i = true := by
  unfold GeoOK at hg; simp only at hg
  unfold OnBoard at hb; simp only at hb
  obtain ⟨g1, g2, g3, g4⟩ := hg
  have e1 := min8_zero g1 (by omega)
  have e2 := min8_zero g2 (by omega)
  have e3 := min8_zero g3 (by omega)
  have e4 := min8_zero g4 (by omega)
  rw [usz_iff, e1, e2, e3, e4]
  clear e1 e2 e3 e4 g1 g2 g3 g4
  have := D_cases i
  unfold OnBoard; simp only
  rcases this with h | h | h | h | h | h | h | h <;> rw [h.1, h.2] <;> omega

theorem lost_sound {m n k : Nat} {b1 b2 : Int} {g : Geo} {V : Nat → Nat}
    (hb : OnBoard m n (b1, b2)) (hg : GeoOK m n (b1, b2) g)
    (hV : ∀ i, i ≤ 7 → OnBoard m n (b1 + D1 i, b2 + D2 i) → SoundS m n k (b1 + D1 i, b2 + D2 i) (V i))
    {w1 w2 q1 q2 : Int} (hw : -7 ≤ w1 ∧ w1 ≤ 7 ∧ -7 ≤ w2 ∧ w2 ≤ 7) (hQ : OnBoard m n (b1 + q1, b2 + q2))
    (h : mem (lostS g V) w1 w2 (clamp q1) (clamp q2) = true) :
    LostP m n k (b1 + w1, b2 + w2) (b1 + q1, b2 + q2) (b1, b2) := by
  have hc1 := clamp_bd q1
  have hc2 := clamp_bd q2
  have hbox : Box w1 w2 (clamp q1) (clamp q2) := by unfold Box; omega
  have hb0 := hb
  have hg0 := hg
  have hQ0 := hQ
  unfold GeoOK at hg; simp only at hg
  unfold OnBoard at hb hQ; simp only at hb hQ
  obtain ⟨g1, g2, g3, g4⟩ := hg
  have r1 : g.r < 9 := by omega
  have r2 : g.u < 9 := by omega
  have r3 : g.l < 9 := by omega
  have r4 : g.d < 9 := by omega
  have hz := zz_bits g
  unfold lostS okM baseM onRM onUM onLM onDM noStM at h
  rw [mem_and, mem_and, mem_and, mem_and, mem_and, mem_and, tab_get _ r1, tab_get _ r2, tab_get _ r3, tab_get _ r4, tab_get _ hz.1,
    mem_mk _ hbox, mem_mk _ hbox, mem_mk _ hbox, mem_mk _ hbox, mem_mk _ hbox, mem_mk _ hbox] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hbase, h1⟩, h2⟩, h3⟩, h4⟩, hst⟩, hall⟩ := h
  unfold onRP at h1; unfold onUP at h2; unfold onLP at h3; unfold onDP at h4
  simp only [decide_eq_true_eq] at h1 h2 h3 h4
  unfold baseP at hbase
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hbase
  obtain ⟨⟨hnear, hcw⟩, hc0⟩ := hbase
  have a1 := wall_hi h1 g1 hw.2.1
  have a2 := wall_hi h2 g2 hw.2.2.2
  have a3 := wall_lo h3 g3 hw.1
  have a4 := wall_lo h4 g4 hw.2.2.1
  clear h1 h2 h3 h4 g1 g2 g3 g4 r1 r2 r3 r4
  have hW : OnBoard m n (b1 + w1, b2 + w2) := by unfold OnBoard; simp only; omega
  have qb : ∀ i, near w1 w2 (D1 i) (D2 i) = false → usz (zz g) i = true → ¬Sees (w1, w2) (q1, q2) (D1 i, D2 i) →
      BMove m n (b1 + w1, b2 + w2) (b1 + q1, b2 + q2) (b1, b2) (b1 + D1 i, b2 + D2 i) := by
    intro i a b c
    have := D_bd i
    refine ⟨(usable_on hb0 hg0 i).mpr b, ?_, ?_, ?_, ?_⟩
    · unfold Near; simp only; omega
    · intro e; rw [Prod.mk.injEq] at e; omega
    · intro e; rw [← near_iff] at e; rw [a] at e; exact absurd e (by simp)
    · intro e; exact c (sees_tr.mp e)
  refine ⟨hW, ?_, ?_, ?_, ?_, ?_⟩
  · intro e; rw [Prod.mk.injEq] at e
    apply hcw; unfold clamp; omega
  · intro e; rw [Prod.mk.injEq] at e
    apply hc0; unfold clamp; omega
  · intro e; rw [← near0_iff] at e; rw [hnear] at e; exact absurd e (by simp)
  · -- check, or a legal move
    unfold noStP at hst
    rw [Bool.or_eq_true] at hst
    have s0 : ∀ {x1 x2 : Int}, Sees (x1, x2) (q1, q2) (0, 0) → Sees (b1 + x1, b2 + x2) (b1 + q1, b2 + q2) (b1, b2) := by
      intro x1 x2 h
      have := (sees_tr (b1 := b1) (b2 := b2)).mpr h
      simpa using this
    rcases hst with hst | hst
    · exact Or.inl (s0 (sees_of_att (by omega) (by omega) rfl rfl hst))
    · split at hst
      · rename_i hin
        rw [Bool.and_eq_true] at hin
        obtain ⟨i, hi, hx⟩ := anyD_iff.mp hst
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx
        refine Or.inr ⟨_, qb i hx.1.2 hx.1.1 (fun hs => ?_)⟩
        rw [clamp_inn (q := q1) rfl hin.1, clamp_inn (q := q2) rfl hin.2] at hs
        have := att_of_sees hin hs
        rw [hx.2] at this; exact absurd this (by simp)
      · rename_i hin
        simp only [Bool.not_eq_true'] at hst
        have hfar : 8 ≤ q1 ∨ q1 ≤ -8 ∨ 8 ≤ q2 ∨ q2 ≤ -8 := by
          rw [Bool.and_eq_true] at hin
          unfold inn at hin; simp only [decide_eq_true_eq] at hin
          unfold clamp at hin; omega
        rcases far_no_stale hz.1 hst hnear hfar with h | ⟨i, hi, hu, hnr, hns⟩
        · exact Or.inl (s0 h)
        · exact Or.inr ⟨_, qb i hnr hu hns⟩
  · -- every reply loses
    rintro ⟨x1, x2⟩ ⟨hon, hnb, hne, hnw, hns⟩
    unfold Near at hnb; simp only at hnb
    obtain ⟨i, hi, e1, e2⟩ := exists_dir (d1 := x1 - b1) (d2 := x2 - b2) (by omega) (by
      intro e; apply hne; rw [Prod.mk.injEq]; omega)
    have ex1 : x1 = b1 + D1 i := by omega
    have ex2 : x2 = b2 + D2 i := by omega
    subst ex1; subst ex2
    have hu := (usable_on hb0 hg0 i).mp hon
    have hi8 : i < 8 := by omega
    have hd := D_bd i
    have hh := mem_meet hall i hi
    simp only [hu, ite_true] at hh
    unfold passM blkM at hh
    rw [mem_or, mem_and, tab_get _ hi8, tab_get _ hi8, mem_mk _ hbox, mem_mk _ hbox, Bool.or_eq_true, Bool.and_eq_true] at hh
    have hnear' : near w1 w2 (D1 i) (D2 i) = false := by
      cases hx : near w1 w2 (D1 i) (D2 i)
      · rfl
      · exact absurd (near_iff.mp hx) hnw
    have hns' : ¬Sees (w1, w2) (q1, q2) (D1 i, D2 i) := fun e => hns (sees_tr.mpr e)
    rcases hh with ⟨ht, hp⟩ | hbl
    · unfold passP at hp
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hp
      have hbox' : Box (w1 - D1 i) (w2 - D2 i) (clamp q1) (clamp q2) := by unfold Box; omega
      rw [mem_shi _ _ hbox hbox' (by omega)] at ht
      have ht := trk_spec hbox' rfl rfl ht
      have hqb : ¬(q1 = D1 i ∧ q2 = D2 i) := by
        intro e; apply hp.2; unfold clamp; omega
      refine ⟨by intro e; rw [Prod.mk.injEq] at e; omega, ?_⟩
      have := hV i hi hon (w1 - D1 i) (w2 - D2 i) (q1 - D1 i) (q2 - D2 i) (by omega) ht
      simp only at this
      have a5 : b1 + D1 i + (w1 - D1 i) = b1 + w1 := by omega
      have a6 : b2 + D2 i + (w2 - D2 i) = b2 + w2 := by omega
      have a7 : b1 + D1 i + (q1 - D1 i) = b1 + q1 := by omega
      have a8 : b2 + D2 i + (q2 - D2 i) = b2 + q2 := by omega
      rw [a5, a6, a7, a8] at this
      refine this ⟨hW, hQ0, hon, ?_, ?_, hnw, hns⟩
      · intro e; rw [Prod.mk.injEq] at e
        apply hcw; unfold clamp; omega
      · intro e; rw [Prod.mk.injEq] at e; omega
    · unfold blkP at hbl
      rw [hnear'] at hbl
      simp only [Bool.false_or, Bool.and_eq_true] at hbl
      exact absurd (sees_of_att (by omega) (by omega) rfl rfl hbl.2) hns'

end QMate
