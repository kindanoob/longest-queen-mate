import White.NearRun
import White.Full
/-! Why the finite check is enough for all board sizes. -/
namespace QMate
set_option exponentiation.threshold 300

theorem imp_or {a b : Bool} (h : (!a || b) = true) (ha : a = true) : b = true := by simpa [ha] using h

/-! ### reading the check -/

theorem rng_get {k : Nat} {f : Nat → Bool} (h : rng k f = true) {v : Nat} (h1 : lo k ≤ v) (h2 : v ≤ 2 * k + 20) : f v = true := by
  unfold rng at h
  have := range_all h (v - lo k) (by omega)
  rwa [show lo k + (v - lo k) = v by omega] at this

theorem chkN_get {E : Edge} {k : Nat} {L : Tab} (h : chkN E k L = true) {r u l d : Nat} (hr : lo k ≤ r ∧ r ≤ 2 * k + 20) (hu : lo k ≤ u ∧ u ≤ 2 * k + 20)
    (hl : lo k ≤ l ∧ l ≤ 2 * k + 20) (hd : lo k ≤ d ∧ d ≤ 2 * k + 20) (hp : pre k r u l d = true) : cellOK (look E L k r u l d) k r u l d = true := by
  unfold chkN at h
  have h1 := rng_get (tasks_all h (r - lo k) (by omega)) hl.1 hl.2
  rw [show lo k + (r - lo k) = r by omega] at h1
  have hp' := hp
  unfold pre at hp'
  rw [decide_eq_true_eq] at hp'
  rw [ite_eq_right (by omega)] at h1
  exact imp_or (rng_get (rng_get h1 hu.1 hu.2) hd.1 hd.2) hp

theorem handM_get {w1 w2 c1 c2 : Int} (hb : Box w1 w2 c1 c2) (h : -6 ≤ w1 ∧ w1 ≤ 6 ∧ -6 ≤ w2 ∧ w2 ≤ 6) (hw : handW w1 w2 = true ∨ closeW w1 w2 = true) :
    mem handM w1 w2 c1 c2 = true := by
  unfold handM; rw [mem_mk _ hb]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
  exact ⟨h, hw⟩

theorem slice_full {S : Nat} (h : (S &&& handM) = handM) {w1 w2 : Int} (hb : -6 ≤ w1 ∧ w1 ≤ 6 ∧ -6 ≤ w2 ∧ w2 ≤ 6)
    (hw : handW w1 w2 = true ∨ closeW w1 w2 = true) : slice S w1 w2 = full289 := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold slice full289
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 289
  · have hbx : Box w1 w2 (((i % 17 : Nat) : Int) - 8) (((i / 17 : Nat) : Int) - 8) := by unfold Box; omega
    have hm := handM_get hbx hb hw
    rw [← h, mem_and, Bool.and_eq_true] at hm
    have hm := hm.1
    unfold mem addr at hm
    have e : (((i % 17 : Nat) : Int) - 8 + 8 + 17 * (((i / 17 : Nat) : Int) - 8 + 8) + 289 * (w1 + 7) + 4335 * (w2 + 7)).toNat =
        (289 * (w1 + 7) + 4335 * (w2 + 7)).toNat + i := by omega
    rw [e] at hm
    simp [hm, hi]
  · simp [hi]

theorem cellOK_get {S k r u l d : Nat} (h : cellOK S k r u l d = true) {w1 w2 : Int} (hb : -6 ≤ w1 ∧ w1 ≤ 6 ∧ -6 ≤ w2 ∧ w2 ≤ 6) :
    (handW w1 w2 = true → nearOK (slice S w1 w2) (invAt k r u l d w1 w2) = true) ∧
    (closeW w1 w2 = true → bound r u l d ≤ k → slice S w1 w2 = full289) := by
  unfold cellOK at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · have h := eq_of_beq h
    constructor
    · intro hw; rw [slice_full h hb (Or.inl hw)]; unfold nearOK; simp
    · intro hw _; exact slice_full h hb (Or.inr hw)
  · have h1 := range_all (range_all h (w1 + 6).toNat (by omega)) (w2 + 6).toNat (by omega)
    have e1 : (((w1 + 6).toNat : Nat) : Int) - 6 = w1 := by omega
    have e2 : (((w2 + 6).toNat : Nat) : Int) - 6 = w2 := by omega
    simp only [e1, e2] at h1
    rw [Bool.and_eq_true] at h1
    constructor
    · intro hw; exact imp_or h1.1 hw
    · intro hw hk
      have := h1.2
      rw [hw] at this
      simpa [hk] using this

/-! ### the shape of a board -/

/-- the claimed bound -/
def F (m n : Nat) : Int := (n : Int) + ((m / 2 : Nat) : Int) - 3 + (if (m : Int) = 2 * ((m / 2 : Nat) : Int) + 1 ∧ (n : Int) ≤ m + 1 then 1 else 0)
def SPs (m n : Nat) : Prop := (m % 2 = 0 ∧ n ≤ m + 1) ∨ (m % 2 = 1 ∧ (n = m ∨ n = m + 2))

theorem shape_mk {m n : Nat} (hm : 8 ≤ m) (hn : m ≤ n) (he : ¬(m % 2 = 0 ∧ m = n)) :
    Shape m n ((m / 2 : Nat) : Int) ((n : Int) - ((m / 2 : Nat) : Int)) (F m n) (SPs m n) where
  m8 := by omega
  mn := by omega
  hs := by omega
  hh := rfl
  hF := rfl
  sp := by unfold SPs; omega
  ne := by omega

/-- the numbers used by the check, at wall distances reduced by δ -/
theorem invAt_of {k δ r u l d : Nat} {w1 w2 : Int} (hl : δ = 0 ∨ 9 ≤ l) :
    InvOf (invAt k r u l d w1 w2) (((l + δ) + (r + δ) + 1 : Nat) : Int) (((d + δ) + (u + δ) + 1 : Nat) : Int)
      ((((d + δ) + (u + δ) + 1 : Nat) : Int) - ((((l + δ) + (r + δ) + 1) / 2 : Nat) : Int)) (F ((l + δ) + (r + δ) + 1) ((d + δ) + (u + δ) + 1))
      (SPs ((l + δ) + (r + δ) + 1) ((d + δ) + (u + δ) + 1)) ((k + 2 * δ : Nat) : Int) (((l + δ : Nat) : Int) + w1) (((d + δ : Nat) : Int) + w2) ((l + δ : Nat) : Int) ((d + δ : Nat) : Int) where
  w1 := by unfold invAt; simp only; omega
  w2 := by unfold invAt; simp only; omega
  A := by
    unfold invAt F; simp only [beq_iff_eq]
    split <;> split <;> omega
  Z := by unfold invAt; simp only; omega
  dx := by
    unfold invAt T; simp only
    rw [show 2 * ((l + δ : Nat) : Int) - (((l + δ) + (r + δ) + 1 : Nat) : Int) + 1 = (l : Int) - r by omega]; omega
  dy := by
    unfold invAt T; simp only
    rw [show 2 * ((d + δ : Nat) : Int) - (((d + δ) + (u + δ) + 1 : Nat) : Int) + 1 = (d : Int) - u by omega]; omega
  H := by unfold invAt; simp only; omega
  l9 := by unfold invAt; simp only; omega
  sp := by
    unfold invAt SPs; simp only [decide_eq_true_eq, beq_iff_eq, beq_eq_false_iff_ne]; omega
  xp := by
    unfold invAt T; simp only [decide_eq_true_eq]
    rw [show 2 * ((l + δ : Nat) : Int) - (((l + δ) + (r + δ) + 1 : Nat) : Int) + 1 = (l : Int) - r by omega,
      show 2 * (((l + δ : Nat) : Int) + 1) - (((l + δ) + (r + δ) + 1 : Nat) : Int) + 1 = (l : Int) - r + 2 by omega]; omega
  xm := by
    unfold invAt T; simp only [decide_eq_true_eq]
    rw [show 2 * ((l + δ : Nat) : Int) - (((l + δ) + (r + δ) + 1 : Nat) : Int) + 1 = (l : Int) - r by omega,
      show 2 * (((l + δ : Nat) : Int) - 1) - (((l + δ) + (r + δ) + 1 : Nat) : Int) + 1 = (l : Int) - r - 2 by omega]; omega
  yp := by
    unfold invAt T; simp only [decide_eq_true_eq]
    rw [show 2 * ((d + δ : Nat) : Int) - (((d + δ) + (u + δ) + 1 : Nat) : Int) + 1 = (d : Int) - u by omega,
      show 2 * (((d + δ : Nat) : Int) + 1) - (((d + δ) + (u + δ) + 1 : Nat) : Int) + 1 = (d : Int) - u + 2 by omega]; omega
  ym := by
    unfold invAt T; simp only [decide_eq_true_eq]
    rw [show 2 * ((d + δ : Nat) : Int) - (((d + δ) + (u + δ) + 1 : Nat) : Int) + 1 = (d : Int) - u by omega,
      show 2 * (((d + δ : Nat) : Int) - 1) - (((d + δ) + (u + δ) + 1 : Nat) : Int) + 1 = (d : Int) - u - 2 by omega]; omega

end QMate
