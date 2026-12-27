import Rules
/-!
Sets of placements as single natural numbers.
A placement is (w, c): White's king w and the queen's cell c, both relative to Black's king; w lies in [-7,7]^2 and c in [-8,8]^2.
The cell of a queen at offset q is q with both coordinates clamped to [-8,8]; so a coordinate 8 means "8 or more".
-/
namespace QMate

/-- the window -/
def Box (w1 w2 c1 c2 : Int) : Prop :=
  -7 ≤ w1 ∧ w1 ≤ 7 ∧ -7 ≤ w2 ∧ w2 ≤ 7 ∧ -8 ≤ c1 ∧ c1 ≤ 8 ∧ -8 ≤ c2 ∧ c2 ≤ 8

instance (w1 w2 c1 c2 : Int) : Decidable (Box w1 w2 c1 c2) := by unfold Box; infer_instance

/-- position of a placement in the bit string -/
def addr (w1 w2 c1 c2 : Int) : Nat := (c1 + 8 + 17 * (c2 + 8) + 289 * (w1 + 7) + 4335 * (w2 + 7)).toNat

def mem (S : Nat) (w1 w2 c1 c2 : Int) : Bool := S.testBit (addr w1 w2 c1 c2)

theorem mem_and (S T : Nat) (a b c d : Int) : mem (S &&& T) a b c d = (mem S a b c d && mem T a b c d) := by
  simp [mem, Nat.testBit_and]
theorem mem_or (S T : Nat) (a b c d : Int) : mem (S ||| T) a b c d = (mem S a b c d || mem T a b c d) := by
  simp [mem, Nat.testBit_or]
theorem mem_zero (a b c d : Int) : mem 0 a b c d = false := by simp [mem]

def mkN (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => mkN f n ||| (if f n then 1 <<< n else 0)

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

/-- the set of all placements of the window with property `p` -/
def mk (p : Int → Int → Int → Int → Bool) : Nat :=
  mkN (fun i => p (((i / 289 % 15 : Nat) : Int) - 7) (((i / 4335 : Nat) : Int) - 7) (((i % 17 : Nat) : Int) - 8) (((i / 17 % 17 : Nat) : Int) - 8)) 65025

theorem mem_mk (p : Int → Int → Int → Int → Bool) {a b c d : Int} (h : Box a b c d) : mem (mk p) a b c d = p a b c d := by
  unfold Box at h
  rw [mem, mk, testBit_mkN]
  have e1 : ((addr a b c d / 289 % 15 : Nat) : Int) - 7 = a := by unfold addr; omega
  have e2 : ((addr a b c d / 4335 : Nat) : Int) - 7 = b := by unfold addr; omega
  have e3 : ((addr a b c d % 17 : Nat) : Int) - 8 = c := by unfold addr; omega
  have e4 : ((addr a b c d / 17 % 17 : Nat) : Int) - 8 = d := by unfold addr; omega
  have e5 : addr a b c d < 65025 := by unfold addr; omega
  simp only [e1, e2, e3, e4, e5, decide_true, Bool.true_and]

/-- shift by a signed amount -/
def shi (S : Nat) (s : Int) : Nat := if 0 ≤ s then S >>> s.toNat else S <<< (-s).toNat

theorem mem_shi (S : Nat) {a b c d a' b' c' d' : Int} (s : Int) (h : Box a b c d) (h' : Box a' b' c' d')
    (hs : s = (c' - c) + 17 * (d' - d) + 289 * (a' - a) + 4335 * (b' - b)) :
    mem (shi S s) a b c d = mem S a' b' c' d' := by
  unfold Box at h h'
  unfold mem shi
  split
  · rw [Nat.testBit_shiftRight]
    have : s.toNat + addr a b c d = addr a' b' c' d' := by unfold addr; omega
    rw [this]
  · rw [Nat.testBit_shiftLeft]
    have h1 : addr a b c d ≥ (-s).toNat := by unfold addr; omega
    have h2 : addr a b c d - (-s).toNat = addr a' b' c' d' := by unfold addr; omega
    simp [h1, h2]

attribute [irreducible] mk mkN shi mem addr

end QMate
