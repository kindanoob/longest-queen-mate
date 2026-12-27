import White.EdgeData
import White.Induct
namespace QMate

/-- for odd k ≥ 13: entries with a wall at distance exactly (k-13)/2 contain the one-edge set of that wall -/
def edgeChk (E : Edge) (k : Nat) (L : Tab) : Bool :=
  if k % 2 = 0 ∨ k < 13 then true
  else
    let N := wid k
    ((List.range N).map fun r => Task.spawn fun _ => (List.range (N * N * N)).all fun j =>
      let u := j / N / N; let l := j / N % N; let d := j % N
      if r = 0 ∨ u = 0 ∨ l = 0 ∨ d = 0 then subs (edgeS E 0 r u l d) ((L.getD r #[]).getD j 0) else true).all Task.get

/-- every entry of T is contained in the same entry of S -/
def tabSub (T S : Tab) (N : Nat) : Bool :=
  ((List.range N).map fun r => Task.spawn fun _ => (List.range (N * N * N)).all fun j =>
    subs ((T.getD r #[]).getD j 0) ((S.getD r #[]).getD j 0)).all Task.get

/-- run through the layers k, k+1, ..., k+f; Lp and L are layers k-1 and k -/
def go (E : Edge) (chk : Nat → Tab → Bool) (fin : Nat → Tab → Tab → Bool) : Nat → Nat → Tab → Tab → Bool
  | 0, k, Lp, L => chk k L && fin k Lp L
  | f+1, k, Lp, L => chk k L && go E chk fin f (k+1) L (layer E L k)

theorem go_spec {E : Edge} {chk : Nat → Tab → Bool} {fin : Nat → Tab → Tab → Bool} : ∀ {f k : Nat} {Lp : Tab},
    go E chk fin f k Lp (tb E k) = true → (0 < f ∨ (0 < k ∧ Lp = tb E (k-1))) →
      (∀ j, k ≤ j → j ≤ k + f → chk j (tb E j) = true) ∧ fin (k+f) (tb E (k+f-1)) (tb E (k+f)) = true
  | 0, k, Lp, h, hp => by
    unfold go at h
    rw [Bool.and_eq_true] at h
    rcases hp with hp | ⟨h0, hp⟩
    · omega
    · subst hp
      refine ⟨fun j a b => ?_, h.2⟩
      have : j = k := by omega
      subst this; exact h.1
  | f+1, k, Lp, h, _ => by
    unfold go at h
    rw [Bool.and_eq_true] at h
    have := go_spec (f := f) (k := k+1) (Lp := tb E k) h.2 (Or.inr ⟨by omega, rfl⟩)
    have e : k + 1 + f = k + (f + 1) := by omega
    rw [e] at this
    refine ⟨fun j a b => ?_, this.2⟩
    by_cases hj : j = k
    · subst hj; exact h.1
    · exact this.1 j (by omega) (by omega)

/-- after the last layer: two more steps give back at least the two last layers -/
def finChk (E : Edge) (k : Nat) (Lp L : Tab) : Bool :=
  tabSub Lp (layer E L k) (wid (k-1)) && tabSub L (layer E Lp (k+1)) (wid k)

def runAll (K : Nat) : Bool := go edge0 (edgeChk edge0) (finChk edge0) K 0 #[] layer0

end QMate
