import Parity
namespace Micic

def panel (a b c n : ℕ) (l : List ℕ) :=
  l.foldr (fun i z => (1 <<< i) ||| z) (tile a b c n)

theorem panelSound {a b c n k d t u : ℕ} {l : List ℕ}
    (ha : u ≤ a) (hb : u ≤ b) (hc : u ≤ c)
    (ua : a+2*n ≤ u+d) (ub : b+2*n ≤ u+d) (uc : c+2*n ≤ u+d)
    (eq : k = 4*t + a^2 + b^2 + c^2)
    (valid : ∀ j ∈ l, covered (4*j + a^2 + b^2 + c^2) d)
    (h : (panel a b c n l).testBit t = true) : covered k d := by
  induction l with
  | nil => exact tileSound ha hb hc ua ub uc eq h
  | cons j l ih =>
    change ((1 <<< j) ||| panel a b c n l).testBit t = true at h
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow] at h
    rcases h with h|h
    · simp at h
      subst t
      rw [eq]
      exact valid j (by simp)
    exact ih (fun i hi => valid i (List.mem_cons_of_mem _ hi)) h

def panelOK (a b c n lo len mask : ℕ) (l : List ℕ) :=
  ((panel a b c n l >>> lo) ||| mask) % (2^len) == 2^len-1

theorem panelGood {a b c n lo len mask t : ℕ} {l : List ℕ}
    (h : panelOK a b c n lo len mask l = true)
    (p : lo ≤ t) (q : t < lo+len) (m : mask.testBit (t-lo) = false) :
    (panel a b c n l).testBit t = true := by
  unfold panelOK at h
  have g := congrArg (fun z : ℕ => z.testBit (t-lo)) (eq_of_beq h)
  rw [Nat.testBit_mod_two_pow,Nat.testBit_or,Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one, show lo+(t-lo)=t by omega,
    decide_eq_true (by omega : t-lo<len),m] at g
  simpa using g

def oddMask : ℕ → ℕ
  | 0 => 2
  | n+1 => oddMask n ||| (oddMask n <<< (2*2^n))

theorem onlyOdd {n k : ℕ} (even : k%2=0) : (oddMask n).testBit k = false := by
  induction n generalizing k with
  | zero =>
    change ((2:ℕ)^1).testBit k = false
    rw [Nat.testBit_two_pow]
    exact decide_eq_false (by omega)
  | succ n ih =>
    rw [oddMask,Nat.testBit_or,ih even,Nat.testBit_shiftLeft]
    by_cases h : 2*2^n ≤ k
    · simp [ih (k:=k-2*2^n) (by omega)]
    simp [h]
end Micic
