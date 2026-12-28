import Fast
namespace Micic.Center
def flags (p : ℕ) : ℕ → ℕ
  | 0 => p
  | n+1 => flags p n ||| (flags p n <<< (4*2^n))

theorem flagBit {p n i : ℕ} (h : (flags p n).testBit i = true) :
    p.testBit (i%4) = true ∨ 16 ≤ p := by
  by_cases b : 16 ≤ p
  · exact Or.inr b
  left
  induction n generalizing i with
  | zero =>
    rw [flags] at h
    have q : i < 4 := by
      by_contra! u
      have le := Nat.pow_le_pow_right (by decide : 0<2) u
      have g := Nat.testBit_add p 0 i
      rw [Nat.zero_add,Nat.div_eq_of_lt (by omega : p<2^i)] at g
      rw [g] at h
      contradiction
    rwa [Nat.mod_eq_of_lt q]
  | succ n ih =>
    rw [flags,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ih h
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    have y := ih h.2
    rwa [show (i-4*2^n)%4=i%4 by omega] at y

def check (k b c d s n p len : ℕ) :=
  ((scan k b c d s n ||| flags p 23) % 2^len == 2^len-1)
theorem checked {k b c d s n p len i : ℕ} (h : check k b c d s n p len = true)
    (a : i < len) (u : p < 16) (v : p.testBit (i%4) = false) :
    covered (k+2*i) d := by
  unfold check at h
  have g := congrArg (fun z : ℕ => z.testBit i) (eq_of_beq h)
  rw [Nat.testBit_mod_two_pow,Nat.testBit_or,Nat.testBit_two_pow_sub_one,
    decide_eq_true a] at g
  simp at g
  rcases g with g|g
  · exact scanSound g
  rcases flagBit g with t|t
  · simp [v] at t
  omega
end Micic.Center
