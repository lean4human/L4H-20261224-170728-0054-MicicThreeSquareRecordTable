import Bits
namespace Micic
def stripe : ℕ → ℕ
| 0 => 145
| n+1 => stripe n ||| (stripe n <<< (8*2^n))
theorem validStripe {k n : ℕ} (h : (stripe n).testBit k = true) : 4 ∣ k ∨ k%8=7 := by
  induction n generalizing k with
  | zero =>
    have lt : k < 8 := by
      by_contra! u
      have t := Nat.pow_le_pow_right (by decide : 0 < 2) u
      have v := Nat.testBit_add 145 0 k
      rw [Nat.zero_add,Nat.div_eq_of_lt (by omega : 145 < 2^k)] at v
      rw [stripe,v] at h
      contradiction
    have : ∀ j : Fin 8, (145:ℕ).testBit j.val = true → 4 ∣ j.val ∨ j.val%8=7 := by decide
    exact this ⟨k,lt⟩ h
  | succ n ih =>
    rw [stripe,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with a|a
    · exact ih a
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at a
    have := ih a.2
    omega

def cubes (n : ℕ) : List ℕ → ℕ
| [] => stripe 17
| a::l => cube a n ||| cubes n l

theorem cubesSound {n k : ℕ} {l : List ℕ} (bad : ¬4 ∣ k) (seven : k%8 ≠ 7)
    (h : (cubes n l).testBit k = true) : covered k n := by
  induction l with
  | nil => exact False.elim ((validStripe (n:=17) h).elim bad seven)
  | cons a l ih =>
    rw [cubes,Nat.testBit_or,Bool.or_eq_true] at h
    exact h.elim cubeSound ih
end Micic
