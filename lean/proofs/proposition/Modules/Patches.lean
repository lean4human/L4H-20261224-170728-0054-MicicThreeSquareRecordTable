import FastRange
namespace Micic.Center
def patch (l : List ℕ) := l.foldr (fun i z => (1 <<< i) ||| z) 0
theorem patchMem {l : List ℕ} {i : ℕ} (h : (patch l).testBit i = true) : i ∈ l := by
  induction l with
  | nil => simp [patch] at h
  | cons a l ih =>
    change ((1 <<< a) ||| patch l).testBit i = true at h
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow] at h
    rcases h with h|h
    · simp at h; simp [h]
    exact List.mem_cons_of_mem _ (ih h)
def cert (k b c d s n p len : ℕ) (l : List ℕ) :=
  ((scan k b c d s n ||| flags p 21 ||| patch l) % 2^len == 2^len-1)
def doneAt (k d p len : ℕ) :=
  ∀ i, i < len → p.testBit (i%4) = false → covered (k+2*i) d
theorem solveAt {k b c d s n p len : ℕ} {l : List ℕ}
    (h : cert k b c d s n p len l = true) (u : p < 16)
    (hl : ∀ j ∈ l, covered (k+2*j) d) : doneAt k d p len := by
  intro i a v
  unfold cert at h
  have g := congrArg (fun z : ℕ => z.testBit i) (eq_of_beq h)
  rw [Nat.testBit_mod_two_pow,Nat.testBit_or,Nat.testBit_or,Nat.testBit_two_pow_sub_one,
    decide_eq_true a] at g
  simp at g
  rcases g with (g|g)|g
  · exact scanSound g
  · rcases flagBit g with t|t
    · simp [v] at t
    omega
  · exact hl i (patchMem g)
theorem patched {base k d len : ℕ}
    (lengthEven : len%2=0) (pos : 0 < base) (le : base ≤ k) (multiple : k%8=0) (mem : (base,d) ∈ rows)
    (even : doneAt k d 5 len)
    (odd : doneAt (k+1) d 8 len) : region k (k+2*len) := by
  intro x p q h v
  refine ⟨(base,d),mem,pos,le.trans_lt p,?_⟩
  rcases (show x%2=0 ∨ x%2=1 by omega) with z|z
  · let i := (x-k)/2
    have e : x=k+2*i := by unfold i;omega
    have a : i%4=1 ∨ i%4=3 := by omega
    rw [e]
    apply even i (by omega)
    rcases a with a|a <;> rw [a] <;> decide
  · let i := (x-k)/2
    have e : x=k+1+2*i := by unfold i;omega
    have a : i%4=0 ∨ i%4=1 ∨ i%4=2 := by omega
    rw [e]
    apply odd i (by omega)
    rcases a with a|a|a <;> rw [a] <;> decide
end Micic.Center
