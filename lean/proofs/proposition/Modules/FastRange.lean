import FastMask
import Window
namespace Micic.Center
theorem spanOK {base k d b c s n t m len : ℕ}
    (lengthEven : len%2=0) (pos : 0 < base) (le : base ≤ k) (multiple : k%8=0) (mem : (base,d) ∈ rows)
    (even : check k b c d s n 5 len = true)
    (odd : check (k+1) b c d t m 8 len = true) : region k (k+2*len) := by
  intro x p q h v
  refine ⟨(base,d),mem,pos,le.trans_lt p,?_⟩
  rcases (show x%2=0 ∨ x%2=1 by omega) with z|z
  · let i := (x-k)/2
    have e : x=k+2*i := by unfold i;omega
    have a : i%4=1 ∨ i%4=3 := by omega
    rw [e]
    apply checked (i:=i) even (by omega) (by decide)
    rcases a with a|a <;> rw [a] <;> decide
  · let i := (x-k)/2
    have e : x=k+1+2*i := by unfold i;omega
    have a : i%4=0 ∨ i%4=1 ∨ i%4=2 := by omega
    rw [e]
    apply checked (i:=i) odd (by omega) (by decide)
    rcases a with a|a|a <;> rw [a] <;> decide
end Micic.Center
