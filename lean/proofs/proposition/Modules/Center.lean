import Bits
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace Micic.Center

def squares : ℕ → ℕ
  | 0 => 1
  | c+1 => squares c ||| (1 <<< ((c+1)^2))

theorem squaresBit {c j : ℕ} (h : (squares c).testBit j = true) :
    ∃ t ≤ c, j=t^2 := by
  induction c with
  | zero =>
    change ((2:ℕ)^0).testBit j = true at h
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
    exact ⟨0,le_rfl,by omega⟩
  | succ c ih =>
    rw [squares,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨t,a,b⟩ := ih h
      exact ⟨t,by omega,b⟩
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at h
    exact ⟨_,le_rfl,by omega⟩

def core (e c : ℕ) : ℕ → ℕ
  | 0 => squares c
  | b+1 =>
    let t := b+1
    core e c b ||| ((squares c <<< (3*t^2+2*e*t)) ||| (squares c <<< (3*t^2-2*e*t)))

theorem coreBit {e b c j : ℕ} (he : e ≤ 1) (h : (core e c b).testBit j = true) :
    ∃ v : ℤ, -(b:ℤ) ≤ v ∧ v ≤ (b:ℤ) ∧ ∃ t ≤ c,
    (j:ℤ)=3*v^2-2*e*v+(t:ℤ)^2 := by
  induction b with
  | zero =>
    obtain ⟨t,p,q⟩ := squaresBit (c:=c) h
    exact ⟨0,by simp,by simp,t,p,by simp [q]⟩
  | succ b ih =>
    rw [core] at h
    simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with u|⟨p,w⟩|⟨p,w⟩
    · obtain ⟨v,l,r,z⟩ := ih u
      exact ⟨v,by omega,by omega,z⟩
    · obtain ⟨t,l,g⟩ := squaresBit w
      have q : j=3*(b+1)^2+2*e*(b+1)+t^2 := by omega
      refine ⟨-((b:ℤ)+1),by omega,by omega,t,l,?_⟩
      rw [q]; push_cast; ring
    · obtain ⟨t,l,g⟩ := squaresBit w
      have le : 2*e*(b+1) ≤ 3*(b+1)^2 := by nlinarith
      have q : j+2*e*(b+1)=3*(b+1)^2+t^2 := by omega
      have z := congrArg (fun n : ℕ => (n:ℤ)) q
      push_cast at z
      exact ⟨(b:ℤ)+1,by omega,by omega,t,l,by linarith⟩
end Micic.Center
