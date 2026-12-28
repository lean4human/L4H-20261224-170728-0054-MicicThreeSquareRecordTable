import Bits
import Mathlib.Tactic.Ring
namespace Micic

def cost (a x : ℕ) := (a+2*x)^2/4 - a^2/4

theorem exactCost (a x : ℕ) : (a+2*x)^2 = 4*cost a x + a^2 := by
  have eq : (a+2*x)^2 = a^2 + 4*(a*x+x^2) := by ring
  unfold cost
  rw [eq]
  omega

def strip (a m : ℕ) : ℕ → ℕ
  | 0 => m
  | n+1 => strip a m n ||| (m <<< cost a (n+1))

theorem getStrip {a m n k : ℕ} (h : (strip a m n).testBit k = true) :
    ∃ x j, a ≤ x ∧ x ≤ a+2*n ∧ x^2+4*j = 4*k+a^2 ∧ m.testBit j = true := by
  induction n with
  | zero =>
    exact ⟨a,k,le_rfl,by omega,by omega,h⟩
  | succ n ih =>
    rw [strip,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with u|u
    · obtain ⟨x,j,hx,hy,t⟩ := ih u
      exact ⟨x,j,hx,by omega,t⟩
    · simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at u
      exact ⟨a+2*(n+1),k-cost a (n+1),by omega,le_rfl,by rw [exactCost];omega,u.2⟩

def tile (a b c n : ℕ) := strip a (strip b (strip c 1 n) n) n

theorem tileSound {a b c n k d t u : ℕ} (ha : u ≤ a) (hb : u ≤ b) (hc : u ≤ c)
    (ua : a+2*n ≤ u+d) (ub : b+2*n ≤ u+d) (uc : c+2*n ≤ u+d)
    (eq : k = 4*t + a^2 + b^2 + c^2)
    (h : (tile a b c n).testBit t = true) : covered k d := by
  obtain ⟨x,i,hx,ux,ex,s⟩ := getStrip h
  obtain ⟨y,j,hy,uy,ey,v⟩ := getStrip s
  obtain ⟨z,r,hz,uz,ez,w⟩ := getStrip v
  change ((2:ℕ)^0).testBit _ = true at w
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at w
  exact sort3 (a:=u) (by omega : u ≤ x) (by omega) (by omega : u ≤ y)
    (by omega) (by omega : u ≤ z) (by omega) (by omega)
end Micic
