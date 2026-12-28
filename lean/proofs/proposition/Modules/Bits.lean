import CheckRows
namespace Micic
def layer (a m : ℕ) : ℕ → ℕ
  | 0 => m <<< (a^2)
  | n+1 => layer a m n ||| (m <<< ((a+n+1)^2))
theorem extract {a m n k : ℕ} (h : (layer a m n).testBit k = true) :
    ∃ x, a ≤ x ∧ x ≤ a+n ∧ x^2 ≤ k ∧ m.testBit (k-x^2) = true := by
  induction n with
  | zero =>
    simp only [layer,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨a,le_rfl,le_rfl,h⟩
  | succ n ih =>
    rw [layer,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with u|u
    · obtain ⟨x,hx,hy,t⟩ := ih u
      exact ⟨x,hx,by omega,t⟩
    · simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at u
      exact ⟨a+n+1,by omega,by omega,u⟩

def cube (a n : ℕ) := layer a (layer a (layer a 1 n) n) n
def covered (k d : ℕ) := ∃ x y z, micicTriple k x y z ∧ x-z ≤ d
theorem sort3 {a n k x y z : ℕ} (hx : a ≤ x) (ux : x ≤ a+n)
    (hy : a ≤ y) (uy : y ≤ a+n) (hz : a ≤ z) (uz : z ≤ a+n)
    (e : k = x^2+y^2+z^2) : covered k n := by
  rcases le_total x y with p|p
  · rcases le_total y z with q|q
    · exact ⟨z,y,x,⟨by omega,by omega,by omega⟩,by omega⟩
    rcases le_total x z with r|r
    · exact ⟨y,z,x,⟨by omega,by omega,by omega⟩,by omega⟩
    exact ⟨y,x,z,⟨by omega,by omega,by omega⟩,by omega⟩
  rcases le_total x z with q|q
  · exact ⟨z,x,y,⟨by omega,by omega,by omega⟩,by omega⟩
  rcases le_total y z with r|r
  · exact ⟨x,z,y,⟨by omega,by omega,by omega⟩,by omega⟩
  exact ⟨x,y,z,⟨by omega,by omega,by omega⟩,by omega⟩

theorem cubeSound {a n k : ℕ} (h : (cube a n).testBit k = true) : covered k n := by
  obtain ⟨x,hx,ux,ex,u⟩ := extract h
  obtain ⟨y,hy,uy,ey,v⟩ := extract u
  obtain ⟨z,hz,uz,ez,w⟩ := extract v
  change ((2:ℕ)^0).testBit _ = true at w
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at w
  exact sort3 hx ux hy uy hz uz (by omega)
end Micic
