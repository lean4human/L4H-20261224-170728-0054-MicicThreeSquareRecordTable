import Recurrence
namespace Micic
theorem notSeven {k x y z : ℕ} (t : micicTriple k x y z) : k%8 ≠ 7 := by
  have sq (a : ℕ) : a^2%8 = 0 ∨ a^2%8 = 1 ∨ a^2%8 = 4 := by
    have e : a = 4*(a/4)+a%4 := by omega
    have u : a^2=8*(2*(a/4)^2+(a/4)*(a%4))+(a%4)^2 := by
      calc
        _ = (4*(a/4)+a%4)^2 := congrArg (fun z : ℕ => z^2) e
        _ = _ := by ring
    have v : a%4 = 0 ∨ a%4 = 1 ∨ a%4 = 2 ∨ a%4 = 3 := by omega
    rw [u]
    rcases v with g|g|g|g <;> rw [g] <;> omega
  have a := sq x
  have b := sq y
  have c := sq z
  have := t.2.2
  omega

def certify (N : ℕ) := ∀ k, 445 < k → k ≤ N → ¬4 ∣ k → k%8 ≠ 7 →
    ∃ j d x y z, 0 < j ∧ j < k ∧ micicSpread j d ∧ micicTriple k x y z ∧ x-z ≤ d

theorem sufficient {N : ℕ} (h : certify N) : NoNew N := by
  intro k lt le r
  obtain ⟨_,d,⟨⟨x,y,z,t,_⟩,lo⟩,prior⟩ := r
  by_contra! bad
  obtain ⟨j,e,a,b,c,p,u,s,v,w⟩ := h k lt le bad (notSeven t)
  have := prior j e p u s
  have := lo a b c v
  omega

theorem finiteCheck (h : certify 973078528) : Micic.recordGoal :=
  conditional (sufficient h)
end Micic
