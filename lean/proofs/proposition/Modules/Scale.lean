import Target
import Mathlib.Tactic.Ring
namespace Micic
theorem residues (x : ℕ) : x^2 % 4 = (x%2) := by
  have e : x = 2*(x/2)+x%2 := by omega
  have eq : x^2 = 4*((x/2)^2 + x/2*(x%2))+(x%2)^2 := by
    calc
      _ = (2*(x/2)+x%2)^2 := congrArg (fun z : ℕ => z^2) e
      _ = _ := by ring
  have sq : (x%2)^2 = x%2 := by
    rcases show x%2=0 ∨ x%2=1 by omega with h|h <;> rw [h] <;> decide
  rw [eq,sq]
  omega

theorem halve {k x y z : ℕ} (t : micicTriple (4*k) x y z) :
    micicTriple k (x/2) (y/2) (z/2) ∧ x-z=2*(x/2-z/2) := by
  obtain ⟨u,v,e⟩ := t
  have a := residues x
  have b := residues y
  have c := residues z
  have hx : x = 2*(x/2) := by omega
  have hy : y = 2*(y/2) := by omega
  have hz : z = 2*(z/2) := by omega
  rw [hx,hy,hz,mul_pow,mul_pow,mul_pow] at e
  exact ⟨⟨by omega,by omega,by omega⟩,by omega⟩

theorem twice {k x y z : ℕ} (t : micicTriple k x y z) :
    micicTriple (4*k) (2*x) (2*y) (2*z) := by
  obtain ⟨u,v,rfl⟩ := t
  exact ⟨by omega,by omega,by ring⟩

theorem spread4 {k d : ℕ} (h : micicSpread k d) : micicSpread (4*k) (2*d) := by
  obtain ⟨⟨x,y,z,t,rfl⟩,lo⟩ := h
  refine ⟨⟨_,_,_,twice t,by omega⟩,?_⟩
  intro a b c s
  obtain ⟨u,e⟩ := halve s
  have := lo _ _ _ u
  omega

end Micic
