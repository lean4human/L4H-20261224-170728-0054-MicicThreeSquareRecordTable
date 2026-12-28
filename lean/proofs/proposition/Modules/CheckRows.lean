import Anchors
import Needed
namespace Micic
def tested (k : ℕ) : Prop := ∃ r ∈ rows, 0 < r.1 ∧ r.1 < k ∧
  ∃ x y z, micicTriple k x y z ∧ x - z ≤ r.2

theorem finish (check : ∀ k, 445 < k → k ≤ 973078528 → ¬4 ∣ k → k%8 ≠ 7 → tested k) :
    Micic.recordGoal := by
  apply finiteCheck
  intro k h u a b
  obtain ⟨r,t,p,l,x,y,z,v,g⟩ := check k h u a b
  exact ⟨r.1,r.2,x,y,z,p,l,allRows.2 r t,v,g⟩
end Micic
