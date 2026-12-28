import Stripe
namespace Micic
def ok (a b d : ℕ) (l : List ℕ) :=
  (cubes d l >>> (a+1)) % (2^(b-a)) == 2^(b-a)-1

def region (a b : ℕ) := ∀ k, a < k → k ≤ b → ¬4 ∣ k → k%8 ≠ 7 → tested k

theorem window {a b d : ℕ} {l : List ℕ} (pos : 0 < a) (p : (a,d) ∈ rows)
    (c : ok a b d l = true) : region a b := by
  intro k u v h w
  refine ⟨(a,d),p,pos,u,?_⟩
  apply cubesSound (l:=l) h w
  unfold ok at c
  have g := congrArg (fun m : ℕ => m.testBit (k-(a+1))) (eq_of_beq c)
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
    show a+1+(k-(a+1))=k by omega,decide_eq_true (by omega : k-(a+1)<b-a)] at g
  simpa using g
theorem concat {a b c : ℕ} (p : region a b) (q : region b c) : region a c := by
  intro k l r
  rcases le_or_gt k b with h|h
  · exact p k l h
  exact q k h r
end Micic
