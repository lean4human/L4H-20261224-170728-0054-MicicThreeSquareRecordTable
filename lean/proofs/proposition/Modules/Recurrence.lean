import Conditional
namespace Micic
open scoped Classical
def recurrence : Prop := ∀ n : ℕ, 13 ≤ n → micicIndex n = 4 * micicIndex (n - 5)
theorem existence (h : ∀ N, NoNew N) (i : ℕ) (hi : 7 ≤ i) :
    ∃ k, 112 ≤ k ∧ atIndex i k := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases e : i < 12
    · have : i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl
      · exact ⟨130,by decide,seed (by decide) (by decide) (by decide +kernel)⟩
      · exact ⟨148,by decide,seed (by decide) (by decide) (by decide +kernel)⟩
      · exact ⟨232,by decide,seed (by decide) (by decide) (by decide +kernel)⟩
      · exact ⟨256,by decide,seed (by decide) (by decide) (by decide +kernel)⟩
      · exact ⟨445,by decide,seed (by decide) (by decide) (by decide +kernel)⟩
    obtain ⟨k,hk,t⟩ := ih (i-5) (by omega) (by omega)
    have u := repeatFive (h (4*k)) hk le_rfl t
    rw [Nat.sub_add_cancel (by omega : 5 ≤ i)] at u
    exact ⟨4*k,by omega,u⟩

theorem equivalent : recurrence ↔ ∀ N, NoNew N := by
  constructor
  · intro hr N j hj _ r
    have lb : 12 ≤ cnt j := by
      have aux (k : ℕ) (hk : 446 ≤ k) : 12 ≤ cnt k := by
        induction k, hk using Nat.le_induction with
        | base => rw [baseCount (by decide)]; decide +kernel
        | succ k hk ih => rw [step]; omega
      exact aux j (by omega)
    have v := hr (cnt j+1) (by omega)
    rw [toNth (show atIndex (cnt j) j from ⟨r,rfl⟩)] at v
    exact ⟨_,v⟩
  · intro h n hn
    obtain ⟨k,hk,t⟩ := existence h (n-6) (by omega)
    have f := toNth (repeatFive (h (4*k)) hk le_rfl t)
    rw [show n-6+5+1=n by omega] at f
    rw [show n-5=n-6+1 by omega, toNth t]
    exact f
end Micic
