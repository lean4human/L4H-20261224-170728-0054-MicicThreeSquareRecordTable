import Table
namespace Micic
theorem lower {k x y z : ℕ} (hk : k ≤ 445) (h : micicTriple k x y z) :
    score k ≤ x-z ∧ (k ∈ records → k < 445 → z = 0) := by
  have eqn := List.all_eq_true.mp bounds _ (small hk h)
  unfold checked at eqn
  have ht := of_decide_eq_true eqn
  change x^2+y^2+z^2 ≤ 445 → score (x^2+y^2+z^2) ≤ x-z ∧
    (x^2+y^2+z^2 ∈ records → x^2+y^2+z^2 < 445 → z = 0) at ht
  rw [← h.2.2] at ht
  exact ht hk

theorem realize {k : ℕ} (hk : k ≤ 445) (h : score k ≠ 999) :
    micicSpread k (score k) := by
  have ht := List.all_eq_true.mp witnesses k (List.mem_range.mpr (by omega))
  unfold attained at ht
  obtain ⟨a,b,c,d⟩ := of_decide_eq_true ht h
  exact ⟨⟨_,_,_,⟨a,b,c⟩,d⟩,fun _ _ _ t => (lower hk t).1⟩

theorem unique {k d : ℕ} (hk : k ≤ 445) (h : micicSpread k d) :
    score k ≠ 999 ∧ score k = d := by
  obtain ⟨⟨x,y,z,t,rfl⟩,lo⟩ := h
  have hx : x < 22 := by
    by_contra! ht
    have := Nat.pow_le_pow_left ht 2
    have := t.2.2
    omega
  have le := (lower hk t).1
  have ok : score k ≠ 999 := by omega
  obtain ⟨a,b,c,u,v⟩ := (realize hk ok).1
  exact ⟨ok,le_antisymm le (v ▸ lo a b c u)⟩

def isRecord (k : ℕ) : Bool :=
  decide (0 < k ∧ score k ≠ 999) &&
  (List.range k).all (fun j => decide (0 < j → score j ≠ 999 → score j < score k))
theorem classify : (List.range 446).all (fun k =>
    isRecord k == decide (k ∈ records)) = true := by decide +kernel

end Micic
