import Record
namespace Micic
theorem primitiveTable : (List.range 446).all (fun k =>
    decide ((k ∈ records ∧ ¬ ∃ m ∈ records, m < k ∧ k = 4*m) ↔
      k ∈ [1,10,37,58,130,445])) = true := by decide +kernel

theorem primitive (k : ℕ) (hk : k ≤ 445) :
    micicPrimitive k ↔ k ∈ [1,10,37,58,130,445] := by
  have h := List.all_eq_true.mp primitiveTable k (List.mem_range.mpr (by omega))
  rw [← of_decide_eq_true h]
  unfold micicPrimitive
  rw [record hk]
  apply and_congr_right
  intro _
  apply not_congr
  constructor
  · rintro ⟨m,lt,r,e⟩
    exact ⟨m,(record (by omega)).mp r,lt,e⟩
  · rintro ⟨m,r,lt,e⟩
    exact ⟨m,lt,(record (by omega)).mpr r,e⟩

theorem zeroTail (k : ℕ) (hk : k < 445) (r : micicRecord k)
    (x y z : ℕ) (t : micicTriple k x y z) : z = 0 :=
  (lower hk.le t).2 ((record hk.le).mp r) hk

theorem examples : micicSpread 1 1 ∧ micicSpread 10 3 ∧ micicSpread 37 6 ∧
    micicSpread 58 7 ∧ micicSpread 130 9 ∧ micicSpread 445 17 ∧
    micicTriple 445 20 6 3 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact realize (k:=1) (by decide) (by decide)
  · exact realize (k:=10) (by decide) (by decide)
  · exact realize (k:=37) (by decide) (by decide)
  · exact realize (k:=58) (by decide) (by decide)
  · exact realize (k:=130) (by decide) (by decide)
  · exact realize (k:=445) (by decide) (by decide)
  · unfold micicTriple
    decide
end Micic
