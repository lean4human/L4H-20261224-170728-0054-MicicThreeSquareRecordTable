import Lift
namespace Micic
open scoped Classical
noncomputable def cnt := Nat.count micicRecord
theorem baseCount {k : ℕ} (hk : k ≤ 446) :
    cnt k = Nat.count (fun x => x ∈ records) k := by
  unfold cnt
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.count_succ,Nat.count_succ,ih (by omega)]
    simp only [record (show k ≤ 445 by omega)]

theorem step (k : ℕ) :
    cnt (k+1) = cnt k + if micicRecord k then 1 else 0 :=
  Nat.count_succ _ _

theorem skip {N k : ℕ} (new : NoNew N) (hk : 445 < k) (lim : k ≤ N)
    (h : ¬ 4 ∣ k) : cnt (k+1) = cnt k := by
  rw [step,ite_eq_right (fun t => h (new _ hk lim t)),Nat.add_zero]

theorem count4 {N k : ℕ} (new : NoNew N) (hk : 112 ≤ k) (lim : 4*k ≤ N) :
    cnt (4*k) = cnt k + 5 := by
  induction k, hk using Nat.le_induction with
  | base =>
    change cnt (447+1) = cnt 112 + 5
    rw [skip new (by decide) (by omega) (by decide)]
    change cnt (446+1) = _
    rw [skip new (by decide) (by omega) (by decide),baseCount (by decide),baseCount (by decide)]
    decide +kernel
  | succ k hk ih =>
    have eqn : micicRecord (4*k) ↔ micicRecord k := ⟨descend,lift new hk (by omega)⟩
    rw [show 4*(k+1) = 4*k+3+1 by omega,
        skip new (by omega) (by omega) (by omega)]
    change cnt (4*k+2+1) = _
    rw [skip new (by omega) (by omega) (by omega)]
    change cnt (4*k+1+1) = _
    rw [skip new (by omega) (by omega) (by omega),step,step (k:=k),ih (by omega)]
    simp only [eqn]
    omega
end Micic
