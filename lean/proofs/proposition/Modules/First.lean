import Record
namespace Micic
theorem indexAt {k i : ℕ} (hk : k ≤ 445) (hm : k ∈ records)
    (hi : Nat.count (fun x => x ∈ records) k = i) : micicIndex (i+1) = k := by
  classical
  have h : Nat.count micicRecord k = i := by
    rw [← hi]
    clear hi hm
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.count_succ,Nat.count_succ,ih (by omega)]
      simp only [record (show k ≤ 445 by omega)]
  unfold micicIndex
  rw [Nat.add_sub_cancel,← h]
  exact Nat.nth_count ((record hk).mpr hm)
theorem first : (List.range 12).map (fun i => micicIndex (i+1)) =
    [1,4,10,16,37,58,64,130,148,232,256,445] := by
  change micicIndex (0+1) :: micicIndex (1+1) :: micicIndex (2+1) :: micicIndex (3+1) :: micicIndex (4+1) :: micicIndex (5+1) :: micicIndex (6+1) :: micicIndex (7+1) :: micicIndex (8+1) :: micicIndex (9+1) :: micicIndex (10+1) :: micicIndex (11+1) :: [] = _
  rw [indexAt (k:=1) (i:=0) (by decide) (by decide) (by decide +kernel)]
  rw [indexAt (k:=4) (i:=1) (by decide) (by decide) (by decide +kernel)]
  rw [indexAt (k:=10) (i:=2) (by decide) (by decide) (by decide +kernel)]
  rw [indexAt (k:=16) (i:=3) (by decide) (by decide) (by decide +kernel)]
  rw [indexAt (k:=37) (i:=4) (by decide) (by decide) (by decide +kernel)]
  rw [indexAt (k:=58) (i:=5) (by decide) (by decide) (by decide +kernel)]
  rw [indexAt (k:=64) (i:=6) (by decide) (by decide) (by decide +kernel)]
  rw [indexAt (k:=130) (i:=7) (by decide) (by decide) (by decide +kernel)]
  rw [indexAt (k:=148) (i:=8) (by decide) (by decide) (by decide +kernel)]
  rw [indexAt (k:=232) (i:=9) (by decide) (by decide) (by decide +kernel)]
  rw [indexAt (k:=256) (i:=10) (by decide) (by decide) (by decide +kernel)]
  rw [indexAt (k:=445) (i:=11) (by decide) (by decide) (by decide +kernel)]
end Micic
