import Patches
namespace Micic.Center
theorem ok607379968p0 : doneAt 607379968 18432 5 3451136 := by
  have h : cert 607379968 480 860 18432 42584 173 5 3451136 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok607379968p1 : doneAt 607379969 18432 8 3451136 := by
  have h : cert 607379969 480 860 18432 42583 173 8 3451136 [477532, 1466329, 1580857] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨14940,14533,13188,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15283,14283,13143,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15339,14121,13261,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win607379968 : region 607379968 614282240 :=
  patched (base:=545259520) (k:=607379968) (len:=3451136)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok607379968p0 ok607379968p1
end Micic.Center
