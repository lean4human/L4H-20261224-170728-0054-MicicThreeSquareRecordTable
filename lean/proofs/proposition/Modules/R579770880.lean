import Patches
namespace Micic.Center
theorem ok579770880p0 : doneAt 579770880 18432 5 3451136 := by
  have h : cert 579770880 480 860 18432 41600 177 5 3451136 [953819] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨14535,14353,12822,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok579770880p1 : doneAt 579770881 18432 8 3451136 := by
  have h : cert 579770881 480 860 18432 41599 177 8 3451136 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem win579770880 : region 579770880 586673152 :=
  patched (base:=545259520) (k:=579770880) (len:=3451136)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok579770880p0 ok579770880p1
end Micic.Center
