import Patches
namespace Micic.Center
theorem ok572868608p0 : doneAt 572868608 18432 5 3451136 := by
  have h : cert 572868608 480 860 18432 41350 178 5 3451136 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok572868608p1 : doneAt 572868609 18432 8 3451136 := by
  have h : cert 572868609 480 860 18432 41351 178 8 3451136 [375329, 948029, 2615129] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨14469,14415,12509,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨14927,13983,12507,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15127,13227,13203,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win572868608 : region 572868608 579770880 :=
  patched (base:=545259520) (k:=572868608) (len:=3451136)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok572868608p0 ok572868608p1
end Micic.Center
