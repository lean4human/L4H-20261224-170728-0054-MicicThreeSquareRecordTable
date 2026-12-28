import Patches
namespace Micic.Center
theorem ok600477696p0 : doneAt 600477696 18432 5 3451136 := by
  have h : cert 600477696 480 860 18432 42340 174 5 3451136 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok600477696p1 : doneAt 600477697 18432 8 3451136 := by
  have h : cert 600477697 480 860 18432 42339 174 8 3451136 [856398, 1235145, 2901090, 2968845] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨15195,13728,13522,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨14781,14701,12975,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15016,14289,13290,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15345,14101,13119,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win600477696 : region 600477696 607379968 :=
  patched (base:=545259520) (k:=600477696) (len:=3451136)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok600477696p0 ok600477696p1
end Micic.Center
