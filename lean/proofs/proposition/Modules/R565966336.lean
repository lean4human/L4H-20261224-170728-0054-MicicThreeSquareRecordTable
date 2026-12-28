import Patches
namespace Micic.Center
theorem ok565966336p0 : doneAt 565966336 18432 5 3451136 := by
  have h : cert 565966336 480 860 18432 41100 179 5 3451136 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok565966336p1 : doneAt 565966337 18432 8 3451136 := by
  have h : cert 565966337 480 860 18432 41099 179 8 3451136 [1571065, 3138593] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨15471,13299,12365,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨14815,14003,12517,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win565966336 : region 565966336 572868608 :=
  patched (base:=545259520) (k:=565966336) (len:=3451136)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok565966336p0 ok565966336p1
end Micic.Center
