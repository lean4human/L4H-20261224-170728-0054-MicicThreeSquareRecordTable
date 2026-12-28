import Patches
namespace Micic.Center
theorem ok586673152p0 : doneAt 586673152 18432 5 3451136 := by
  have h : cert 586673152 480 860 18432 41848 176 5 3451136 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok586673152p1 : doneAt 586673153 18432 8 3451136 := by
  have h : cert 586673153 480 860 18432 41849 175 8 3451136 [2558965] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨15107,14175,12753,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win586673152 : region 586673152 593575424 :=
  patched (base:=545259520) (k:=586673152) (len:=3451136)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok586673152p0 ok586673152p1
end Micic.Center
