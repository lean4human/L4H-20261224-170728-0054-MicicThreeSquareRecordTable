import Patches
namespace Micic.Center
theorem ok530467840p0 : doneAt 530467840 17408 5 3192576 := by
  have h : cert 530467840 480 860 17408 39782 175 5 3192576 [] = true := by decide +kernel
  apply solveAt h (by decide)
  simp
theorem ok530467840p1 : doneAt 530467841 17408 8 3192576 := by
  have h : cert 530467841 480 860 17408 39783 175 8 3192576 [880933, 1837336] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨14499,13305,12041,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨14156,13704,12081,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win530467840 : region 530467840 536852992 :=
  patched (base:=466616320) (k:=530467840) (len:=3192576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok530467840p0 ok530467840p1
end Micic.Center
