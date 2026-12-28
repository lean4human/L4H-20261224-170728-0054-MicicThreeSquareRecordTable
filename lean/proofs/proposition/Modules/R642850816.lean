import Patches
namespace Micic.Center
theorem ok642850816p0 : doneAt 642850816 24576 5 3682304 := by
  have h : cert 642850816 480 860 24576 43816 176 5 3682304 [1804011, 3261711] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨15429,15051,13486,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15303,15085,13698,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok642850816p1 : doneAt 642850817 24576 8 3682304 := by
  have h : cert 642850817 480 860 24576 43815 176 8 3682304 [1162645, 2356525] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨15423,15147,13337,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15699,14675,13629,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win642850816 : region 642850816 650215424 :=
  patched (base:=620756992) (k:=642850816) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok642850816p0 ok642850816p1
end Micic.Center
