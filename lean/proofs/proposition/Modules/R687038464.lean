import Patches
namespace Micic.Center
theorem ok687038464p0 : doneAt 687038464 24576 5 3682304 := by
  have h : cert 687038464 480 860 24576 45302 171 5 3682304 [185403, 565929, 1219197, 2793657] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨16263,14730,14351,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16005,15219,14156,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16071,15124,14229,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16197,15088,14235,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok687038464p1 : doneAt 687038465 24576 8 3682304 := by
  have h : cert 687038465 480 860 24576 45303 170 8 3682304 [205549, 1461169, 1571504, 2313686] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨15907,15633,13785,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15851,15801,13749,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16325,14918,14182,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16204,14939,14350,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win687038464 : region 687038464 694403072 :=
  patched (base:=620756992) (k:=687038464) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok687038464p0 ok687038464p1
end Micic.Center
