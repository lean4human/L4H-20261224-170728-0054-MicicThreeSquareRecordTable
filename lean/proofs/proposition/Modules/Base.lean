import Target
namespace Micic
def triples : List (ℕ × ℕ × ℕ) :=
  (List.range 22).flatMap fun x => (List.range (x+1)).flatMap fun y =>
    (List.range (y+1)).map fun z => (x,y,z)
def val (t : ℕ × ℕ × ℕ) := t.1^2+t.2.1^2+t.2.2^2
def gap (t : ℕ × ℕ × ℕ) := t.1 - t.2.2
theorem small {k x y z : ℕ} (hk : k ≤ 445) (h : micicTriple k x y z) :
    (x,y,z) ∈ triples := by
  obtain ⟨a,b,c⟩ := h
  have hx : x < 22 := by
    by_contra! ht
    have := Nat.pow_le_pow_left ht 2
    omega
  exact List.mem_flatMap.mpr ⟨x,List.mem_range.mpr hx,List.mem_flatMap.mpr
    ⟨y,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨z,List.mem_range.mpr (by omega),rfl⟩⟩⟩
theorem valid {t : ℕ × ℕ × ℕ} (h : t ∈ triples) :
    micicTriple (val t) t.1 t.2.1 t.2.2 := by
  obtain ⟨x,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp h
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  exact ⟨Nat.le_of_lt_succ (List.mem_range.mp hz),Nat.le_of_lt_succ (List.mem_range.mp hy),rfl⟩
end Micic
