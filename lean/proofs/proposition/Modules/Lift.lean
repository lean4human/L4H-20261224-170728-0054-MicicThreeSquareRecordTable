import Scale
import Record
namespace Micic
def NoNew (N : ℕ) : Prop :=
  ∀ j, 445 < j → j ≤ N → micicRecord j → 4 ∣ j

theorem down {k d : ℕ} (h : micicSpread (4*k) d) :
    ∃ a, micicSpread k a ∧ d=2*a := by
  obtain ⟨⟨x,y,z,t,rfl⟩,lo⟩ := h
  obtain ⟨u,e⟩ := halve t
  refine ⟨_,⟨⟨_,_,_,u,rfl⟩,?_⟩,e⟩
  intro i j l w
  have := lo _ _ _ (twice w)
  omega

theorem descend {k : ℕ} (h : micicRecord (4*k)) : micicRecord k := by
  obtain ⟨p,d,s,lo⟩ := h
  obtain ⟨a,t,rfl⟩ := down s
  refine ⟨by omega,a,t,?_⟩
  intro j e hj lt he
  have := lo _ _ (by omega : 0 < 4*j) (by omega) (spread4 he)
  omega

theorem leastBad {j e d : ℕ} (hj : 0 < j) (s : micicSpread j e) (ge : d ≤ e) :
    ∃ i b, i ≤ j ∧ micicRecord i ∧ micicSpread i b ∧ d ≤ b := by
  classical
  let P := fun k => 0 < k ∧ ∃ a, micicSpread k a ∧ d ≤ a
  have ex : ∃ k, P k := ⟨j,hj,e,s,ge⟩
  obtain ⟨p,b,t,le⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,b,Nat.find_min' ex ⟨hj,e,s,ge⟩,⟨p,b,t,?_⟩,t,le⟩
  intro i a hi lt ha
  by_contra! hg
  exact Nat.find_min ex lt ⟨hi,a,ha,by omega⟩

theorem ceiling445 : (List.range 446).all (fun k =>
    decide (k ∈ records → score k ≤ 17)) = true := by decide +kernel

theorem lift {N k : ℕ} (new : NoNew N) (hk : 112 ≤ k) (lim : 4*k ≤ N)
    (r : micicRecord k) : micicRecord (4*k) := by
  obtain ⟨p,d,t,lo⟩ := r
  have big := lo 64 8 (by decide) (by omega) (realize (k:=64) (by decide) (by decide))
  refine ⟨by omega,_,spread4 t,?_⟩
  intro j e hj lt he
  by_contra! ge
  obtain ⟨i,b,le,ri,si,db⟩ := leastBad hj he ge
  by_cases h : i ≤ 445
  · have v := List.all_eq_true.mp ceiling445 i (List.mem_range.mpr (by omega))
    have eqn := (unique h si).2
    have bound := of_decide_eq_true v ((record h).mp ri)
    omega
  obtain ⟨m,rfl⟩ := new i (by omega) (by omega) ri
  obtain ⟨a,sa,rfl⟩ := down si
  have pos := ri.1
  have := lo m a (by omega) (by omega) sa
  omega
end Micic
