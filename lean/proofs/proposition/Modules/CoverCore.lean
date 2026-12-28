import Center
namespace Micic.Center
theorem centerSound {a u e b c j d : ℕ} (he : e ≤ 1) (heu : u=a+e ∨ a=u+e)
    (lo : 2*b+c+1 ≤ a) (span : 2*(2*b+c+1) ≤ d)
    (h : (core e c b).testBit j = true) :
    covered (u^2+a^2+a^2+2*j) d := by
  obtain ⟨v,l,r,t,p,q⟩ := coreBit he h
  obtain ⟨v,l,r,q⟩ : ∃ w : ℤ, -(b:ℤ) ≤ w ∧ w ≤ b ∧
      (j:ℤ)=3*w^2-2*((u:ℤ)-a)*w+(t:ℤ)^2 := by
    rcases heu with g|g
    · refine ⟨v,l,r,?_⟩
      rw [q,g]; push_cast; ring
    · refine ⟨-v,by omega,by omega,?_⟩
      rw [q,g]; push_cast; ring
  let x := (u:ℤ)-2*v
  let y := (a:ℤ)+v+t
  let z := (a:ℤ)+v-t
  have eq : ((u^2+a^2+a^2+2*j : ℕ):ℤ)=x^2+y^2+z^2 := by
    push_cast
    rw [q]
    unfold x y z
    ring
  have x0 : 0 ≤ x := by unfold x;omega
  have y0 : 0 ≤ y := by unfold y;omega
  have z0 : 0 ≤ z := by unfold z;omega
  apply sort3 (x:=x.toNat) (y:=y.toNat) (z:=z.toNat) (a:=a-(2*b+c+1))
  all_goals try (dsimp only [x,y,z]; omega)
  exact_mod_cast (show ((u^2+a^2+a^2+2*j : ℕ):ℤ)=
    (x.toNat:ℤ)^2+(y.toNat:ℤ)^2+(z.toNat:ℤ)^2 by
      rw [Int.toNat_of_nonneg x0,Int.toNat_of_nonneg y0,Int.toNat_of_nonneg z0,eq])
end Micic.Center
