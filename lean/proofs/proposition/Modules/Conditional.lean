import Count
import First
import Primitive
namespace Micic
def recordGoal : Prop :=
  (List.range 65).map (fun i => micicIndex (i+1)) = micicValues ∧
  (∀ k : ℕ, k ≤ 445 → (micicPrimitive k ↔ k ∈ [1,10,37,58,130,445])) ∧
  micicSpread 1 1 ∧ micicSpread 10 3 ∧ micicSpread 37 6 ∧
  micicSpread 58 7 ∧ micicSpread 130 9 ∧ micicSpread 445 17 ∧
  micicTriple 445 20 6 3 ∧
  ∀ k : ℕ, k < 445 → micicRecord k →
    ∀ x y z : ℕ, micicTriple k x y z → z = 0

open scoped Classical
def atIndex (i k : ℕ) := micicRecord k ∧ cnt k = i

theorem toNth {i k : ℕ} (h : atIndex i k) : micicIndex (i+1) = k := by
  unfold micicIndex
  rw [Nat.add_sub_cancel, ← h.2]
  exact Nat.nth_count h.1

theorem repeatFive {i k N : ℕ} (new : NoNew N) (hk : 112 ≤ k) (lim : 4*k ≤ N)
    (h : atIndex i k) : atIndex (i+5) (4*k) :=
  ⟨lift new hk lim h.1, (count4 new hk lim).trans (congrArg (· + 5) h.2)⟩

theorem seed {i k : ℕ} (hk : k ≤ 445) (hm : k ∈ records)
    (hi : Nat.count (fun x => x ∈ records) k = i) : atIndex i k :=
  ⟨(record hk).mpr hm, (baseCount (by omega : k ≤ 446)).trans hi⟩

theorem conditional (new : NoNew 973078528) : Micic.recordGoal := by
  obtain ⟨a,b,c,d,e,f,g⟩ := examples
  refine ⟨?_,primitive,a,b,c,d,e,f,g,zeroTail⟩
  have r0 : atIndex 0 1 := seed (by decide) (by decide) (by decide +kernel)
  have r1 : atIndex 1 4 := seed (by decide) (by decide) (by decide +kernel)
  have r2 : atIndex 2 10 := seed (by decide) (by decide) (by decide +kernel)
  have r3 : atIndex 3 16 := seed (by decide) (by decide) (by decide +kernel)
  have r4 : atIndex 4 37 := seed (by decide) (by decide) (by decide +kernel)
  have r5 : atIndex 5 58 := seed (by decide) (by decide) (by decide +kernel)
  have r6 : atIndex 6 64 := seed (by decide) (by decide) (by decide +kernel)
  have r7 : atIndex 7 130 := seed (by decide) (by decide) (by decide +kernel)
  have r8 : atIndex 8 148 := seed (by decide) (by decide) (by decide +kernel)
  have r9 : atIndex 9 232 := seed (by decide) (by decide) (by decide +kernel)
  have r10 : atIndex 10 256 := seed (by decide) (by decide) (by decide +kernel)
  have r11 : atIndex 11 445 := seed (by decide) (by decide) (by decide +kernel)
  have r12 : atIndex 12 520 := repeatFive (i:=7) (k:=130) new (by decide) (by decide) r7
  have r13 : atIndex 13 592 := repeatFive (i:=8) (k:=148) new (by decide) (by decide) r8
  have r14 : atIndex 14 928 := repeatFive (i:=9) (k:=232) new (by decide) (by decide) r9
  have r15 : atIndex 15 1024 := repeatFive (i:=10) (k:=256) new (by decide) (by decide) r10
  have r16 : atIndex 16 1780 := repeatFive (i:=11) (k:=445) new (by decide) (by decide) r11
  have r17 : atIndex 17 2080 := repeatFive (i:=12) (k:=520) new (by decide) (by decide) r12
  have r18 : atIndex 18 2368 := repeatFive (i:=13) (k:=592) new (by decide) (by decide) r13
  have r19 : atIndex 19 3712 := repeatFive (i:=14) (k:=928) new (by decide) (by decide) r14
  have r20 : atIndex 20 4096 := repeatFive (i:=15) (k:=1024) new (by decide) (by decide) r15
  have r21 : atIndex 21 7120 := repeatFive (i:=16) (k:=1780) new (by decide) (by decide) r16
  have r22 : atIndex 22 8320 := repeatFive (i:=17) (k:=2080) new (by decide) (by decide) r17
  have r23 : atIndex 23 9472 := repeatFive (i:=18) (k:=2368) new (by decide) (by decide) r18
  have r24 : atIndex 24 14848 := repeatFive (i:=19) (k:=3712) new (by decide) (by decide) r19
  have r25 : atIndex 25 16384 := repeatFive (i:=20) (k:=4096) new (by decide) (by decide) r20
  have r26 : atIndex 26 28480 := repeatFive (i:=21) (k:=7120) new (by decide) (by decide) r21
  have r27 : atIndex 27 33280 := repeatFive (i:=22) (k:=8320) new (by decide) (by decide) r22
  have r28 : atIndex 28 37888 := repeatFive (i:=23) (k:=9472) new (by decide) (by decide) r23
  have r29 : atIndex 29 59392 := repeatFive (i:=24) (k:=14848) new (by decide) (by decide) r24
  have r30 : atIndex 30 65536 := repeatFive (i:=25) (k:=16384) new (by decide) (by decide) r25
  have r31 : atIndex 31 113920 := repeatFive (i:=26) (k:=28480) new (by decide) (by decide) r26
  have r32 : atIndex 32 133120 := repeatFive (i:=27) (k:=33280) new (by decide) (by decide) r27
  have r33 : atIndex 33 151552 := repeatFive (i:=28) (k:=37888) new (by decide) (by decide) r28
  have r34 : atIndex 34 237568 := repeatFive (i:=29) (k:=59392) new (by decide) (by decide) r29
  have r35 : atIndex 35 262144 := repeatFive (i:=30) (k:=65536) new (by decide) (by decide) r30
  have r36 : atIndex 36 455680 := repeatFive (i:=31) (k:=113920) new (by decide) (by decide) r31
  have r37 : atIndex 37 532480 := repeatFive (i:=32) (k:=133120) new (by decide) (by decide) r32
  have r38 : atIndex 38 606208 := repeatFive (i:=33) (k:=151552) new (by decide) (by decide) r33
  have r39 : atIndex 39 950272 := repeatFive (i:=34) (k:=237568) new (by decide) (by decide) r34
  have r40 : atIndex 40 1048576 := repeatFive (i:=35) (k:=262144) new (by decide) (by decide) r35
  have r41 : atIndex 41 1822720 := repeatFive (i:=36) (k:=455680) new (by decide) (by decide) r36
  have r42 : atIndex 42 2129920 := repeatFive (i:=37) (k:=532480) new (by decide) (by decide) r37
  have r43 : atIndex 43 2424832 := repeatFive (i:=38) (k:=606208) new (by decide) (by decide) r38
  have r44 : atIndex 44 3801088 := repeatFive (i:=39) (k:=950272) new (by decide) (by decide) r39
  have r45 : atIndex 45 4194304 := repeatFive (i:=40) (k:=1048576) new (by decide) (by decide) r40
  have r46 : atIndex 46 7290880 := repeatFive (i:=41) (k:=1822720) new (by decide) (by decide) r41
  have r47 : atIndex 47 8519680 := repeatFive (i:=42) (k:=2129920) new (by decide) (by decide) r42
  have r48 : atIndex 48 9699328 := repeatFive (i:=43) (k:=2424832) new (by decide) (by decide) r43
  have r49 : atIndex 49 15204352 := repeatFive (i:=44) (k:=3801088) new (by decide) (by decide) r44
  have r50 : atIndex 50 16777216 := repeatFive (i:=45) (k:=4194304) new (by decide) (by decide) r45
  have r51 : atIndex 51 29163520 := repeatFive (i:=46) (k:=7290880) new (by decide) (by decide) r46
  have r52 : atIndex 52 34078720 := repeatFive (i:=47) (k:=8519680) new (by decide) (by decide) r47
  have r53 : atIndex 53 38797312 := repeatFive (i:=48) (k:=9699328) new (by decide) (by decide) r48
  have r54 : atIndex 54 60817408 := repeatFive (i:=49) (k:=15204352) new (by decide) (by decide) r49
  have r55 : atIndex 55 67108864 := repeatFive (i:=50) (k:=16777216) new (by decide) (by decide) r50
  have r56 : atIndex 56 116654080 := repeatFive (i:=51) (k:=29163520) new (by decide) (by decide) r51
  have r57 : atIndex 57 136314880 := repeatFive (i:=52) (k:=34078720) new (by decide) (by decide) r52
  have r58 : atIndex 58 155189248 := repeatFive (i:=53) (k:=38797312) new (by decide) (by decide) r53
  have r59 : atIndex 59 243269632 := repeatFive (i:=54) (k:=60817408) new (by decide) (by decide) r54
  have r60 : atIndex 60 268435456 := repeatFive (i:=55) (k:=67108864) new (by decide) (by decide) r55
  have r61 : atIndex 61 466616320 := repeatFive (i:=56) (k:=116654080) new (by decide) (by decide) r56
  have r62 : atIndex 62 545259520 := repeatFive (i:=57) (k:=136314880) new (by decide) (by decide) r57
  have r63 : atIndex 63 620756992 := repeatFive (i:=58) (k:=155189248) new (by decide) (by decide) r58
  have r64 : atIndex 64 973078528 := repeatFive (i:=59) (k:=243269632) new (by decide) (by decide) r59
  change micicIndex (0+1) :: micicIndex (1+1) :: micicIndex (2+1) :: micicIndex (3+1) :: micicIndex (4+1) :: micicIndex (5+1) :: micicIndex (6+1) :: micicIndex (7+1) :: micicIndex (8+1) :: micicIndex (9+1) :: micicIndex (10+1) :: micicIndex (11+1) :: micicIndex (12+1) :: micicIndex (13+1) :: micicIndex (14+1) :: micicIndex (15+1) :: micicIndex (16+1) :: micicIndex (17+1) :: micicIndex (18+1) :: micicIndex (19+1) :: micicIndex (20+1) :: micicIndex (21+1) :: micicIndex (22+1) :: micicIndex (23+1) :: micicIndex (24+1) :: micicIndex (25+1) :: micicIndex (26+1) :: micicIndex (27+1) :: micicIndex (28+1) :: micicIndex (29+1) :: micicIndex (30+1) :: micicIndex (31+1) :: micicIndex (32+1) :: micicIndex (33+1) :: micicIndex (34+1) :: micicIndex (35+1) :: micicIndex (36+1) :: micicIndex (37+1) :: micicIndex (38+1) :: micicIndex (39+1) :: micicIndex (40+1) :: micicIndex (41+1) :: micicIndex (42+1) :: micicIndex (43+1) :: micicIndex (44+1) :: micicIndex (45+1) :: micicIndex (46+1) :: micicIndex (47+1) :: micicIndex (48+1) :: micicIndex (49+1) :: micicIndex (50+1) :: micicIndex (51+1) :: micicIndex (52+1) :: micicIndex (53+1) :: micicIndex (54+1) :: micicIndex (55+1) :: micicIndex (56+1) :: micicIndex (57+1) :: micicIndex (58+1) :: micicIndex (59+1) :: micicIndex (60+1) :: micicIndex (61+1) :: micicIndex (62+1) :: micicIndex (63+1) :: micicIndex (64+1) :: [] = _
  simp only [toNth r0, toNth r1, toNth r2, toNth r3, toNth r4, toNth r5, toNth r6, toNth r7, toNth r8, toNth r9, toNth r10, toNth r11, toNth r12, toNth r13, toNth r14, toNth r15, toNth r16, toNth r17, toNth r18, toNth r19, toNth r20, toNth r21, toNth r22, toNth r23, toNth r24, toNth r25, toNth r26, toNth r27, toNth r28, toNth r29, toNth r30, toNth r31, toNth r32, toNth r33, toNth r34, toNth r35, toNth r36, toNth r37, toNth r38, toNth r39, toNth r40, toNth r41, toNth r42, toNth r43, toNth r44, toNth r45, toNth r46, toNth r47, toNth r48, toNth r49, toNth r50, toNth r51, toNth r52, toNth r53, toNth r54, toNth r55, toNth r56, toNth r57, toNth r58, toNth r59, toNth r60, toNth r61, toNth r62, toNth r63, toNth r64, micicValues]
end Micic
