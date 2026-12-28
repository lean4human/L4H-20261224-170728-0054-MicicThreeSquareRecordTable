import FastRange
namespace Micic.Center
theorem ok67108864p0 : check 67108864 384 768 8192 13966 239 5 1210624 = true := by decide +kernel
theorem ok67108864p1 : check 67108865 384 768 8192 13967 238 8 1210624 = true := by decide +kernel
theorem win67108864 : region 67108864 69530112 :=
  spanOK (base:=67108864) (k:=67108864) (len:=1210624)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok67108864p0 ok67108864p1
end Micic.Center
