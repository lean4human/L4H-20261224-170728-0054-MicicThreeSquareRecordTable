import FastRange
namespace Micic.Center
theorem ok79215104p0 : check 79215104 384 768 8192 15212 219 5 1210624 = true := by decide +kernel
theorem ok79215104p1 : check 79215105 384 768 8192 15211 220 8 1210624 = true := by decide +kernel
theorem win79215104 : region 79215104 81636352 :=
  spanOK (base:=67108864) (k:=79215104) (len:=1210624)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok79215104p0 ok79215104p1
end Micic.Center
