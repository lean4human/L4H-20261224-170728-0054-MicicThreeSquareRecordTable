import FastRange
namespace Micic.Center
theorem ok96163840p0 : check 96163840 384 768 8192 16800 199 5 1210624 = true := by decide +kernel
theorem ok96163840p1 : check 96163841 384 768 8192 16799 200 8 1210624 = true := by decide +kernel
theorem win96163840 : region 96163840 98585088 :=
  spanOK (base:=67108864) (k:=96163840) (len:=1210624)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok96163840p0 ok96163840p1
end Micic.Center
