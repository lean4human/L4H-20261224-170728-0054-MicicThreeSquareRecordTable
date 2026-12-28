import FastRange
namespace Micic.Center
theorem ok69530112p0 : check 69530112 384 768 8192 14224 234 5 1210624 = true := by decide +kernel
theorem ok69530112p1 : check 69530113 384 768 8192 14225 234 8 1210624 = true := by decide +kernel
theorem win69530112 : region 69530112 71951360 :=
  spanOK (base:=67108864) (k:=69530112) (len:=1210624)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok69530112p0 ok69530112p1
end Micic.Center
