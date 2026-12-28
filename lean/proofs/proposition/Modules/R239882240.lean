import FastRange
namespace Micic.Center
theorem ok239882240p0 : check 239882240 448 896 12288 26666 175 5 1693696 = true := by decide +kernel
theorem ok239882240p1 : check 239882241 448 896 12288 26667 174 8 1693696 = true := by decide +kernel
theorem win239882240 : region 239882240 243269632 :=
  spanOK (base:=155189248) (k:=239882240) (len:=1693696)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok239882240p0 ok239882240p1
end Micic.Center
