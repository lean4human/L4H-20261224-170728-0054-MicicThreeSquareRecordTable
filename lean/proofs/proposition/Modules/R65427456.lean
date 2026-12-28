import FastRange
namespace Micic.Center
theorem ok65427456p0 : check 65427456 336 672 7168 13838 176 5 840704 = true := by decide +kernel
theorem ok65427456p1 : check 65427457 336 672 7168 13837 176 8 840704 = true := by decide +kernel
theorem win65427456 : region 65427456 67108864 :=
  spanOK (base:=60817408) (k:=65427456) (len:=840704)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok65427456p0 ok65427456p1
end Micic.Center
