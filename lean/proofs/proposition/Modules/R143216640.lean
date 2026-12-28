import FastRange
namespace Micic.Center
theorem ok143216640p0 : check 143216640 400 800 9216 20564 207 5 1725440 = true := by decide +kernel
theorem ok143216640p1 : check 143216641 400 800 9216 20563 207 8 1725440 = true := by decide +kernel
theorem win143216640 : region 143216640 146667520 :=
  spanOK (base:=136314880) (k:=143216640) (len:=1725440)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok143216640p0 ok143216640p1
end Micic.Center
