import FastRange
namespace Micic.Center
theorem ok146667520p0 : check 146667520 400 800 9216 20814 204 5 1725440 = true := by decide +kernel
theorem ok146667520p1 : check 146667521 400 800 9216 20813 205 8 1725440 = true := by decide +kernel
theorem win146667520 : region 146667520 150118400 :=
  spanOK (base:=136314880) (k:=146667520) (len:=1725440)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok146667520p0 ok146667520p1
end Micic.Center
