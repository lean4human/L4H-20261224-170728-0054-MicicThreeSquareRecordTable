import FastRange
namespace Micic.Center
theorem ok206741504p0 : check 206741504 448 896 12288 24732 197 5 1841152 = true := by decide +kernel
theorem ok206741504p1 : check 206741505 448 896 12288 24733 197 8 1841152 = true := by decide +kernel
theorem win206741504 : region 206741504 210423808 :=
  spanOK (base:=155189248) (k:=206741504) (len:=1841152)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok206741504p0 ok206741504p1
end Micic.Center
