module
public import GeneralMultibrot.ActualNextAxisNestedLink
@[expose] public section
open GeneralMultibrot
namespace GeneralMultibrot.ActualNormalizedFilledEnd
def ActualNextAxisLink.relaxNear {d:ℕ}{hd:2≤d}{c a:ℂ}{Y K:Set ℂ}{r:ℕ}
    {T:Fin r→Set ℂ}{δ C mOuter HOuter:ℝ}
    {M:ActualNextOuterAxisData hd c a Y K T δ C mOuter HOuter}
    {h H C' C'':ℝ}{R:ℂ→ℂ}(J:ActualNextAxisLink M h H C' R)(hle:C'≤C''):
    ActualNextAxisLink M h H C'' R where
  ξ:=J.ξ
  diff:=J.diff
  maps:=J.maps
  period:=J.period
  low:=J.low
  physical:=J.physical
  embeds:=J.embeds
  projects:=J.projects
  near:=fun u=>by
    obtain ⟨w,hw,hwi,hwN⟩:=J.near u
    exact ⟨w,hw,hwi,hwN.trans hle⟩
end GeneralMultibrot.ActualNormalizedFilledEnd
