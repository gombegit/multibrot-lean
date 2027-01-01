/-  A common small positive height gives strict placement
of every physical ordinary radius required by Side/B10.
In particular the holomorphic χ collar reaches below the
inner annulus norm 1/(rΛ) without touching K. -/
module
public import GeneralMultibrot.ActualB13PhysicalChartPieceMargins
@[expose] public section
noncomputable section
open Real
open GeneralMultibrot.ActualPhaseAB10
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1200000

theorem actual_side_height_margins (s:ℝ)(hs:0<s):
    let ya:=2*s
    let yO:=(5/2)*s
    let yI:=(9/2)*s
    let ye:=5*s
    let r:=heightRadius s
    let Λ:=heightRadius (3*s)
    let Rχ:=heightRadius ye
    let r₀:=heightRadius (s/2)
    0<ya∧ya<yO∧0<yI∧yI<ye∧1<r∧r≤Λ∧
      1<r₀∧r₀<Rχ/(Λ*r)∧
      Rχ/Λ=heightRadius ya∧
      heightRadius yO<Rχ*(r/Λ)∧
      Rχ/r<heightRadius yI∧
      Rχ*r=heightRadius (6*s)∧
      Rχ/(Λ*r)=heightRadius s:=by
  intro ya yO yI ye r Λ Rχ r₀
  have hMono:StrictMono heightRadius:=by
    intro a b hab
    unfold heightRadius
    exact exp_lt_exp.2 (mul_lt_mul_of_pos_left hab (by positivity))
  have hAdd(x y:ℝ):heightRadius (x+y)=heightRadius x*heightRadius y:=by
    unfold heightRadius
    rw[show 2*π*(x+y)=2*π*x+2*π*y by ring,exp_add]
  have hP(x:ℝ):0<heightRadius x:=by unfold heightRadius;positivity
  have hχ:Rχ/Λ=heightRadius ya:=by
    rw[div_eq_iff (hP _).ne']
    change heightRadius (5*s)=heightRadius (2*s)*heightRadius (3*s)
    rw[←hAdd,show 2*s+3*s=5*s by ring]
  have hOut:Rχ*(r/Λ)=heightRadius (3*s):=by
    rw[show Rχ*(r/Λ)=Rχ/Λ*r by ring,hχ]
    change heightRadius (2*s)*heightRadius s=heightRadius (3*s)
    rw[←hAdd,show 2*s+s=3*s by ring]
  have hIn:Rχ/r=heightRadius (4*s):=by
    rw[div_eq_iff (hP _).ne']
    change heightRadius (5*s)=heightRadius (4*s)*heightRadius s
    rw[←hAdd,show 4*s+s=5*s by ring]
  have hLow:Rχ/(Λ*r)=heightRadius s:=by
    apply (div_eq_iff (mul_ne_zero (hP _).ne' (hP _).ne')).2
    change heightRadius (5*s)=heightRadius s*(heightRadius (3*s)*heightRadius s)
    rw[←hAdd,←hAdd,show s+(3*s+s)=5*s by ring]
  have hRχr:Rχ*r=heightRadius (6*s):=by
    change heightRadius (5*s)*heightRadius s=heightRadius (6*s)
    rw[←hAdd,show 5*s+s=6*s by ring]
  refine ⟨by dsimp[ya];linarith,by dsimp[ya,yO];linarith,
    by dsimp[yI];linarith,by dsimp[yI,ye];linarith,?_,?_,?_,?_,hχ,?_,?_,hRχr,hLow⟩
  · have h:=hMono hs
    simpa[heightRadius,r] using h
  · exact hMono.monotone (by linarith)
  · have h:=hMono (show 0<s/2 by positivity)
    simpa[heightRadius,r₀] using h
  · rw[hLow]
    exact hMono (by linarith)
  · rw[hOut]
    exact hMono (by dsimp[yO];linarith)
  · rw[hIn]
    exact hMono (by dsimp[yI];linarith)

end GeneralMultibrot.ActualNormalizedFilledEnd
