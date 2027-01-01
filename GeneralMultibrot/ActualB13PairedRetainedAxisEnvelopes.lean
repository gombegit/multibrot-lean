/- Shared B8 envelopes for two real shifted model towers.
Enlarging upper envelopes and decreasing the common lower
height keeps the literally selected full axes, own rings,
nested cross maps, and exact native integer germs. -/
module
public import GeneralMultibrot.ActualB13RetainedB8CrossTower
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4500000

def RetainedB8Tower.widen
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {Hphys m H C Hphys' m' H' C':ℝ}
    (V:RetainedB8Tower T hc Hphys m H C)
    (hPhys:Hphys≤Hphys')(hm:m'≤m)(hH:H≤H')(hC:C≤C'):
    RetainedB8Tower T hc Hphys' m' H' C':={
      scales:=V.scales
      full:=fun n i=>⟨(V.full n i).data,(V.full n i).phyφ,(V.full n i).phyθ,
        (V.full n i).phyP,(V.full n i).phyH,(V.full n i).ringLower,(V.full n i).ringUpper.trans hPhys⟩
      own:=fun n i=>⟨(V.own n i).R,(V.own n i).hR,(V.own n i).hLiteral,(V.own n i).hProj,(V.own n i).hCap⟩
      envelope:=fun j=>⟨hm.trans (V.envelope j).1,(V.envelope j).2.1.trans hH,(V.envelope j).2.2.trans hC⟩
      }

def RetainedB8Cross.widen
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {Hphys m H C Hlink C' Cx Hlink' C'' Cx':ℝ}
    {V:RetainedB8Tower T hc Hphys m H C}
    (X:RetainedB8Cross V Hlink C' Cx)
    (hLink:Hlink≤Hlink')(hC:C'≤C'')(hX:Cx≤Cx'):
    RetainedB8Cross V Hlink' C'' Cx':={
      link:=fun n i j=>{
        ξ:=(X.link n i j).ξ
        diff:=(X.link n i j).diff
        maps:=(X.link n i j).maps
        period:=(X.link n i j).period
        low:=(X.link n i j).low
        physical:=(X.link n i j).physical
        embeds:=fun u=>by
          obtain ⟨E⟩:=(X.link n i j).embeds u
          exact ⟨⟨E.k,E.hk,E.hkH.trans hLink,E.P,E.Q,E.E,E.Λ,E.diff,E.maps,E.period,E.eq⟩⟩
        projects:=(X.link n i j).projects
        near:=fun u=>by
          obtain ⟨w,hw,hwi,hwC⟩:=(X.link n i j).near u
          exact ⟨w,hw,hwi,hwC.trans hC⟩
        }
      cross:={
        τ:=X.cross.τ
        G:=X.cross.G
        hGd:=X.cross.hGd
        hGm:=X.cross.hGm
        hGnear:=fun n i j u=>(X.cross.hGnear n i j u).trans hX
        hSheet:=X.cross.hSheet
        }
      shift:=X.shift
      physical:=X.physical
      germ:=X.germ
      }

theorem actual_paired_retained_axis_envelopes
    {d:ℕ}{hd:2≤d}{a b:ℂ}{bound:ℕ}{Ba Bb:ℝ}
    (Ta:Tower hd a bound Ba)(Tb:Tower hd b bound Bb)(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hBA:0<Ba)(hBB:0<Bb){L:ℝ}(hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    ∃Hphys m H C Hlink C' Cx:ℝ,
      0<Hphys∧0<m∧0<H∧0<C∧0<Hlink∧0<C'∧0≤Cx∧
      ∃(Va:RetainedB8Tower Ta ha Hphys m H C)(Vb:RetainedB8Tower Tb hb Hphys m H C),
      Nonempty (RetainedB8Cross Va Hlink C' Cx)∧Nonempty (RetainedB8Cross Vb Hlink C' Cx):=by
  obtain ⟨Ha,ma,HA,CA,hHa,hma,hHA,hCA,⟨Va₀⟩⟩:=actual_retained_B8_tower Ta ha hBA hL0 hL
  obtain ⟨Hb,mb,HB,CB,hHb,hmb,hHB,hCB,⟨Vb₀⟩⟩:=actual_retained_B8_tower Tb hb hBB hL0 hL
  let Hphys:=max Ha Hb
  let m:=min ma mb
  let H:=max HA HB
  let C:=max CA CB
  have hphys:0<Hphys:=hHa.trans_le (le_max_left _ _)
  have hm:0<m:=lt_min hma hmb
  have hH:0<H:=hHA.trans_le (le_max_left _ _)
  have hC:0<C:=hCA.trans_le (le_max_left _ _)
  let Va:=Va₀.widen (le_max_left Ha Hb) (min_le_left ma mb) (le_max_left HA HB) (le_max_left CA CB)
  let Vb:=Vb₀.widen (le_max_right Ha Hb) (min_le_right ma mb) (le_max_right HA HB) (le_max_right CA CB)
  obtain ⟨HLa,Ca,Cxa,hHLa,hCa,hCxa,⟨XA⟩⟩:=actual_retained_B8_cross_tower Va hBA hm hphys hC.le
  obtain ⟨HLb,Cb,Cxb,hHLb,hCb,hCxb,⟨XB⟩⟩:=actual_retained_B8_cross_tower Vb hBB hm hphys hC.le
  let Hlink:=max HLa HLb
  let C':=max Ca Cb
  let Cx:=max Cxa Cxb
  exact ⟨Hphys,m,H,C,Hlink,C',Cx,hphys,hm,hH,hC,hHLa.trans_le (le_max_left _ _),
    hCa.trans_le (le_max_left _ _),hCxa.trans (le_max_left _ _),Va,Vb,
    ⟨XA.widen (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)⟩,
    ⟨XB.widen (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)⟩⟩

/-- Uniform physical B9 metrics of each real tower from its
given bounded central width. No root-period singleton is needed. -/
theorem actual_paired_metric_towers_from_widths
    {d:ℕ}{hd:2≤d}{a b:ℂ}{bound:ℕ}{Ba Bb:ℝ}
    (Ta:Tower hd a bound Ba)(Tb:Tower hd b bound Bb)(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hBA:0<Ba)(hBB:0<Bb){L:ℝ}(hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    ∃δA R₀A γA δB R₀B γB:ℝ,
      0<δA∧1<R₀A∧0<γA∧0<δB∧1<R₀B∧0<γB∧
      Nonempty (Metrics Ta δA R₀A γA)∧Nonempty (Metrics Tb δB R₀B γB):=by
  have hbnd:2≤bound:=(Ta.qBound 0).1.trans (Ta.qBound 0).2
  obtain ⟨δA,R₀A,γA,hδA,hRA,hγA,hA⟩:=actual_PhaseA_bounded_tower_metrics hd hbnd hBA hL0 hL
  obtain ⟨δB,R₀B,γB,hδB,hRB,hγB,hB⟩:=actual_PhaseA_bounded_tower_metrics hd hbnd hBB hL0 hL
  exact ⟨δA,R₀A,γA,δB,R₀B,γB,hδA,hRA,hγA,hδB,hRB,hγB,hA ha Ta,hB hb Tb⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
