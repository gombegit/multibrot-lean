/- The actual selected H4 original vertical leaf and the selected
periodic essential middle have their lower marks in one exact
real canonical base interval. This is the actual H4 foot span,
not an independent bound on two arbitrarily chosen ideal lifts. -/
module
public import GeneralMultibrot.ActualDLH4OrdinaryBand

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S bx_pt)
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.CanonicalActualALCoverPinning GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.ActualDLMaximalInitialLift
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1800000

/-- The same exact original full canonical chart controls BOTH
base marks for the actual retained family. Every selected periodic
lower mark is in the open width-one ordinary interval, and every
literal original core vertical leaf has its true lower lift there. -/
theorem actual_H4_selected_marks_in_base_interval
    {ι κ:Type*}{Y Y':Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    {HS:Sys Y N P h}{HT:Sys Y' N' Q k}{a:Arc P h}{b:Arc Q k}{F:ℂ→ℂ}
    (C:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))(M:MarkedFlower HT b)
    {q f:ℂ→ℂ}{D K:Set ℂ}{L:MarkedInitialLift (M.R.W-2) q f D}{T:Set ℝ}
    (hW:5<M.R.W)(G:∀x:T,PeriodicH4GoodGap (HS:=HS) C M L K (x:ℝ)):
    ∃l r:ℝ,l<r∧r-l≤1∧M.lower l=1∧M.lower r=M.R.W-1∧
      ∀x:T,C.b ((G x).β.path 0).re∈Ioo l r∧
        ∃u∈Ioo l r,M.lower u=(x:ℝ)+1∧
          Tendsto (fun t:ℝ=>M.R.Φ (linePt x t+1)) (𝓝[>] (0:ℝ)) (𝓝[S (k b.e)] (u:ℂ)):=by
  obtain ⟨l,r,hl,hr,hlr,hSpan,hI⟩:=actual_marked_core_base_interval M hW
  refine ⟨l,r,hlr,hSpan,hl,hr,fun x=>?_⟩
  have hx:= (G x).hx
  refine ⟨(hI _).mp ⟨by linarith [(G x).cornerLeft],by linarith [(G x).cornerRight]⟩,?_⟩
  have hCore:(x:ℝ)+1∈Ioo 1 (M.R.W-1):=⟨by linarith [hx.1],by linarith [hx.2]⟩
  obtain ⟨u,hu,hL⟩:=actual_marked_lower_at_rect_position M (show (x:ℝ)+1∈Ioo 0 M.R.W from ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  refine ⟨u,(hI _).mp (hu.symm ▸ hCore),hu,?_⟩
  refine hL.congr ?_
  intro t
  congr 1
  simp [linePt]
  ring

end GeneralMultibrot.ActualDLRealAttachment
