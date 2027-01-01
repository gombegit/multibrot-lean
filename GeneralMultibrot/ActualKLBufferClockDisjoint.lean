/-
Actual orbit buffer separation in the KL first-return clock.
A physical overlap forces a temporary repeated symbolic
membership block. Its last translated block has the same exact
number of base returns; the existing first-return lower bound
then contradicts the genuine small number of selected visits.
No inferred absolute-time bound is used in place of a relative
clock bound.
-/
module
public import GeneralMultibrot.ActualKLBaseLandingExtension

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualRelativeFirstKingdom
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualPrimitiveSmallCap GeneralMultibrot.ActualCommonFirstKingdomItinerary
open GeneralMultibrot.ActualKLTravelTimes GeneralMultibrot.ActualKLRelativeTravelTimes
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualLittleConnected
namespace GeneralMultibrot.ActualKLBufferClockDisjoint
set_option maxHeartbeats 6000000
attribute [local instance] Classical.propDecidable

/-- Any two points in the same genuine depth-e puzzle component
have identical fixed-base membership through depth e-l. -/
theorem actual_same_puzzle_cell_fixed_base_itinerary {d e l i:ℕ} (hd:2≤d)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    {R:ℝ} (hR:0 < R) (hl:l+i≤e)
    {x y:ℂ}
    (hy:y∈connectedComponentIn (puzzleRegion hd c (pulledPhases d e (actualLandedPhases d hd c b)) (R/(d:ℝ)^e)) x):
    (criticalIter d c)^[i] x∈centralPiece hd c b R l↔
      (criticalIter d c)^[i] y∈centralPiece hd c b R l:=by
  let f:=criticalIter d c
  let Θ:=actualLandedPhases d hd c b
  let B(n:ℕ):=puzzleRegion hd c (pulledPhases d n Θ) (R/(d:ℝ)^n)
  let U:=connectedComponentIn (B e) x
  have hFwd:=actual_fixed_portrait_forward hd hc.1 hb.periodic.2
  have hAnti:Antitone B:=antitone_nat_of_succ_le (actual_depth_puzzle_region_nested hd c hFwd hR)
  have hMap:MapsTo (f^[i]) U (B l):=by
    intro w hw
    have he:w∈B (l+i):=hAnti hl (connectedComponentIn_subset _ _ hw)
    change w∈puzzleRegion hd c (pulledPhases d (l+i) Θ) (R/(d:ℝ)^(l+i)) at he
    rw [←actual_depth_region_iterate_preimage hd hc.1 (A:=Θ) (fun u hu=>hu.1) R l i] at he
    exact he
  have hxU:x∈U:=mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y,hy⟩)
  have hConn:IsPreconnected (f^[i] '' U):=(isPreconnected_connectedComponentIn : IsPreconnected U).image _
    (return_continuous d c i).continuousOn
  have hSame:f^[i] '' U⊆connectedComponentIn (B l) (f^[i] x):=
    hConn.subset_connectedComponentIn (mem_image_of_mem _ hxU) (fun w hw=>hMap.image_subset hw)
  have hY:f^[i] y∈connectedComponentIn (B l) (f^[i] x):=hSame (mem_image_of_mem _ hy)
  constructor
  · intro hx
    have hC:centralPiece hd c b R l=connectedComponentIn (B l) (f^[i] x):=connectedComponentIn_eq hx
    exact hC.symm ▸ hY
  · intro hy
    have he:connectedComponentIn (B l) (f^[i] x)=connectedComponentIn (B l) (f^[i] y):=
      connectedComponentIn_eq hY
    have hf:centralPiece hd c b R l=connectedComponentIn (B l) (f^[i] y):=
      connectedComponentIn_eq hy
    exact hf.symm ▸ (he ▸ mem_connectedComponentIn (hMap hxU))

/-- Translation of a repeated membership block by one absolute
time step leaves the entire window's true W0 visit count
unchanged. -/
theorem visits_window_shift {d:ℕ} {c:ℂ} {B:Set ℂ} (q L:ℕ)
    (h:(criticalOrbit d c (q+1)∈B)↔(criticalOrbit d c (q+L+1)∈B)):
    visits d c B (criticalOrbit d c q) L=visits d c B (criticalOrbit d c (q+1)) L:=by
  let f:=criticalIter d c
  let count:=visits d c B
  have hA:count (criticalOrbit d c q) (L+1)=count (criticalOrbit d c q) L+
    (if criticalOrbit d c (q+L+1)∈B then 1 else 0):=by
    dsimp [count]
    rw [visits]
    have he:f^[L+1] (criticalOrbit d c q)=criticalOrbit d c (q+L+1):=by
      change f^[L+1] (f^[q] 0)=f^[q+L+1] 0
      rw [←iterate_add_apply,show L+1+q=q+L+1 by omega]
    rw [he]
  have hB:count (criticalOrbit d c q) (L+1)=
      (if criticalOrbit d c (q+1)∈B then 1 else 0)+count (criticalOrbit d c (q+1)) L:=by
    have he:=visits_add d c B (criticalOrbit d c q) 1 L
    rw [show 1+L=L+1 by omega] at he
    change count (criticalOrbit d c q) (L+1)=count (criticalOrbit d c q) 1+
      count (f^[1] (criticalOrbit d c q)) L at he
    have he':f^[1] (criticalOrbit d c q)=criticalOrbit d c (q+1):=by
      change f^[1] (f^[q] 0)=f^[q+1] 0
      rw [←iterate_add_apply,Nat.add_comm 1 q]
    rw [he'] at he
    have hOne:count (criticalOrbit d c q) 1=(if criticalOrbit d c (q+1)∈B then 1 else 0):=by
      dsimp [count]
      rw [visits,visits,zero_add,he']
    rw [hOne] at he
    exact he
  have he:(if criticalOrbit d c (q+1)∈B then 1 else 0)=
    (if criticalOrbit d c (q+L+1)∈B then 1 else 0):=if_congr h rfl rfl
  change count (criticalOrbit d c q) L=count (criticalOrbit d c (q+1)) L
  omega

theorem visits_repeated_block_last_window {d:ℕ} {c:ℂ} {B:Set ℂ} {i j T:ℕ}
    (hij:i<j) (hj:j≤T)
    (h:∀u≤T-j,criticalOrbit d c (i+u)∈B↔criticalOrbit d c (j+u)∈B):
    visits d c B (criticalOrbit d c i) (j-i)=
    visits d c B (criticalOrbit d c (T-(j-i))) (j-i):=by
  let L:=j-i
  let count(q:ℕ):ℕ:=visits d c B (criticalOrbit d c q) L
  have hStep(q:ℕ)(hiq:i≤q)(hq:q+L<T):count q=count (q+1):=by
    have he:=h (q+1-i) (by dsimp [L] at hq;omega)
    have he':criticalOrbit d c (q+1)∈B↔criticalOrbit d c (q+L+1)∈B:=by
      simpa only [show i+(q+1-i)=q+1 by omega,show j+(q+1-i)=q+L+1 by dsimp [L];omega] using he
    exact visits_window_shift q L he'
  have hWin(v:ℕ)(hv:i+v≤T-L):count i=count (i+v):=by
    induction v with
    | zero => rfl
    | succ v ih =>
      have hPrev:=ih (by omega)
      exact hPrev.trans (by simpa only [Nat.add_succ] using hStep (i+v) (by omega) (by omega))
  have he:i+(T-L-i)=T-L:=by dsimp [L];omega
  simpa only [he,count,L] using hWin (T-L-i) (by omega)

/-- Physical overlap of two actual pullback buffer images implies
a repeated base itinerary and places the last translated
window's starting critical point inside the target buffer. -/
theorem actual_overlap_forces_repeated_buffer_clock {d e l T i j:ℕ} (hd:2≤d)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    {R:ℝ} (hR:0 < R) (hle:l≤e) (hij:i<j) (hj:j≤T)
    (hRet:criticalOrbit d c T∈centralPiece hd c b R e)
    (hmeet:((criticalIter d c)^[i] '' centralPiece hd c b R (e+T) ∩
       (criticalIter d c)^[j] '' centralPiece hd c b R (e+T)).Nonempty):
    criticalOrbit d c (T-(j-i))∈centralPiece hd c b R e∧
    visits d c (centralPiece hd c b R l) (criticalOrbit d c i) (j-i)=
      visits d c (centralPiece hd c b R l) (criticalOrbit d c (T-(j-i))) (j-i):=by
  let f:=criticalIter d c
  let Θ:=actualLandedPhases d hd c b
  let B(n:ℕ):=puzzleRegion hd c (pulledPhases d n Θ) (R/(d:ℝ)^n)
  let Y:=centralPiece hd c b R
  let P:=Y (e+T)
  let Q(v:ℕ):=connectedComponentIn (B (e+T-v)) (criticalOrbit d c v)
  have hFwd:=actual_fixed_portrait_forward hd hc.1 hb.periodic.2
  have hAnti:Antitone B:=antitone_nat_of_succ_le (actual_depth_puzzle_region_nested hd c hFwd hR)
  have hV:=ActualKLBaseLandingExtension.actual_central_piece_base_properties (l:=e) hd hc hb hR
  have hEqP:connectedComponentIn (f^[T] ⁻¹' Y e) 0=P:=
    ActualKLBaseLandingExtension.actual_inverse_central_piece_at_depth hd hc hb 0 hRet
  have hImg(v:ℕ)(hv:v≤T):f^[v] '' P=Q v:=by
    have e1:=phase_image_component hd c hv hV.1 hV.2.2.1 (a:=0) hRet
    have hRetV:f^[T-v] (criticalOrbit d c v)∈Y e:=by
      change f^[T-v] (f^[v] 0)∈Y e
      rw [←iterate_add_apply,Nat.sub_add_cancel hv]
      exact hRet
    have e2:=ActualKLBaseLandingExtension.actual_inverse_central_piece_at_depth hd hc hb (criticalOrbit d c v) hRetV
    rw [←hEqP,e1]
    simpa only [Q,B,criticalOrbit,show e+(T-v)=e+T-v by omega] using e2
  have hMid:Q i⊆Q j:=by
    have hQinz:Q i⊆B (e+T-j):=(connectedComponentIn_subset _ _).trans (hAnti (by omega))
    obtain ⟨z,hzi,hzj⟩:=hmeet
    have hzI:z∈Q i:=hImg i (by omega) ▸ hzi
    have hzJ:z∈Q j:=hImg j hj ▸ hzj
    have hInc:=isPreconnected_connectedComponentIn.subset_connectedComponentIn hzI hQinz
    have hEq:Q j=connectedComponentIn (B (e+T-j)) z:=connectedComponentIn_eq hzJ
    exact hEq.symm ▸ hInc
  have hI:criticalOrbit d c i∈Q i:=mem_connectedComponentIn
    (actual_criticalOrbit_avoids_fixed_depth_cut hd hc hb.periodic.2 hR i (e+T-i))
  have hJ:criticalOrbit d c i∈Q j:=hMid hI
  have hPeriod(u:ℕ)(hu:u≤T-j):criticalOrbit d c (i+u)∈Y l↔criticalOrbit d c (j+u)∈Y l:=by
    have he:=actual_same_puzzle_cell_fixed_base_itinerary hd hc hb hR (e:=e+T-j) (i:=u) (l:=l)
      (by omega) hJ
    have hi':f^[u] (criticalOrbit d c i)=criticalOrbit d c (i+u):=by
      change f^[u] (f^[i] 0)=f^[i+u] 0
      rw [←iterate_add_apply,Nat.add_comm u i]
    have hj':f^[u] (criticalOrbit d c j)=criticalOrbit d c (j+u):=by
      change f^[u] (f^[j] 0)=f^[j+u] 0
      rw [←iterate_add_apply,Nat.add_comm u j]
    exact (by simpa only [hi',hj',f,Y] using he.symm)
  have hStep:f^[T-j] '' Q j=Y e:=by
    rw [←hImg j hj,image_image,show (fun x=>f^[T-j] (f^[j] x))=f^[T] by
      funext x;rw [←iterate_add_apply,Nat.sub_add_cancel hj],hImg T le_rfl]
    simp only [Q,B,Nat.add_sub_cancel_right]
    exact (connectedComponentIn_eq hRet).symm
  have hIn:f^[T-j] (criticalOrbit d c i)∈Y e:=hStep ▸ mem_image_of_mem _ hJ
  have hIn':criticalOrbit d c (T-(j-i))∈Y e:=by
    change f^[T-j] (f^[i] 0)∈Y e at hIn
    rw [←iterate_add_apply,show T-j+i=T-(j-i) by omega] at hIn
    exact hIn
  exact ⟨hIn',visits_repeated_block_last_window hij hj (fun u hu=>hPeriod u hu)⟩

end GeneralMultibrot.ActualKLBufferClockDisjoint
