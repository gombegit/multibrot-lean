/-
Actual StandardObstacleData builder. From genuine compact source
and target tree/petal geometry, actual local degree return μ,
actual low global germ, and complete finite target physical marks,
construct the full source mark list, the genuine target whole-tree
side intervals, and exact calibration of every source side.
Only the actual target wave witnesses on these SAME intervals
remain as the separate two-slot geometry input.
-/
module
public import GeneralMultibrot.ActualDLStandardCalibrationFromMarks
public import GeneralMultibrot.ActualDLObstacleRegistry
public import GeneralMultibrot.ActualDLTargetWaveBuilder

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLInverseFiniteSideMarks
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 2000000

/-- The genuine per-petal marked physical obstacle data, with
every real source side mark and return calibration constructed.
The target side list W is chosen first and may then be used to
construct actual Theorem B two-slot wave certificates. -/
theorem actual_standard_obstacle_from_global_mark_return
    {d:ℕ}{hd:2≤d}{c:ℂ}{U K T V Q E X:Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(hKn:K.Nonempty)(hT:IsCompact T)(hTU:T⊆U)(hKT:K⊆T)
    (hTG:T⊆filledJuliaSet d c)
    (hV:IsOpen V)(hQ:Q.Nonempty)(hE:IsCompact E)(hEV:E⊆V)(hQE:Q⊆E)
    (A:RingCoordinates U K)(B:RingCoordinates U T)(C₀:RingCoordinates V Q)(C:RingCoordinates V E)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RB:ReflectedOrdinaryEnd B.theta B.P B.h)
    (RC:ReflectedOrdinaryEnd C₀.theta C₀.P C₀.h)
    (hRegions:∀z∈T\K,∃D:PhysicalAttachment T K (U\K),z∈D.B)
    {f:ℂ→ℂ}{D Dmax m e:ℕ}(hD:0<D)(hDmax:D≤Dmax)(hDyadic:(D:ℝ)≤2^m)
    (R:ActualWaveReturnCover B C f D)
    (hX:IsOpen X)(hKX:K⊆X){μ:ℝ→ℝ}(he:0<e)(μc:Continuous μ)(μm:StrictMono μ)(μs:Surjective μ)
    (μp:∀x,μ (x+1)=μ x+(e:ℝ))
    {L:ℂ→ℂ}(hL:∀x:ℝ,Tendsto L (𝓝[S A.h] (x:ℂ)) (𝓝[S C₀.h] (μ x:ℂ)))
    (hComm:∀x:ℝ,∀ᶠ z in 𝓝[S A.h] (x:ℂ),C₀.P (L z)=f (A.P z))
    (hMap:∀z∈T\K,z∈X\K→f z∈E\Q)
    {Ct:Set ℂ}(hCt:Ct.Finite)(hCtn:Ct.Nonempty)(hCtN:∀q∈Ct,‖q‖=1)
    (hTgt:∀q∈closure (C₀.theta '' (E\Q)),‖q‖=1→q∈Ct){M:ℝ}:
    ∃(Jt:ℂ→ℂ),
      DifferentiableOn ℂ Jt (S C.h)∧MapsTo Jt (S C.h) (S C₀.h)∧
      InjOn Jt (S C.h)∧(∀z∈S C.h,C₀.P (Jt z)=C.P z)∧
      (∀z∈S C.h,Jt (z+1)=Jt z+1)∧
      Jt '' S C.h=S C₀.h∩(C₀.P ⁻¹'E)ᶜ∧
      ∃(n:ℕ)(s:ℕ→ℝ)(W:TargetFreeSideList C₀ C Jt (n:=n) s),
        n=Ct.ncard∧(∀i<n,s i<s (i+1))∧s n=s 0+1∧
        (∀x:ℝ,RC.axisPhase x∈Ct↔∃i:Fin n,∃l:ℤ,x=s i+l)∧
        ∀hw:(∀i:Fin n,TargetSideWave C.h (W.u i) (W.v i) M Dmax m),
          ∃Z:StandardObstacleData hd c U M Dmax m,
            Z.K=K∧Z.T=T∧Z.targetN=n∧Z.sourceN≤Ct.ncard*e∧Z.D=D:=by
  obtain ⟨Js,Jsd,Jsm,Jsi,Jse,Jsp,JsIm⟩:=actual_nested_ring_inclusion_lift hKT hKn A B
  obtain ⟨Jt,Jtd,Jtm,Jti,Jte,Jtp,JtIm⟩:=actual_nested_ring_inclusion_lift hQE hQ C₀ C
  obtain ⟨n,hn,hnpos,s,hs,hsp,hCtCover⟩:=actual_sort_axis_mark_cover RC hCt hCtn hCtN
  obtain ⟨W⟩:=actual_target_free_side_list hV hE hEV hQE C₀ C RC
    Jtd Jti Jte Jtp JtIm s hs hsp hCtCover hTgt
  obtain ⟨Cs,N,hNpos,hNle,r,hr,hrp,hCsCover,hSrc,hMarks⟩:=
    actual_global_inverse_mark_list A C₀ RA RC hT hTU hX hKX he μm μs μp hL hComm hMap hCt hCtn hCtN hTgt
  have hCal:=actual_standard_calibration_from_exact_global_marks
    hU hT hTU hKT hV hE hEV hQE A B C₀ C RA RC Jsd Jsm Jsi Jse JsIm
    Jtd Jtm Jti Jte Jtp JtIm R μc μm hL hComm r s hr hrp hs hsp hCsCover hCtCover hSrc hTgt hMarks W
  have hTop:∀r∈Ioo 0 A.h,∃ δ > 0,∀z∈S B.h,B.h - δ < z.im → r < (Js z).im:=
    fun r hr=>actual_nested_ring_upper_escape hU hK hT (hKT.trans hTU) hTU A B Jsm Jse hr.1 hr.2
  refine ⟨Jt,Jtd,Jtm,Jti,Jte,Jtp,JtIm,n,s,W,hn,hs,hsp,hCtCover,?_⟩
  intro hw
  let Z:StandardObstacleData hd c U M Dmax m:=
    { K:=K,T:=T,V:=V,Q:=E,uOpen:=hU,kCompact:=hK,tCompact:=hT,tU:=hTU,kT:=hKT,tFilled:=hTG
      A:=A,B:=B,C:=C,RA:=RA,RB:=RB,J:=Js,Jd:=Jsd,Jm:=Jsm,Ji:=Jsi,Je:=Jse,JImage:=JsIm,JTop:=hTop
      regions:=hRegions,marks:=Cs,sourceN:=N,sourceR:=r,sourceOrder:=hr,sourcePeriod:=hrp
      sourceCover:=hCsCover,sourceComplete:=hSrc,f:=f,D:=D,dPos:=hD,dLe:=hDmax,dyadic:=hDyadic,R:=R
      targetN:=n,u:=W.u,v:=W.v,targetOrder:=W.order,calibrate:=hCal,waves:=hw }
  exact ⟨Z,rfl,rfl,rfl,hNle,rfl⟩

end GeneralMultibrot.ActualDLRealAttachment
