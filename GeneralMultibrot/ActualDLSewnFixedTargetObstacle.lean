/-
Actual StandardObstacleData builder retaining the already chosen target side chart. From genuine compact source
and target tree/petal geometry, actual local degree return μ,
actual low global germ, and complete finite target physical marks,
construct the full source mark list, the genuine target whole-tree
side intervals, and exact calibration of every source side.
Only the actual target wave witnesses on these SAME intervals
remain as the separate two-slot geometry input.
-/
module
public import GeneralMultibrot.ActualDLStandardObstacleBuilder
public import GeneralMultibrot.ActualDLSewnObstacleRegistry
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

/-- Actual source inverse petal registry uses the SAME selected
target mark and wave chart; target waves have been proved before
this source choice. No independent target re-selection. -/
theorem actual_sewn_obstacle_on_fixed_target_list
    {U K T V Q E X:Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(hKn:K.Nonempty)(hT:IsCompact T)(hTU:T⊆U)(hKT:K⊆T)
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
    (hTgt:∀q∈closure (C₀.theta '' (E\Q)),‖q‖=1→q∈Ct){M:ℝ}
    {Jt:ℂ→ℂ}(Jtd:DifferentiableOn ℂ Jt (S C.h))(Jtm:MapsTo Jt (S C.h) (S C₀.h))
    (Jti:InjOn Jt (S C.h))(Jte:∀z∈S C.h,C₀.P (Jt z)=C.P z)
    (Jtp:∀z∈S C.h,Jt (z+1)=Jt z+1)
    (JtIm:Jt '' S C.h=S C₀.h∩(C₀.P ⁻¹'E)ᶜ)
    {n:ℕ}(s:ℕ→ℝ)(hs:∀i<n,s i<s (i+1))(hsp:s n=s 0+1)
    (hCtCover:∀x:ℝ,RC.axisPhase x∈Ct↔∃i:Fin n,∃l:ℤ,x=s i+l)
    (W:TargetFreeSideList C₀ C Jt (n:=n) s)
    (hw:∀i:Fin n,TargetSideWave C.h (W.u i) (W.v i) M Dmax m):
    ∃Z:SewnStandardObstacleData U M Dmax m,
      Z.K=K∧Z.T=T∧Z.sourceN≤Ct.ncard*e∧Z.D=D∧
      ∃hn:Z.targetN=n,∀i:Fin n,Z.u (Fin.cast hn.symm i)=W.u i∧Z.v (Fin.cast hn.symm i)=W.v i:=by
  obtain ⟨Js,Jsd,Jsm,Jsi,Jse,Jsp,JsIm⟩:=actual_nested_ring_inclusion_lift hKT hKn A B
  obtain ⟨Cs,N,hNpos,hNle,r,hr,hrp,hCsCover,hSrc,hMarks⟩:=
    actual_global_inverse_mark_list A C₀ RA RC hT hTU hX hKX he μm μs μp hL hComm hMap hCt hCtn hCtN hTgt
  have hCal:=actual_standard_calibration_from_exact_global_marks
    hU hT hTU hKT hV hE hEV hQE A B C₀ C RA RC Jsd Jsm Jsi Jse JsIm
    Jtd Jtm Jti Jte Jtp JtIm R μc μm hL hComm r s hr hrp hs hsp hCsCover hCtCover hSrc hTgt hMarks W
  have hTop:∀r∈Ioo 0 A.h,∃ δ > 0,∀z∈S B.h,B.h - δ < z.im → r < (Js z).im:=
    fun r hr=>actual_nested_ring_upper_escape hU hK hT (hKT.trans hTU) hTU A B Jsm Jse hr.1 hr.2
  let Z:SewnStandardObstacleData U M Dmax m:=
    { K:=K,T:=T,V:=V,Q:=E,uOpen:=hU,kCompact:=hK,tCompact:=hT,tU:=hTU,kT:=hKT
      A:=A,B:=B,C:=C,RA:=RA,RB:=RB,J:=Js,Jd:=Jsd,Jm:=Jsm,Ji:=Jsi,Je:=Jse,JImage:=JsIm,JTop:=hTop
      regions:=hRegions,marks:=Cs,sourceN:=N,sourceR:=r,sourceOrder:=hr,sourcePeriod:=hrp
      sourceCover:=hCsCover,sourceComplete:=hSrc,f:=f,D:=D,dPos:=hD,dLe:=hDmax,dyadic:=hDyadic,R:=R
      targetN:=n,u:=W.u,v:=W.v,targetOrder:=W.order,calibrate:=hCal,waves:=hw }
  exact ⟨Z,rfl,rfl,hNle,rfl,rfl,fun i=>⟨rfl,rfl⟩⟩

end GeneralMultibrot.ActualDLRealAttachment
