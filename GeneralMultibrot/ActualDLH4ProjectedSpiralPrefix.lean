/- Source recovery: projected lagged version, fresh kernel check pending.
 Actual selected original canonical core prefix to the exact
completed old strip record. The original PhysicalPrefix is
retained pointwise and its actual lower mark is calibrated by
one common physical ring, not chosen independently of the leaf. -/
module
public import GeneralMultibrot.ActualDLH4SpiralCompletePrefix
public import GeneralMultibrot.ActualDLH4ProjectedCommonRing
public import GeneralMultibrot.ActualDLH4CommonRingTerminalContact
@[expose] public section
open Set Function Topology Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ParametricWidth
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.FoliatedRectangleFlow
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1400000
local notation "Ipar"=>Ioo (0:ℝ) 1

theorem actual_H4_projected_spiral_prefix_from_physical {κ:Type*}
    {Y:Set ℂ}{N:κ→Filter ℂ}{Q:κ→ℂ→ℂ}{k:κ→ℝ}{HT:Sys Y N Q k}{b:Arc Q k}
    (M:MarkedFlower HT b){U K T V B:Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(hKT:K⊆T)(hTU:T⊆U)
    (A:RingCoordinates U K)(RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    (Ao:RingCoordinates V B){rho sigma:ℂ→ℂ}
    (Es:EndTransport A.P Ao.P rho A.h Ao.h)(Eg:EndTransport (Q b.e) Ao.P sigma (k b.e) Ao.h)
    (hRegions:∀z∈T\K,∃D:PhysicalAttachment T K (U\K),z∈D.B)
    {γ:Curve Ipar ℂ}(P:PhysicalPrefix U γ)
    (hStart:P.g 0∈K)(hEnd:P.g 1∈T\K)(hOut:∀t∈Ipar,P.g t∈U\K)
    {x s:ℝ}(hx:x∈Ioo 0 (M.R.W-2))(hs:s∈Ipar)
    (hPhys:∀t∈Ipar,rho (P.g t)=sigma (Q b.e (M.R.Φ (linePt x (s*t)+1)))):
    ∃Z:SpiralCompletedPrefix (T:=T) A RA γ,∃u:ℝ,
      Z.Γ=P.g∧Z.g 0=(Z.x:ℂ)∧M.lower u=x+1∧Es.k Z.x=Eg.k u∧
      Z.g 1∈S A.h∧A.P (Z.g 1)=P.g 1:=by
  let Γ:Path (P.g 0) (P.g 1):=
    {toFun:=fun t=>P.g t
     continuous_toFun:=P.continuous.comp continuous_subtype_val
     source':=rfl
     target':=rfl}
  have he:EqOn Γ.extend P.g Ipar:=by
    intro t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    rfl
  have hd:DifferentiableOn ℝ Γ.extend Ipar:=P.diff.congr he
  have hΓ:∀t∈Ioo (0:I) 1,Γ t∈U\K:=fun t ht=>hOut (t:ℝ) ht
  obtain ⟨u,v,hu,hv,g,gc,gd,gm,hP,h0,w,hW⟩:=actual_H4_prefix_from_projected_common_ring M hU hK hTU hKT A RA Ao Es Eg hRegions hx hs
    Γ hStart hEnd.1 hd hΓ (fun t ht=>by rw [he ht];exact hPhys t ht)
  have hP':∀t∈Ipar,A.P (g t)=P.g t:=fun t ht=>(hP t ht).trans (he ht)
  obtain ⟨Z,hZg,hZP,hZx,hZy⟩:=actual_H4_spiral_complete_prefix A RA P (hKT hStart) hEnd.1 gc gd gm hP' h0 hW
  obtain ⟨hw,hPhysw⟩:=actual_H4_completed_prefix_interior_endpoint hU hK A Γ ⟨hTU hEnd.1,hEnd.2⟩ gc gm hP
  exact ⟨Z,u,hZP,by rw [hZg,hZx,h0],hu,by rw[hZx];exact hv,by rw[hZg];exact hw,by rw[hZg];exact hPhysw⟩

end GeneralMultibrot.ActualDLRealAttachment
