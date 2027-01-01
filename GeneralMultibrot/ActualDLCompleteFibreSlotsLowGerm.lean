/-
Actual sewn-cap low-germ variant. The whole proper cover g need not
globally factor through the local physical cap return. Only its exact
low germ is used; the whole physical map has its own obstacle map.
Actual two-wave-slot construction from the complete physical marked
ordinary fibre of a genuine degree-d same-petal return.  All
local subintervals, exact translations, whole-obstacle freeness,
and common-cap deck alignment are constructed; no selected arcs
or wave widths are hypotheses.
-/
module
public import GeneralMultibrot.ActualDLAdjacentSlotImages

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 2300000

/-- The fully calibrated slot pair on one actual target free side,
from the complete fixed-anchor marked fibre and literal degree-d
local return, with its true global twice-return covering. -/
theorem actual_two_calibrated_slots_from_complete_fibre_low_germ
    {U K T W V Q E X:Set ℂ}
    (hU:IsOpen U)(hT:IsCompact T)(hW:IsCompact W)(hWU:W⊆U)(hKT:K⊆T)(hTW:T⊆W)
    (hV:IsOpen V)(hE:IsCompact E)(hEV:E⊆V)(hQE:Q⊆E)
    (A:RingCoordinates U K)(B:RingCoordinates U T)(C:RingCoordinates U W)
    (D₀:RingCoordinates V Q)(D:RingCoordinates V E)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RB:ReflectedOrdinaryEnd B.theta B.P B.h)
    (RD₀:ReflectedOrdinaryEnd D₀.theta D₀.P D₀.h)
    {ι:ℂ→ℂ}(Ep:EndTransport A.P D₀.P ι A.h D₀.h)(Et:EndTransport B.P D.P ι B.h D.h)
    (hCap:∀z∈T\K,ι z∈E\Q)
    {J₁ J₂ Jt:ℂ→ℂ}
    (J₁d:DifferentiableOn ℂ J₁ (S B.h))(J₂d:DifferentiableOn ℂ J₂ (S C.h))
    (J₁m:MapsTo J₁ (S B.h) (S A.h))(J₂m:MapsTo J₂ (S C.h) (S B.h))
    (J₁i:InjOn J₁ (S B.h))(J₂i:InjOn J₂ (S C.h))
    (J₁e:∀z∈S B.h,A.P (J₁ z)=B.P z)(J₂e:∀z∈S C.h,B.P (J₂ z)=C.P z)
    (J₁p:∀z∈S B.h,J₁ (z+1)=J₁ z+1)(J₂p:∀z∈S C.h,J₂ (z+1)=J₂ z+1)
    (J₁Im:J₁ '' S B.h=S A.h∩(A.P ⁻¹'T)ᶜ)(J₂Im:J₂ '' S C.h=S B.h∩(B.P ⁻¹'W)ᶜ)
    (Jtd:DifferentiableOn ℂ Jt (S D.h))(Jtm:MapsTo Jt (S D.h) (S D₀.h))(Jti:InjOn Jt (S D.h))
    (Jte:∀z∈S D.h,D₀.P (Jt z)=D.P z)(Jtp:∀z∈S D.h,Jt (z+1)=Jt z+1)
    (JtIm:Jt '' S D.h=S D₀.h∩(D₀.P ⁻¹'E)ᶜ)
    {d:ℕ}(hd:2≤d){F L g:ℂ→ℂ}{Dg:ℕ}(R:ActualWaveReturnCover C D g Dg)
    (hX:IsOpen X)(hKX:K⊆X){μ:ℝ→ℝ}(μc:Continuous μ)(μm:StrictMono μ)(μs:Surjective μ)
    (μp:∀x,μ (x+1)=μ x+(d:ℝ)){a₀:ℝ}{l:ℤ}(ha:μ a₀=a₀+l)
    (hL:∀x:ℝ,Tendsto L (𝓝[S A.h] (x:ℂ)) (𝓝[S A.h] (μ x:ℂ)))
    (hComm:∀x:ℝ,∀ᶠ z in 𝓝[S A.h] (x:ℂ),A.P (L z)=F (A.P z))
    (hLow:∀x:ℝ,∀ᶠ z in 𝓝[S A.h] (x:ℂ),g (A.P z)=(ι∘(F^[2])) (A.P z))
    (hMap:∀ z ∈ W \ K,(z ∈ X \ K) → g z ∈ E \ Q)
    {n:ℕ}{s:ℕ→ℝ}(hs:∀i<n,s i<s (i+1))(hsp:s n=s 0+1)
    {Ct:Set ℂ}(hCt:∀x:ℝ,RD₀.axisPhase x∈Ct↔∃i:Fin n,∃l:ℤ,x=s i+l)
    (hTgt:∀q∈closure (D₀.theta '' (E\Q)),‖q‖=1→q∈Ct)
    (hFiber:∀x:ℝ,RD₀.axisPhase (Ep.k x)∈Ct↔∃j:ℤ,μ x=a₀+j)
    (Z:TargetFreeSideList D₀ D Jt (n:=n) s)(i:Fin n):
    ∃t j k:ℤ,
      ∃S₁:CalibratedFreeSlot B C D RB J₂ (endTransportShift B D Et t) R.ν (Z.u i) (Z.v i) j,
      ∃S₂:CalibratedFreeSlot B C D RB J₂ (endTransportShift B D Et t) R.ν (Z.u i) (Z.v i) k,
        S₁.c≤S₂.a:=by
  obtain ⟨a,c,a₁,c₁,a₂,c₂,j,k,ha',hc',h₁,h₂,h₃,h₄,h₅,hImg₁,hImg₂⟩:=
    actual_adjacent_target_side_slot_images A D₀ RD₀ Ep hd μm μs μp ha hs hsp hCt hFiber i
  obtain ⟨hL₂,hComm₂⟩:=actual_two_return_low_common_cap A D₀ Ep hL hComm
  have hCommG:∀x:ℝ,∀ᶠ z in 𝓝[S A.h] (x:ℂ),D₀.P ((Ep.T∘(L^[2])) z)=g (A.P z):=by
    intro x
    filter_upwards [hComm₂ x,hLow x] with z hz he
    exact hz.trans he.symm
  exact actual_two_calibrated_petal_slots hU hT hW hWU hKT hTW hV hE hEV hQE A B C D₀ D RA RB RD₀
    Ep Et hCap J₁d J₂d J₁m J₂m J₁i J₂i J₁e J₂e J₁p J₂p J₁Im J₂Im Jtd Jtm Jti Jte Jtp JtIm R
    hX hKX (Ep.kc.comp (μc.iterate 2)) hL₂ hCommG hMap hs hsp hCt hTgt Z i
    ha' hc' h₁ h₂ h₃ h₄ h₅ hImg₁ hImg₂

end GeneralMultibrot.ActualDLRealAttachment
